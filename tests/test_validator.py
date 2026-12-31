#!/usr/bin/env python3
"""Cross-check validator/zfc_check.py against the Lean checker.

    python3 tests/test_validator.py            (needs Leap, see scripts/lean2zfc)

1. The shared suite: certificates that must be accepted (ok-*) or rejected (bad-*).
2. The certificates of all closed set-theory lemmas and of the showcase theorems,
   including named source theorems checked against the hand-written translations.
3. Mutation testing: randomly damaged certificates, on which both checkers must agree.
"""

import copy
import json
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "validator"))
import zfc_check  # noqa: E402

MUTANTS = 400


def lean(*args):
    r = subprocess.run([str(ROOT / "scripts" / "lean2zfc"), *map(str, args)],
                       capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def python_verdict(text, **kw):
    try:
        zfc_check.check(zfc_check.parse(text), **kw)
        return True
    except zfc_check.Reject:
        return False


def lean_verdicts(paths):
    _, out = lean("check", *paths)
    verdicts = {}
    for line in out.splitlines():
        for p in paths:
            if line.startswith(f"{p}: "):
                verdicts[p] = line.startswith(f"{p}: ACCEPTED")
    return verdicts


def formula_nodes(x, out):
    if isinstance(x, dict):
        if "k" in x:
            out.append(x)
        for v in x.values():
            formula_nodes(v, out)
    elif isinstance(x, list):
        for v in x:
            formula_nodes(v, out)


def mutate(doc, rng):
    """Damage one place of a certificate (or, sometimes, change nothing that matters)."""
    doc = copy.deepcopy(doc)
    steps = doc["steps"]
    k = rng.randrange(len(steps))
    rule, seq = steps[k]["rule"], steps[k]["seq"]
    kind = rng.randrange(9)
    if kind == 0:
        nodes = []
        formula_nodes(steps[k], nodes)
        n = rng.choice(nodes)
        if n["k"] in ("mem", "eq"):
            n[rng.choice("ij")] = rng.randrange(6)
        elif n["k"] == "imp":
            n["l"], n["r"] = n["r"], n["l"]
        elif n["k"] == "all":
            n["body"] = {"k": "bot"}
    elif kind == 1:
        for f in ("p", "q", "v", "i", "j"):
            if f in rule and rng.random() < 0.6:
                rule[f] = max(0, rule[f] + rng.choice([-2, -1, 1, 2]))
    elif kind == 2:
        seq["depth"] = max(0, seq["depth"] + rng.choice([-1, 1]))
    elif kind == 3 and seq["hyps"]:
        seq["hyps"].pop(rng.randrange(len(seq["hyps"])))
    elif kind == 4:
        seq["hyps"].append(copy.deepcopy(steps[rng.randrange(len(steps))]["seq"]["concl"]))
    elif kind == 5:
        same = [s for s in steps if set(s["rule"]) == set(rule)]
        rule["op"] = rng.choice(same)["rule"]["op"]
    elif kind == 6:
        seq["hyps"].reverse()
    elif kind == 7:
        steps.pop(k)
    else:
        nodes = []
        formula_nodes(steps[k], nodes)
        n = rng.choice(nodes)
        if n["k"] in ("mem", "eq"):
            n["k"] = "eq" if n["k"] == "mem" else "mem"
    return doc


class Suite(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = pathlib.Path(cls.tmp.name)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_shared_suite(self):
        code, out = lean("suite", self.dir)
        self.assertEqual(code, 0, out)
        files = sorted(self.dir.glob("ok-*.json")) + sorted(self.dir.glob("bad-*.json"))
        self.assertGreaterEqual(len(files), 25)
        for f in files:
            with self.subTest(f.name):
                self.assertEqual(python_verdict(f.read_text()), f.name.startswith("ok-"))

    def test_policy_and_statement(self):
        lean("suite", self.dir)
        choice = (self.dir / "ok-choice.json").read_text()
        self.assertTrue(python_verdict(choice))
        self.assertFalse(python_verdict(choice, policy="zfOnly"))
        ext = (self.dir / "ok-ext.json").read_text()
        self.assertTrue(python_verdict(ext, expect=zfc_check.AXIOMS["ext"]))
        self.assertFalse(python_verdict(ext, expect=zfc_check.AXIOMS["union"]))

    def test_malformed_json(self):
        lean("suite", self.dir)
        good = json.loads((self.dir / "ok-ext.json").read_text())
        for change in (
            lambda d: d.update(extra=1), lambda d: d.pop("policy"),
            lambda d: d.update(format="other"), lambda d: d.update(policy="zf"),
            lambda d: d["steps"][0]["seq"].update(depth=-1),
            lambda d: d["steps"][0]["seq"].update(depth=0.0),
            lambda d: d["steps"][0]["seq"].update(depth=False),
            lambda d: d["steps"][0]["rule"].update(p=0),
            lambda d: d.update(statement=3),
        ):
            bad = copy.deepcopy(good)
            change(bad)
            self.assertFalse(python_verdict(json.dumps(bad)), bad)
        self.assertFalse(python_verdict('{"format":'))
        self.assertFalse(python_verdict('{"k":"bot","k":"bot"}'))

    def test_library_lemmas_and_mutants(self):
        _, out = lean("lemmas")
        names = out.split()
        self.assertGreater(len(names), 15)
        for n in names:
            code, out = lean("lemma", n, self.dir / f"lemma-{n}.json")
            self.assertEqual(code, 0, out)
            with self.subTest(n):
                self.assertTrue(python_verdict((self.dir / f"lemma-{n}.json").read_text()))
        rng = random.Random(1)
        docs = [json.loads((self.dir / f"lemma-{n}.json").read_text())
                for n in ("one_ex", "two_ex", "opair_snd", "empt_uniq", "false_val")]
        paths = []
        for i in range(MUTANTS):
            p = self.dir / f"mutant-{i}.json"
            p.write_text(json.dumps(mutate(rng.choice(docs), rng)))
            paths.append(p)
        lean_says = lean_verdicts(paths)
        self.assertEqual(len(lean_says), MUTANTS)
        accepted = 0
        for p in paths:
            verdict = python_verdict(p.read_text())
            accepted += verdict
            self.assertEqual(verdict, lean_says[p], p.read_text()[:300])
        print(f"\n{MUTANTS} mutants, both checkers agree; {accepted} still valid")
        self.assertLess(accepted, MUTANTS // 2)

    def test_showcase(self):
        _, out = lean("list")
        names = out.split()
        targets = {"myNot_myNot": "Lean2ZFC.Examples.myNot_myNot",
                   "empty_fn_ext": "Lean2ZFC.Examples.empty_fn_ext",
                   "zero_add": "Nat.zero_add"}
        self.assertLessEqual(targets.keys(), set(names))
        # Generate the source certificates in a single Leap session. The driver
        # must be inside the workspace for module resolution.
        commands = ["import Lean2ZFC", "import Lean2ZFCTests.Examples"]
        for n, decl in targets.items():
            paths = [json.dumps(str(self.dir / f"source-{n}{suffix}.json"))
                     for suffix in ("", ".stmt")]
            commands.append(f"#zfc_certify {decl} to {' '.join(paths)}")
        with tempfile.TemporaryDirectory(dir=ROOT) as folder:
            driver = pathlib.Path(folder) / "Named.lean"
            driver.write_text("\n".join(commands) + "\n")
            leap = os.environ.get("LEAP", str(pathlib.Path.home() / ".local/bin/leap"))
            run = subprocess.run([leap, "lean", str(driver.relative_to(ROOT))],
                                 cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            print(run.stdout.strip())
        for n in names:
            cert, stmt = self.dir / f"{n}.json", self.dir / f"{n}.stmt.json"
            code, out = lean("emit", n, cert, stmt)
            self.assertEqual(code, 0, out)
            print("\n" + out.strip())
            expect = zfc_check.parse(stmt.read_text())
            self.assertTrue(python_verdict(cert.read_text(), policy="zfOnly", expect=expect))
            # a valid certificate must not pass for another statement
            self.assertFalse(python_verdict(cert.read_text(), expect=zfc_check.AXIOMS["ext"]))
            if n in targets:
                # Do not let a bug shared by the reader and exporter set the expectation.
                self.assertEqual((self.dir / f"source-{n}.stmt.json").read_bytes(),
                                 stmt.read_bytes())
                source = self.dir / f"source-{n}.json"
                stats = zfc_check.check(zfc_check.parse(source.read_text()),
                                        policy="zfOnly", expect=expect)
                if n == "zero_add":
                    self.assertLessEqual(stats["formula_nodes"], 10_000_000)
                    self.assertLessEqual(source.stat().st_size, 250_000_000)


if __name__ == "__main__":
    unittest.main()
