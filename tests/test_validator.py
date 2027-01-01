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


def run_named(commands):
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        driver = pathlib.Path(folder) / "Named.lean"
        driver.write_text("\n".join(commands) + "\n")
        leap = os.environ.get("LEAP", str(pathlib.Path.home() / ".local/bin/leap"))
        run = subprocess.run([leap, "lean", str(driver.relative_to(ROOT))],
                             cwd=ROOT, capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(run.stdout + run.stderr)
        print(run.stdout.strip())


def finite_input_statement():
    """Spell out the intended theorem using names, independently of Lean's indices."""
    def binary(op):
        return lambda p, q: (op, p, q)

    mem, eq, both, either, imp, each, some = map(
        binary, ("mem", "eq", "conj", "disj", "imp", "all", "ex"))

    def encode(term, scope=()):
        if term == "bot":
            return term
        op, p, q = term
        if op in ("all", "ex"):
            return {op: {"body": encode(q, (p,) + scope)}}
        if op in ("mem", "eq"):
            return {op: {"i": scope.index(p), "j": scope.index(q)}}
        return {op: {"p": encode(p, scope), "q": encode(q, scope)}}

    def iff(p, q):
        return both(imp(p, q), imp(q, p))

    def inductive(w):
        empty = each("x", imp(mem("x", "zero"), "bot"))
        base = some("zero", both(mem("zero", w), empty))
        succ = each("z", iff(mem("z", "s"), either(mem("z", "x"), eq("z", "x"))))
        return both(base, each("x", imp(mem("x", w), some("s", both(mem("s", w), succ)))))

    def pair(x, y):
        singleton = each("u", iff(mem("u", "z"), eq("u", x)))
        double = each("u", iff(mem("u", "z"), either(eq("u", x), eq("u", y))))
        return each("z", iff(mem("z", "p"), either(singleton, double)))

    def value(f, x, y):
        return some("p", both(mem("p", f), pair(x, y)))

    def number(x, body):
        return some(x, both(mem(x, "w"), body))

    def sequences(a, body):
        pairs = each("p", imp(mem("p", a), number("x", number("y", pair("x", "y")))))
        unique = each("t", imp(value(a, "x", "t"), eq("t", "y")))
        total = each("x", imp(mem("x", "w"), number("y", both(value(a, "x", "y"), unique))))
        return each(a, imp(both(pairs, total), body))

    def unique_at(a):
        return each("m", imp(value("F", a, "m"), eq("m", "n")))

    subset = each("i", imp(mem("i", "w"), mem("i", "S")))
    omega = both(inductive("w"), each("S", imp(inductive("S"), subset)))
    total = sequences("a", number("n", value("F", "a", "n")))
    unique = sequences("a", each("n", imp(value("F", "a", "n"), unique_at("a"))))
    same = each("y", iff(value("a", "i", "y"), value("b", "i", "y")))
    agree = each("i", imp(mem("i", "k"), same))
    output = both(value("F", "b", "n"), unique_at("b"))
    local = sequences("a", number("k", number("n", sequences("b", imp(agree, output)))))
    return encode(each("F", each("w", imp(omega, imp(total, imp(unique, local))))))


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
        self.assertTrue(python_verdict(choice, logic="classical", theory="zfc"))
        self.assertFalse(python_verdict(choice, theory="zf"))
        self.assertFalse(python_verdict(choice, logic="minimal"))
        self.assertFalse(python_verdict(choice, theory="none"))
        self.assertTrue(python_verdict(choice))
        self.assertFalse(python_verdict(choice, policy="zfOnly"))
        ext = (self.dir / "ok-ext.json").read_text()
        self.assertTrue(python_verdict(ext, expect=zfc_check.AXIOMS["ext"]))
        self.assertFalse(python_verdict(ext, expect=zfc_check.AXIOMS["union"]))

    def test_izf_cli(self):
        cert = self.dir / "outside.izf.json"
        stmt = self.dir / "outside.izf.stmt.json"
        code, out = lean("izf", "emit", "outside", cert, stmt)
        self.assertEqual(code, 0, out)
        # Independently spell out ∀ A, ∃ B, B ∉ A.
        body = {"imp": {"p": {"mem": {"i": 0, "j": 1}}, "q": "bot"}}
        self.assertEqual(json.loads(stmt.read_text()), {"all": {"body": {"ex": {"body": body}}}})
        code, out = lean("izf", "check", cert, stmt)
        self.assertEqual(code, 0, out)
        self.assertIn("ACCEPTED logic=intuitionistic theory=izf", out)
        self.assertFalse(python_verdict(cert.read_text()))

        def rejected(reason, *args):
            code, out = lean(*args)
            self.assertNotEqual(code, 0, out)
            self.assertIn("REJECTED: " + reason, out)

        rejected("use izf check CERT STMT", "check", cert)
        other = self.dir / "other.izf.stmt.json"
        other.write_text(json.dumps("bot"))
        rejected("certificate statement differs", "izf", "check", cert, other)
        doc = json.loads(cert.read_text())
        cert.write_text(json.dumps(dict(doc, logic="classical")))
        rejected("malformed certificate or wrong theory", "izf", "check", cert, stmt)
        cert.write_text(json.dumps(dict(doc, proof={"hyp": {"index": 0}})))
        rejected("unbound hypothesis", "izf", "check", cert, stmt)

    def test_izf_distinct_paths(self):
        path = self.dir / "saved.json"
        def reject(other, reason="expected two distinct paths"):
            code, out = lean("izf", "emit", "outside", path, other)
            self.assertNotEqual(code, 0, out)
            self.assertIn(reason, out)

        reject(f"{self.dir}/./saved.json")
        self.assertFalse(path.exists())
        # Check the volume's behavior, including the first write to new names.
        with tempfile.TemporaryDirectory(dir=self.dir, prefix="case-") as probe:
            if pathlib.Path(probe).with_name(pathlib.Path(probe).name.upper()).exists():
                reject(self.dir / "SAVED.json")
                self.assertFalse(path.exists())
        path.write_text("original")
        alias = self.dir / "alias.json"
        alias.symlink_to(path)
        reject(alias)
        hard = self.dir / "hard.json"
        os.link(path, hard)
        reject(hard)
        dangling = self.dir / "dangling.json"
        missing = self.dir / "absent.json"
        dangling.symlink_to(missing)
        reject(dangling, "refusing to write through dangling symlink")
        reject(self.dir, "expected an output file")
        self.assertFalse(missing.exists())
        self.assertEqual(path.read_text(), "original")

    def test_output_aliases(self):
        path = self.dir / "existing.json"
        alias = f"{self.dir}/./existing.json"
        path.write_text("original")
        for args in [("emit", "empty_fn_ext"), ("choice", "zfc")]:
            code, out = lean(*args, path, alias)
            self.assertNotEqual(code, 0, out)
            self.assertIn("distinct paths", out)
            self.assertEqual(path.read_text(), "original")
        missing = self.dir / "unwritten.json"
        for command in [
            f'#zfc_certify identProp using minimal to "{path}" "{alias}"',
            f'#zfc_negative identProp to "{missing}" "{path}" "{alias}"',
            f'#zfc_family Lean2ZFC.FamilyTests.stepVal to "{path}" "{alias}"',
        ]:
            with self.subTest(command=command):
                with self.assertRaisesRegex(AssertionError, "distinct paths"):
                    run_named(["import Lean2ZFCTests.Family",
                               "theorem identProp (P : Prop) : P → P := fun h => h", command])
                self.assertEqual(path.read_text(), "original")
                self.assertFalse(missing.exists())

    def test_propositional_inputs(self):
        good = ('{"format":"lean2zfc.nd.v1","logic":"minimal","theory":"none",'
                '"statement":{"imp":{"p":"bot","q":"bot"}},'
                '"proof":{"intro":{"p":"bot","d":{"hyp":{"i":0}}}}}')
        path = self.dir / "identity.json"
        path.write_text(good)
        for option in ("--expect-source", "--expect-statement"):
            run = subprocess.run([sys.executable, str(ROOT / "validator/zfc_check.py"),
                                  str(path), option, ""], capture_output=True, text=True)
            self.assertEqual(run.returncode, 2, run)
            self.assertNotIn("ACCEPTED", run.stdout)
        cases = {}
        for i, (token, valid) in enumerate([("0e0", True), ("0E+1", True), ("0.0e1", True),
                                            ("0.0", False), ("0e-1", False), ("1e0", False)]):
            item = self.dir / f"number-{i}.json"
            item.write_text(good.replace('"i":0', '"i":' + token))
            self.assertEqual(python_verdict(item.read_text()), valid, token)
            cases[item] = valid
        self.assertEqual(lean_verdicts(list(cases)), cases)

    def test_deep_translation(self):
        path = self.dir / "deep.json"
        p = " ∨ ".join(["P"] * 341)
        run_named([
            "import Lean2ZFC",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 8000000",
            f"theorem deep (P : Prop) : ({p}) → ({p}) := fun h => h",
            f'#zfc_negative deep to "{path}" "{path}.target" "{path}.source"',
        ])
        self.assertTrue(lean_verdicts([path])[path])
        run = subprocess.run([sys.executable, str(ROOT / "validator/zfc_check.py"), str(path),
                              "--expect-source", f"{path}.source", "--expect-statement", f"{path}.target"],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("ACCEPTED", run.stdout)

    def test_izf_brouwer(self):
        cert = self.dir / "finiteInput.json"
        stmt = self.dir / "finiteInput.stmt.json"
        named = self.dir / "named.json"
        expected = self.dir / "named.stmt.json"
        mode = ("izf", "with", "brouwer")

        # Plain IZF must reject the proof before writing either output.
        code, out = lean("izf", "emit", "finiteInput", cert, stmt)
        self.assertNotEqual(code, 0, out)
        self.assertIn("weak continuity requires izf with brouwer", out)
        self.assertFalse(cert.exists() or stmt.exists())
        code, out = lean(*mode, "emit", "finiteInput", cert, stmt)
        self.assertEqual(code, 0, out)
        run_named([
            "import Lean2ZFC",
            "open Lean2ZFC.IZF",
            "def myTheorem : Certificate := Examples.finiteInput",
            f'#certify myTheorem using izf with brouwer to "{named}" "{expected}"',
            "#zfc_certify myTheorem using izf with brouwer",
            "def baseProof : Certificate := (Examples.outside, Examples.outsideProof)",
            "#certify baseProof using izf",
            "/-- error: weak continuity requires izf with brouwer -/",
            "#guard_msgs in",
            "#zfc_certify myTheorem using izf",
        ])
        self.assertEqual(cert.read_bytes(), named.read_bytes())
        self.assertEqual(stmt.read_bytes(), expected.read_bytes())
        self.assertEqual(json.loads(stmt.read_text()), finite_input_statement())
        doc = json.loads(cert.read_text())
        self.assertEqual(doc["theory"], "izf+brouwer")
        self.assertEqual(doc["logic"], "intuitionistic")
        self.assertIn('"weakContinuity"', json.dumps(doc["proof"]))
        self.assertFalse(python_verdict(cert.read_text()))
        code, out = lean(*mode, "check", cert, expected)
        self.assertEqual(code, 0, out)
        self.assertIn("ACCEPTED logic=intuitionistic theory=izf+brouwer", out)

        # Header and actual proof permissions are checked independently.
        for label, reason in [("izf+brouwer", "malformed certificate or wrong theory"),
                              ("izf", "weak continuity requires izf with brouwer")]:
            cert.write_text(json.dumps(dict(doc, theory=label)))
            code, out = lean("izf", "check", cert, expected)
            self.assertNotEqual(code, 0, out)
            self.assertIn("REJECTED: " + reason, out)

    def test_logic_and_theory(self):
        targets = {
            "stableNegation": "minimal", "nnExcluded": "minimal",
            "nnExplosion": "intuitionistic", "or_comm": "minimal",
            "contra": "minimal", "swap": "minimal", "usePair": "minimal", "flip": "minimal",
            "viaHelper": "intuitionistic", "excluded": "classical",
            "identity": "classical with zfc",
        }
        commands = ["import Lean2ZFCTests.Logic"]
        paths = {n: self.dir / f"logic-{n}.json" for n in targets}
        for n, mode in targets.items():
            name = n if n == "or_comm" else f"Lean2ZFC.Source.LogicTests.{n}"
            commands.append(f'#zfc_certify {name} using {mode} to "{paths[n]}" "{paths[n]}.stmt"')
        run_named(commands)
        verdicts = lean_verdicts(list(paths.values()))
        docs = {}
        for n, path in paths.items():
            self.assertTrue(verdicts[path])
            doc = docs[n] = zfc_check.parse(path.read_text())
            expected = zfc_check.parse(pathlib.Path(f"{path}.stmt").read_text())
            if n == "identity":
                self.assertEqual(doc["policy"], "zfc")
                # A ZFC label alone does not mean Choice was used.
                zfc_check.check(doc, logic="classical", theory="zf", expect=expected)
                for opts in (dict(logic="intuitionistic"), dict(theory="none")):
                    with self.assertRaises(zfc_check.Reject):
                        zfc_check.check(doc, **opts)
                continue
            stats = zfc_check.check(doc, logic=targets[n], theory="none", expect=expected)
            self.assertEqual(stats["rules_used"], targets[n])
            for opts in (dict(theory="zf"), dict(policy="zfc"), dict(expect="top")):
                with self.assertRaises(zfc_check.Reject):
                    zfc_check.check(doc, **opts)
        for n, mode in [("viaHelper", "minimal"), ("excluded", "intuitionistic")]:
            with self.assertRaises(zfc_check.Reject):
                zfc_check.check(docs[n], logic=mode)
        # Recheck tampered documents in both implementations.
        bad = [dict(docs["viaHelper"], logic="minimal"),
               dict(docs["excluded"], logic="intuitionistic"),
               dict(docs["contra"], theory="zf"),
               dict(docs["contra"], statement="top"),
               dict(docs["contra"], proof={"hyp": {"i": 0}}),
               dict(docs["swap"], proof=docs["flip"]["proof"]),
               dict(docs["excluded"], extra=True)]
        for n, field, value in [("swap", "r", "truth"), ("swap", "l", "truth")]:
            broken = copy.deepcopy(docs[n])
            broken["proof"]["intro"]["d"]["cases"][field] = value
            bad.append(broken)
        files = []
        for i, doc in enumerate(bad):
            path = self.dir / f"reject-nd-{i}.json"
            path.write_text(json.dumps(doc))
            self.assertFalse(python_verdict(path.read_text()))
            files.append(path)
        self.assertEqual(lean_verdicts(files), {path: False for path in files})

    def test_shared_formulas(self):
        full, dag = self.dir / "one.json", self.dir / "one.dag.json"
        for path in (full, dag):
            code, out = lean("lemma", "one_ex", path)
            self.assertEqual(code, 0, out)
        small = json.loads(dag.read_text())
        self.assertEqual(small["format"], zfc_check.DAG_FORMAT)
        original = zfc_check.parse(full.read_text())
        decoded = zfc_check.parse(dag.read_text())
        self.assertEqual(original, decoded)
        self.assertEqual(zfc_check.check(decoded), zfc_check.check(original))
        self.assertLess(dag.stat().st_size, full.stat().st_size)
        paths = []
        original_statement = json.loads(full.read_text())["statement"]
        for i, change in enumerate((
            lambda d: d["nodes"].__setitem__(0, ["imp", 0, 0]),
            lambda d: d["nodes"].append(["all", len(d["nodes"])+1]),
            lambda d: d["nodes"].append(["bot", 0]),
            lambda d: d["nodes"].append(["unknown"]),
            lambda d: d.update(statement=True),
            lambda d: d.update(statement=-1),
            lambda d: d.update(statement=original_statement),
            lambda d: d["steps"][-1]["seq"].update(concl=len(d["nodes"])),
            lambda d: d["steps"][-1]["seq"].update(hyps=[d["statement"]]),
            lambda d: d.update(extra=0),
            lambda d: d["nodes"].extend([["bot"]] + [["imp", j, j] for j in
                range(len(d["nodes"]), len(d["nodes"]) + 24)]),
        )):
            bad = copy.deepcopy(small)
            change(bad)
            path = self.dir / f"reject-dag-{i}.json"
            path.write_text(json.dumps(bad))
            self.assertFalse(python_verdict(path.read_text()))
            paths.append(path)
        self.assertEqual(lean_verdicts([dag] + paths), {dag: True, **{p: False for p in paths}})

    def test_shared_writer_limits(self):
        path = self.dir / "fin.dag.json"
        goal = self.dir / "fin.stmt.json"
        def commands(n):
            return ["import Lean2ZFC", f"theorem reflexive (x : Fin {n}) : x = x := rfl",
                    f'#zfc_certify reflexive to "{path}" "{goal}"']
        run_named(commands(165))
        self.assertTrue(python_verdict(path.read_text(), expect=zfc_check.parse(goal.read_text())))
        original = path.read_bytes(), goal.read_bytes()
        # At 166 only an intermediate row exceeds the height bound.
        for n in (166, 200):
            with self.assertRaisesRegex(AssertionError, "excessive formula expansion"):
                run_named(commands(n))
            self.assertEqual((path.read_bytes(), goal.read_bytes()), original)

    def test_families(self):
        names = ["noFin", "finSelf", "stepVal", "castVal", "atIndex", "repeated", "external",
                 "sub", "length", "related", "relatedSetoid"]
        commands = ["import Lean2ZFCTests.Family"]
        files = []
        for n in names:
            op = "certify" if n in ("noFin", "finSelf") else "family"
            path = self.dir / f"family-{n}.json"
            files.append(path)
            commands.append(f'#zfc_{op} Lean2ZFC.FamilyTests.{n} to "{path}" "{path}.stmt"')
        run_named(commands)
        for n, path in zip(names, files):
            doc = zfc_check.parse(path.read_text())
            goal = zfc_check.parse(pathlib.Path(f"{path}.stmt").read_text())
            stats = zfc_check.check(doc, logic="classical", theory="zf", expect=goal)
            self.assertFalse(stats["choice_used"])
            print(f"{n} steps={stats['steps']} nodes={stats['formula_nodes']} bytes={path.stat().st_size}")
        choice = self.dir / "selector.json"
        stmt = self.dir / "selector.stmt"
        code, out = lean("choice", "zfc", choice, stmt)
        self.assertEqual(code, 0, out)
        print(out.strip())
        doc = zfc_check.parse(choice.read_text())
        stats = zfc_check.check(doc, theory="zfc", expect=zfc_check.parse(stmt.read_text()))
        self.assertTrue(stats["choice_used"])
        self.assertFalse(python_verdict(choice.read_text(), theory="zf"))
        self.assertFalse(python_verdict(choice.read_text(), expect=zfc_check.AXIOMS["choice"]))
        files.append(choice)
        self.assertEqual(lean_verdicts(files), {path: True for path in files})

    def test_negative_translation(self):
        names = ["peirce", "excluded", "explode", "or_comm", "usePair"]
        commands = ["import Lean2ZFCTests.Negative"]
        files = []
        for n in names:
            decl = n if n == "or_comm" else f"Lean2ZFC.Source.LogicTests.{n}"
            path = self.dir / f"gg-{n}.json"
            files.append(path)
            commands.append(f'#zfc_negative {decl} to "{path}" "{path}.target" "{path}.source"')
        run_named(commands)
        self.assertEqual(lean_verdicts(files), {path: True for path in files})
        docs = {}
        for n, path in zip(names, files):
            doc = docs[n] = json.loads(path.read_text())
            src = json.loads(pathlib.Path(f"{path}.source").read_text())
            goal = json.loads(pathlib.Path(f"{path}.target").read_text())
            for m in ("minimal", "intuitionistic"):
                stats = zfc_check.check(doc, logic=m, theory="none", source=src, expect=goal)
                self.assertEqual(stats["rules_used"], "minimal")
            with self.assertRaises(zfc_check.Reject):
                zfc_check.check(doc, source="bot")
            with self.assertRaises(zfc_check.Reject):
                zfc_check.check(doc, expect=src)
        ex = docs["explode"]
        em = docs["excluded"]
        atom = {"atom": {"i": 0}}
        neg = lambda p: {"imp": {"p": p, "q": "bot"}}
        self.assertEqual(ex["statement"], {"imp": {"p": "bot", "q": neg(neg(atom))}})
        # Both illicit proofs below actually derive the expected goal classically.
        explosion = {"intro": {"p": "bot", "d": {"explosion": {
            "p": neg(neg(atom)), "d": {"hyp": {"i": 0}}}}}}
        with_em = {"mp": {"f": {"intro": {"p": em["source"], "d": em["proof"]}},
                          "x": {"em": {"p": atom}}}}
        bad = [dict(ex, proof=explosion), dict(em, proof=with_em), dict(ex, source="top"),
               dict(ex, logic="classical"), dict(ex, statement=neg(neg(ex["source"]))),
               dict(em, proof=ex["proof"]), dict(ex, extra=True)]
        paths = []
        for i, doc in enumerate(bad):
            path = self.dir / f"reject-gg-{i}.json"
            path.write_text(json.dumps(doc))
            paths.append(path)
            self.assertFalse(python_verdict(path.read_text()))
        self.assertEqual(lean_verdicts(paths), {p: False for p in paths})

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
            lambda d: d["steps"][0]["rule"]["axiom"].update(name=[]),
            lambda d: d["steps"][0]["rule"]["axiom"].update(name={}),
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
        run_named(commands)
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
