#!/usr/bin/env python3
"""Metamath export tests. Set METAMATH and SET_MM to run external verification."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "validator"))
import zfc_check as z
import zfc2mm
from metamath.library import Library
from metamath.proof import number

MM = os.environ.get("METAMATH")
SET = os.environ.get("SET_MM")
EXAMPLES = os.environ.get("ZFC_EXAMPLES")
DAG = os.environ.get("ZFC_DAG")
LARGE = os.environ.get("ZFC_LARGE")


def exists_self():
    """A closed proof exercising both forms of depth change and weakening."""
    atom = z.eq(0, 0)
    h = z.all_(z.neg(atom))
    goal = z.neg(h)

    def st(depth, hyps, goal, op, **args):
        return dict(seq=dict(depth=depth, hyps=hyps, concl=goal), rule=dict(op=op, **args))

    return dict(format=z.FORMAT, policy="zfOnly", statement=goal, steps=[
        st(0, [h], h, "hyp"),
        st(1, [h], h, "liftDepth", p=0),
        st(1, [h], z.neg(atom), "allElim", p=1, v=0),
        st(1, [], atom, "eqRefl"),
        st(1, [h], atom, "weaken", p=3),
        st(1, [h], z.BOT, "mp", p=2, q=4),
        st(0, [h], z.BOT, "dropDepth", p=5),
        st(0, [], goal, "impIntro", p=6, phi=h),
    ])


def statement(text):
    """Read the actual emitted $p back as de Bruijn syntax independently of the writer."""
    tokens = iter(text.split("$p |- ")[1].split("$=", 1)[0].split())

    def parse(env):
        x = next(tokens)
        if x == "F.":
            return z.BOT
        if x == "A.":
            return z.all_(parse([next(tokens)] + env))
        if x == "(":
            a = parse(env)
            if next(tokens) != "->":
                raise ValueError("expected implication")
            b = parse(env)
            if next(tokens) != ")":
                raise ValueError("missing closing parenthesis")
            return z.imp(a, b)
        op = {"e.": z.mem, "=": z.eq}[next(tokens)]
        return op(env.index(x), env.index(next(tokens)))

    result = parse([])
    if list(tokens):
        raise ValueError("trailing statement tokens")
    return result


class ExportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.folder = Path(cls.tmp.name)
        subprocess.run([str(ROOT / "scripts/lean2zfc"), "suite", str(cls.folder)],
                       cwd=ROOT, check=True)
        cls.library = None
        if SET:
            (cls.folder / "set.mm").symlink_to(Path(SET).resolve())
            cls.library = Library(cls.folder / "set.mm")

    def cli(self, source, *args):
        return subprocess.run([sys.executable, str(ROOT / "validator/zfc2mm.py"),
                               str(self.folder / source), *args],
                              cwd=self.folder, capture_output=True, text=True)

    def test_compressed_references(self):
        self.assertEqual([number(i) for i in [1, 20, 21, 100, 120, 121]],
                         ["A", "T", "UA", "XT", "YT", "UUA"])

    def test_policy(self):
        for filename, flags in [("ok-choice.json", []), ("bad-choice-policy.json", ["--policy", "zfc"])]:
            proc = self.cli(filename, "--standalone", "denied.mm", *flags)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("Choice", proc.stderr)
            self.assertFalse((self.folder / "denied.mm").exists())
        proc = self.cli("ok-choice.json", "--policy", "zfc", "--standalone", "choice.mm")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("choice=yes", proc.stdout)
        self.assertIn("z-choice $a", (self.folder / "choice.mm").read_text())

    def test_rejections(self):
        bad = sorted(self.folder.glob("bad-*.json"))
        self.assertGreaterEqual(len(bad), 13)
        for path in bad:
            proc = self.cli(path.name, "--standalone", "bad.mm")
            self.assertNotEqual(proc.returncode, 0, path.name)
            self.assertIn("REJECTED", proc.stderr)
        other = json.loads((self.folder / "ok-union.json").read_text())["statement"]
        (self.folder / "other.json").write_text(json.dumps(other))
        for args in [("--expect-statement", "other.json"), ("--name", "a $. evil $a")]:
            proc = self.cli("ok-ext.json", "--standalone", "bad.mm", *args)
            self.assertNotEqual(proc.returncode, 0)
        self.assertFalse((self.folder / "bad.mm").exists())

    def test_selector_dag(self):
        src = self.folder / "bounded.dag.json"
        goal = self.folder / "bounded.stmt.json"
        subprocess.run([str(ROOT / "scripts/lean2zfc"), "choice", "zfc", str(src), str(goal)],
                       cwd=ROOT, check=True)
        doc = z.parse(src.read_text())
        expected = z.parse(goal.read_text())
        self.assertTrue(z.check(doc, theory="zfc", expect=expected)["choice_used"])
        with self.assertRaises(z.Reject):
            z.check(doc, theory="zf")
        for library in ([None, self.library] if self.library else [None]):
            text, report = zfc2mm.export(doc, "selector", "zfc", library)
            self.assertIn("choice=yes", report)
            self.assertIs(statement(text), expected)
            if MM:
                self.verify(text, "selector")

    def test_maximum_height(self):
        # Prove P → P from a single hypothesis, with no previously translated
        # subformulas to shorten the first traversal of P.
        nodes = [["bot"]] + [["imp", i, 0] for i in range(510)] + [["imp", 510, 510]]
        steps = [dict(rule=dict(op="hyp"), seq=dict(depth=0, hyps=[510], concl=510)),
                 dict(rule=dict(op="impIntro", p=0, phi=510), seq=dict(depth=0, hyps=[], concl=511))]
        doc = z.parse(json.dumps(dict(format=z.DAG_FORMAT, policy="zfOnly", statement=511,
                                      nodes=nodes, steps=steps)))
        z.check(doc)
        for library in ([None, self.library] if self.library else [None]):
            text, _ = zfc2mm.export(doc, "height", "zfOnly", library)
            self.assertIs(statement(text), doc["statement"])
            if MM:
                self.verify(text, "height")

    def test_bad_library(self):
        path = self.folder / "modified"
        path.mkdir()
        (path / "set.mm").write_text("$( unapproved database $)")
        proc = self.cli("ok-ext.json", "--setmm", "modified/out.mm")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("unmodified set.mm", proc.stderr)

    @unittest.skipUnless(SET, "set SET_MM to audit library proofs")
    def test_dependencies(self):
        for label in ["ac8", "ax-ac", "ax-ac2", "ax-dc", "ax-cc"]:
            with self.assertRaises(ValueError):
                self.library.audit([label], "zfOnly")
        self.assertTrue(set(self.library.audit(["ac8"], "zfc")) & {"ax-ac", "ax-ac2"})
        for policy in ["zfOnly", "zfc"]:
            for name in ["ax-groth", "ax-cnex", "unknown-proof"]:
                with self.assertRaises(ValueError):
                    self.library.audit([name], policy)

    def test_exports(self):
        cases = {"self": exists_self()}
        for p in sorted(self.folder.glob("ok-*.json")):
            cases[p.stem] = z.parse(p.read_text())
        self.assertGreaterEqual(len(cases), 13)
        for key, doc in cases.items():
            z.check(doc)
            policy = doc["policy"]
            for library in ([None, self.library] if self.library else [None]):
                text, report = zfc2mm.export(doc, key, policy, library)
                self.assertIs(statement(text), doc["statement"])
                self.assertEqual(text.count("$p |- "), 1)
                self.assertNotIn("?", text)
                self.assertEqual("choice=yes" in report, key == "ok-choice")
                if library:
                    self.assertNotIn("$a ", text)
                elif policy == "zfOnly":
                    self.assertNotIn("z-choice", text)
                if MM:
                    self.verify(text, key)
        if MM:
            # Even a well-formed closed statement must fail with a different proof.
            text, _ = zfc2mm.export(cases["self"], "wrong", "zfOnly")
            text = text.split("$p |- ")[0] + "$p |- F. $=" + text.split("$=", 1)[1]
            self.verify(text, "wrong", valid=False)

    @unittest.skipUnless(EXAMPLES and SET and MM, "set ZFC_EXAMPLES, SET_MM and METAMATH for named proofs")
    def test_named(self):
        for name in ("myNot_myNot", "empty_fn_ext", "Nat.zero_add"):
            with self.subTest(name=name):
                source = Path(EXAMPLES).resolve()
                expected = source / f"{name}.stmt.json"
                proc = self.cli(source / f"{name}.cert.json", "--expect-statement", expected,
                                "--name", name, "--standalone", "solo.mm", "--setmm", "lib.mm")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(proc.stdout.count("choice=no"), 2)
                for file in ("solo.mm", "lib.mm"):
                    text = (self.folder / file).read_text()
                    self.assertIs(statement(text), z.parse(expected.read_text()))
                    self.verify(text, name)

    @unittest.skipUnless(DAG and SET and MM, "set ZFC_DAG, SET_MM and METAMATH for arithmetic")
    def test_arithmetic(self):
        self.arithmetic("Nat.zero_add", "Nat.add_assoc", "Nat.add_comm", "Nat.mul_zero",
                        "Nat.mul_succ")

    # The reference verifier keeps the expanded formula of every step. It was killed
    # at 37.8 GB on this proof, so a default run must not start it.
    @unittest.skipUnless(LARGE and DAG and SET and MM, "set ZFC_LARGE too, needs over 37.8 GB of memory")
    def test_arithmetic_large(self):
        self.arithmetic("Nat.mul_comm")

    def arithmetic(self, *names):
        for name in names:
            with self.subTest(name=name):
                source = Path(DAG).resolve()
                goal = source / f"{name}.stmt.json"
                proc = self.cli(source / f"{name}.dag.json", "--expect-statement", goal,
                                "--name", name, "--standalone", "solo.mm", "--setmm", "lib.mm")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(proc.stdout.count("choice=no"), 2)
                for file in ("solo.mm", "lib.mm"):
                    text = (self.folder / file).read_text()
                    self.assertIs(statement(text), z.parse(goal.read_text()))
                    self.verify(text, name)
                    print(name, file, len(text))

    def verify(self, text, key, valid=True):
        (self.folder / "out.mm").write_text(text)
        result = subprocess.run([str(Path(MM).resolve()), "read out.mm",
                                 "verify proof l2zfc.*", "exit"], cwd=self.folder,
                                capture_output=True, text=True)
        log = result.stdout + result.stderr
        # The reference executable can exit successfully after an MM error.
        self.assertIn("verify proof l2zfc.*", log)
        self.assertIn("l2zfc." + key, log.split("verify proof l2zfc.*", 1)[1])
        self.assertEqual(result.returncode == 0 and "?" not in log, valid,
                         f"exit status {result.returncode}\n{log[-1200:]}")


if __name__ == "__main__":
    unittest.main()
