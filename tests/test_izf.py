#!/usr/bin/env python3
"""Tests for validator/izf_check.py, and a comparison with the Lean checker for IZF.

    python3 tests/test_izf.py                 everything (needs Leap, see scripts/lean2zfc)
    python3 tests/test_izf.py Meaning Rules   the parts that need only Python

1. Meaning: each axiom and schema is evaluated in every structure with up to three objects.
2. Rules: proofs that break a binder or scope condition must be rejected.
3. Agreement: both checkers see the same examples, schema instances, source goals and
   randomly damaged proofs, and must give the same verdicts.
"""

import copy
import itertools
import json
import pathlib
import random
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "validator"))
sys.path.insert(0, str(ROOT / "tests"))
import izf_check as izf  # noqa: E402
from test_axioms import sets_below_rank, structures  # noqa: E402
from test_validator import lean, run_named  # noqa: E402
from zfc_check import Reject, parse  # noqa: E402

MUTANTS = 400
INSTANCES = 120
GOALS = 300

# ------------------------------------------------------------------------------------------------
# File syntax with de Bruijn indices, written by hand
# ------------------------------------------------------------------------------------------------


def mem(i, j): return {"mem": {"i": i, "j": j}}
def eq(i, j): return {"eq": {"i": i, "j": j}}
def imp(p, q): return {"imp": {"p": p, "q": q}}
def conj(p, q): return {"conj": {"p": p, "q": q}}
def disj(p, q): return {"disj": {"p": p, "q": q}}
def every(p): return {"all": {"body": p}}
def some(p): return {"ex": {"body": p}}
def iff(p, q): return conj(imp(p, q), imp(q, p))
def ax(name, **args): return {"ax": {"a": {name: args} if args else name}}
def hyp(i): return {"hyp": {"index": i}}
def impI(p, d): return {"impI": {"premise": p, "body": d}}
def allI(d): return {"allI": {"body": d}}
def document(statement, proof, theory="izf"):
    return {"format": izf.FORMAT, "logic": "intuitionistic", "theory": theory,
            "statement": statement, "proof": proof}


def verdict(doc, theory="izf", expect=None):
    try:
        izf.check(doc, theory, None if expect is None else izf.read_formula(expect, 0))
        return True
    except Reject:
        return False


class Structure:
    """Evaluate formulas of izf_check classically, where sets[x] holds the elements of x."""

    def __init__(self, sets):
        self.sets, self.known, self.reach = list(sets), {}, {}

    def slots(self, f):
        """How many enclosing binders f can see."""
        if id(f) not in self.reach:
            if f[0] in ("mem", "eq"):
                n = max(0, -f[1], -f[2])
            else:
                n = max((self.slots(g) for g in f[1:]), default=0) - (f[0] in ("all", "ex"))
            self.reach[id(f)] = f, max(n, 0)
        return self.reach[id(f)][1]

    def holds(self, f, free=(), bound=()):
        op = f[0]
        if op in ("mem", "eq"):
            x, y = (free[v] if v >= 0 else bound[v] for v in f[1:])
            return x in self.sets[y] if op == "mem" else x == y
        if op == "bot":
            return False
        if op in ("all", "ex"):
            n = self.slots(f)
            bound = bound[len(bound) - n:]
            key = id(f), free, bound
            if key not in self.known:
                self.known[key] = (all if op == "all" else any)(
                    self.holds(f[1], free, bound + (x,)) for x in range(len(self.sets)))
            return self.known[key]
        p = self.holds(f[1], free, bound)
        if op == "imp":
            return not p or self.holds(f[2], free, bound)
        return p and self.holds(f[2], free, bound) if op == "conj" \
            else p or self.holds(f[2], free, bound)


class Meaning(unittest.TestCase):
    def test_small_structures(self):
        # Each schema instance uses all its slots and one outer parameter p, at level zero.
        bad = izf.conj(izf.mem(-1, -2), izf.imp(izf.mem(-2, -1), izf.mem(-1, 0)))
        rel = izf.conj(izf.mem(-1, -2), izf.imp(izf.mem(-1, -3), izf.mem(-1, 0)))
        one = izf.mem(-1, 0)
        formulas = {**izf.AXIOMS, "separation": izf.separation(bad),
                    "collection": izf.collection(rel), "induction": izf.set_induction(one)}
        del formulas["infinity"]
        halves = izf.AXIOMS["infinity"][1]
        self.assertEqual(halves[0], "conj")

        for sets in itertools.chain(structures(1), structures(2), structures(3)):
            objects, holds = range(len(sets)), Structure(sets).holds

            def has(elements):
                return frozenset(elements) in sets

            def closed_under_induction(p):
                return all(x in sets[p] for x in objects) or any(
                    sets[x] <= sets[p] and x not in sets[p] for x in objects)

            def related(p, a, x):
                return [y for y in sets[x] if y not in sets[a] or y in sets[p]]

            expected = {
                "extensionality": len(set(sets)) == len(sets),
                "empty": has([]),
                "pairing": all(has([a, b]) for a in objects for b in objects),
                "union": all(has(z for y in sets[f] for z in sets[y]) for f in objects),
                "powerset": all(has(z for z in objects if sets[z] <= sets[x]) for x in objects),
            }
            for p in objects:
                expected["separation"] = all(
                    has(z for z in sets[a] if a not in sets[z] or z in sets[p]) for a in objects)
                expected["collection"] = all(
                    any(not related(p, a, x) for x in sets[a])
                    or any(all(set(related(p, a, x)) & b for x in sets[a]) for b in sets)
                    for a in objects)
                expected["induction"] = closed_under_induction(p)
                for name, f in formulas.items():
                    self.assertEqual(holds(f, (p,)), expected[name], (name, p, sets))
            # No finite structure satisfies Infinity, so evaluate its two halves for every set.
            for w in objects:
                start, step = (holds(h, (), (w,)) for h in halves[1:])
                self.assertEqual(start, any(not sets[e] for e in sets[w]))
                self.assertEqual(step, all(any(sets[s] == sets[x] | {x} for s in sets[w])
                                           for x in sets[w]))

    def test_natural_numbers(self):
        """The notions used by weak continuity, for graphs on the number 2 = {0, 1}."""
        sets = sets_below_rank(4)

        def named(elements):
            elements = frozenset(elements)
            if elements not in sets:
                sets.append(elements)
            return sets.index(elements)

        zero = named([])
        one = named([zero])
        two = named([zero, one])
        numbers = [zero, one]
        pair = {(x, y): named([named([x]), named([x, y])]) for x in numbers for y in numbers}
        graphs = {named(pair[q] for q in some_pairs): set(some_pairs) for n in range(5)
                  for some_pairs in itertools.combinations(pair, n)}
        self.assertEqual(len(graphs), 16)
        holds = Structure(sets).holds
        everything = range(len(sets))
        for x in numbers:
            self.assertEqual([s for s in everything if holds(izf.is_successor(0, 1), (s, x))],
                             [named([*sets[x], x])])
            for y in numbers:
                self.assertEqual([p for p in everything if holds(izf.is_pair(0, 1, 2), (p, x, y))],
                                 [pair[x, y]])
        value = izf.value(0, 1, 2)
        # A sequence f on w consists of pairs, and each x in w has a y in w with a value
        # clause and a uniqueness clause. Uniqueness ranges over every z, but {x, z} is
        # missing here for z of the highest rank, and then "p = (x, z)" says too little.
        # Evaluate that clause for the z of rank below 3, where all these sets exist.
        consists_of_pairs, total = izf.is_sequence(0, 1)[1:]
        clauses = total[1][2][1][2]
        self.assertEqual(total, izf.every_in(1, lambda x: izf.some_in(1, lambda y: izf.conj(
            izf.value(0, x, y), izf.every(lambda z: izf.imp(izf.value(0, x, z), izf.eq(z, y)))))))
        low = [named(x) for x in {frozenset(), frozenset([zero]), frozenset([one]), sets[two]}]
        for f, points in graphs.items():
            for q in pair:
                self.assertEqual(holds(value, (f, *q)), q in points)
            functional = sorted(x for x, _ in points) == sorted(numbers)
            self.assertEqual(holds(consists_of_pairs, (f, two)) and all(
                any(holds(clauses[1], (f, two), (x, y)) and all(
                    holds(clauses[2][1], (f, two), (x, y, z)) for z in low)
                    for y in numbers) for x in numbers), functional, points)
        agree = izf.agree(0, 1, 2)
        for f, g in itertools.product(graphs, repeat=2):
            for k in (zero, one, two):
                same = all((q in graphs[f]) == (q in graphs[g]) for q in pair if q[0] in sets[k])
                self.assertEqual(holds(agree, (f, g, k)), same)


class Rules(unittest.TestCase):
    def test_schema_slots(self):
        russell = ax("separation", predicate=imp(mem(0, 0), "bot"))
        plain = every(some(every(iff(mem(0, 1), conj(mem(0, 2), imp(mem(0, 0), "bot"))))))
        self.assertTrue(verdict(document(plain, russell)))
        # Slot 1 is the given set. Reading it as the new set would be inconsistent.
        outer = ax("separation", predicate=imp(mem(0, 1), "bot"))
        self.assertTrue(verdict(document(
            every(some(every(iff(mem(0, 1), conj(mem(0, 2), imp(mem(0, 2), "bot")))))), outer)))
        self.assertFalse(verdict(document(
            every(some(every(iff(mem(0, 1), conj(mem(0, 2), imp(mem(0, 1), "bot")))))), outer)))
        for name, field, free in [("separation", "predicate", 2), ("collection", "relation", 3),
                                  ("setInduction", "predicate", 1)]:
            with self.assertRaisesRegex(Reject, "unbound variable"):
                izf.check(document("bot", ax(name, **{field: mem(0, free)})))

    def test_binders(self):
        h = mem(0, 0)
        general = allI(impI(h, allI(hyp(0))))
        self.assertTrue(verdict(document(every(imp(h, every(mem(1, 1)))), general, "none"), "none"))
        self.assertFalse(verdict(document(every(imp(h, every(h))), general, "none"), "none"))
        # A witness must not leave its branch.
        escape = allI(impI(some(mem(0, 1)), {"exE": {
            "goal": mem(0, 0), "existence": hyp(0), "branch": hyp(0)}}))
        self.assertFalse(verdict(document(every(imp(some(mem(0, 1)), mem(0, 0))), escape, "none"), "none"))
        # Substitution leaves the variable bound inside the template alone.
        body = every(mem(0, 1))
        proof = allI(allI(impI(eq(1, 0), impI(every(mem(0, 2)), {"eqSubst": {
            "body": body, "e": hyp(1), "d": hyp(0)}}))))
        goal = every(every(imp(eq(1, 0), imp(every(mem(0, 2)), every(mem(0, 1))))))
        self.assertTrue(verdict(document(goal, proof, "none"), "none"))
        fresh = {"fresh": {"goal": some(eq(0, 0)), "d": {"exI": {
            "body": eq(0, 0), "witness": 0, "d": {"eqRefl": {"i": 0}}}}}}
        self.assertTrue(verdict(document(some(eq(0, 0)), fresh, "none"), "none"))
        self.assertFalse(verdict(document(some(eq(0, 0)), fresh["fresh"]["d"], "none"), "none"))

    def test_malformed(self):
        good = document(imp("bot", "bot"), impI("bot", hyp(0)), "none")
        self.assertTrue(verdict(good, "none"))
        self.assertFalse(verdict(good))
        for bad in [dict(good, logic="classical"), dict(good, format="lean2zfc.pzfc.v0"),
                    dict(good, extra=None), dict(good, proof=impI("bot", hyp(True))),
                    dict(good, proof=impI("bot", {"hyp": {"index": 0, "more": 0}})),
                    dict(good, proof=impI("bot", {"dne": {"d": hyp(0)}})),
                    dict(good, proof=impI("bot", hyp(-1))), dict(good, proof="hyp"), [], "bot"]:
            self.assertFalse(verdict(bad, "none"), bad)
        with self.assertRaises(Reject):
            parse('{"format": 1, "format": 2}')
        deep = hyp(0)
        for _ in range(100_000):
            deep = {"andL": {"d": deep}}
        with self.assertRaisesRegex(Reject, "resource limit"):
            izf.check(document("bot", deep, "none"), "none")


# ------------------------------------------------------------------------------------------------
# Random inputs
# ------------------------------------------------------------------------------------------------

def random_formula(rng, free, height=3):
    """A formula whose indices are below `free`, apart from its own binders."""
    kind = rng.randrange(8) if height else rng.randrange(3)
    if kind == 2:
        return "bot"
    if kind < 2:
        return (mem, eq)[kind](rng.randrange(free), rng.randrange(free))
    if kind in (3, 4):
        return (every, some)[kind - 3](random_formula(rng, free + 1, height - 1))
    return (imp, conj, disj)[kind - 5](
        random_formula(rng, free, height - 1), random_formula(rng, free, height - 1))


def random_goal(rng):
    """A source goal that is usually, but not always, well typed."""
    params = []
    for i in range(rng.randrange(4)):
        sets = [p for p in range(i) if params[p] == "set"]
        if rng.random() < 0.5:
            params.append("set")
        else:
            params.append({"pred": {"A": rng.choice(
                ["empty", "unit"] + [{"param": {"i": p}} for p in sets])}})
    slip = rng.random() < 0.3

    def type_():
        sets = [p for p in range(len(params)) if params[p] == "set"]
        if slip and rng.random() < 0.1:
            return {"param": {"i": rng.randrange(4)}}
        return rng.choice(["empty", "unit"] + 2 * [{"param": {"i": p}} for p in sets])

    def term(ty, scope):
        found = [{"var": {"i": i}} for i, t in enumerate(scope) if t == ty]
        if ty == "unit":
            found.append("star")
        if slip and rng.random() < 0.1 or not found:
            return None if not slip else rng.choice(["star", {"var": {"i": rng.randrange(4)}}])
        return rng.choice(found)

    def statement(scope, height):
        kind = rng.randrange(9) if height else rng.randrange(4)
        if kind < 2:
            ty = rng.choice(list(scope) + ["unit"])
            a, b = term(ty, scope), term(ty, scope)
            return {"eq": {"a": a, "b": b}} if a and b else "bot"
        if kind < 4:
            preds = [i for i, p in enumerate(params) if p != "set"]
            if not preds:
                return "bot"
            i = rng.choice(preds)
            a = term(params[i]["pred"]["A"], scope)
            return {"holds": {"i": i, "a": a}} if a else "bot"
        if kind < 6:
            ty = type_()
            return {("all", "ex")[kind - 4]: {"A": ty, "body": statement((ty,) + scope, height - 1)}}
        return (imp, conj, disj)[kind - 6](statement(scope, height - 1), statement(scope, height - 1))

    return {"format": izf.SOURCE_FORMAT, "params": params, "body": statement((), 4)}


def places(tree):
    """Every (container, key) in a JSON tree."""
    found, todo = [], [tree]
    while todo:
        x = todo.pop()
        for k in (x if isinstance(x, dict) else range(len(x)) if isinstance(x, list) else ()):
            found.append((x, k))
            todo.append(x[k])
    return found


SWAPS = [("andL", "andR"), ("conj", "disj"), ("conj", "imp"), ("all", "ex"), ("mem", "eq"),
         ("separation", "setInduction"), ("collection", "weakContinuity")]


def damage(doc, rng):
    """Change one place in the proof or the statement."""
    doc = copy.deepcopy(doc)
    part = "statement" if rng.random() < 0.15 else "proof"
    spots = places({part: doc[part]})[1:]
    kind = rng.randrange(5)
    if kind == 0:
        spots = [(x, k) for x, k in spots if type(x[k]) is int]
        if spots:
            x, k = rng.choice(spots)
            x[k] = max(0, x[k] + rng.choice([-2, -1, 1, 2]))
    elif kind == 1:
        names = {a: b for pair in SWAPS for a, b in (pair, pair[::-1])}
        spots = [(x, k) for x, k in spots if k in names and len(x) == 1]
        if spots:
            x, k = rng.choice(spots)
            x[names[k]] = x.pop(k)
    elif kind == 2:
        # Exchange two fields of one node, such as the two sides of an implication.
        nodes = [x[k] for x, k in spots if isinstance(x[k], dict) and len(x[k]) > 1]
        if nodes:
            x = rng.choice(nodes)
            a, b = rng.sample(sorted(x), 2)
            x[a], x[b] = x[b], x[a]
    elif kind == 3:
        # Graft one part of the proof onto another.
        if spots:
            x, k = rng.choice(spots)
            y, j = rng.choice(spots)
            x[k] = copy.deepcopy(y[j])
    elif spots:
        x, k = rng.choice(spots)
        x[k] = rng.choice(["bot", 0, None, hyp(0), eq(0, 0)])
    return doc


class Agreement(unittest.TestCase):
    """Lean reads many pairs per run, because each run starts a new process."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = pathlib.Path(cls.tmp.name)
        names = ["Examples.singleton", "Examples.irreflexive", "Examples.collectSingletons",
                 "Examples.outside"]
        names += ["Encoding." + n for n in (
            "emptyExists", "emptyUnique", "emptySubset", "unitExists", "unitUnique", "unitStar",
            "unitEta", "unitSubset")]
        cls.sources = ["emptyAll", "unitInduction", "unitSubsingleton", "unitInhabited", "swap",
                       "inhabited", "transport"]
        commands = ["import Lean2ZFC", "open Lean2ZFC.IZF"]
        cls.pairs = {}
        for name in names + ["Source.Examples." + n for n in cls.sources] + ["Examples.finiteInput"]:
            short = name.split(".")[-1]
            files = [cls.dir / f"{short}{suffix}.json" for suffix in ("", ".stmt", ".src")]
            term = f"(({name}, {name}Proof) : Certificate)" \
                if name in names[:4] else name
            mode = "izf with brouwer" if short == "finiteInput" else "izf"
            paths = files if short in cls.sources else files[:2]
            commands += [f"def {short}C := {term}",
                         f"#certify {short}C using {mode} to " + " ".join(f'"{p}"' for p in paths)]
            cls.pairs[short] = files
        run_named(commands)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def lean(self, command, pairs):
        """The verdict of Lean for each pair of files."""
        _, out = lean("izf", *command, *(f for pair in pairs for f in pair))
        good = {line.split(": ")[0] for line in out.splitlines()
                if line.endswith((": TRANSLATED", ": ACCEPTED logic=intuitionistic theory=izf",
                                  ": ACCEPTED logic=intuitionistic theory=izf+brouwer"))}
        bad = {line.split(": ")[0] for line in out.splitlines() if ": REJECTED: " in line}
        self.assertEqual(good | bad, {str(p[0]) for p in pairs}, out[-2000:])
        self.assertFalse(good & bad)
        return [str(p[0]) in good for p in pairs]

    def write(self, name, value):
        path = self.dir / name
        path.write_text(json.dumps(value))
        return path

    def test_examples(self):
        base = []
        for name, (cert, stmt, _) in self.pairs.items():
            theory = "izf+brouwer" if name == "finiteInput" else "izf"
            doc, goal = parse(cert.read_text()), parse(stmt.read_text())
            self.assertTrue(verdict(doc, theory, goal), name)
            self.assertFalse(verdict(doc, theory, "bot"), name)
            self.assertFalse(verdict(doc, "none", goal), name)
            if theory == "izf":
                base.append((cert, stmt))
            # Python writes back exactly the formula that it read.
            self.assertEqual(izf.write_formula(izf.read_formula(goal, 0)), goal)
        self.assertEqual(self.lean(["check"], base), [True] * len(base))

    def test_sources(self):
        """Each claim is translated here, and only the matching proof is accepted for it."""
        goals = {n: izf.translate(parse(self.pairs[n][2].read_text())) for n in self.sources}
        pairs, expected = [], []
        for name in self.sources:
            doc = parse(self.pairs[name][0].read_text())
            for other in self.sources:
                try:
                    izf.check(doc, "izf", goals[other])
                    ok = True
                except Reject:
                    ok = False
                self.assertEqual(ok, name == other)
            # Dropping the first premise, if there is one, must not go unnoticed.
            claim = json.loads(self.pairs[name][2].read_text())
            if "imp" in claim["body"]:
                claim["body"] = claim["body"]["imp"]["q"]
                with self.assertRaises(Reject):
                    izf.check(doc, "izf", izf.translate(claim))
                copied = self.dir / f"{name}.copy.json"
                copied.write_bytes(self.pairs[name][0].read_bytes())
                pairs.append((copied, self.write(f"{name}.weak.src.json", claim)))
                expected.append(False)
            pairs.append((self.pairs[name][0], self.pairs[name][2]))
            expected.append(True)
        self.assertGreater(expected.count(False), 2)
        self.assertEqual(self.lean(["source", "check"], pairs), expected)

    def test_random_goals(self):
        """Two translations of the same source claims, one with indices and one with names."""
        rng, pairs, mine = random.Random(3), [], []
        for i in range(GOALS):
            goal = random_goal(rng)
            pairs.append((self.write(f"goal-{i}.json", goal), self.dir / f"goal-{i}.out.json"))
            try:
                mine.append(izf.write_formula(izf.translate(goal)))
            except Reject:
                mine.append(None)
        verdicts = self.lean(["source", "translate"], pairs)
        for (source, out), ok, formula in zip(pairs, verdicts, mine):
            self.assertEqual(ok, formula is not None, source.read_text())
            if ok:
                self.assertEqual(json.loads(out.read_text()), formula, source.read_text())
        rejected = mine.count(None)
        print(f"\n{GOALS} source goals, same translation; {rejected} rejected by both")
        self.assertTrue(10 < rejected < GOALS // 2)

    def test_random_schemas(self):
        """Random instances with outer parameters. Python computes the statement."""
        rng, pairs, expected = random.Random(5), [], []
        names = sorted(izf.SCHEMAS)
        for i in range(INSTANCES):
            name = names[i % len(names)]
            field, slots, build = izf.SCHEMAS[name]
            outer = rng.randrange(3)
            argument = random_formula(rng, slots + outer + (rng.random() < 0.1))
            proof = ax(name, **{field: argument})
            try:
                statement = build(izf.read_formula(argument, outer, slots))
            except Reject:
                statement = izf.BOT
                ok = False
            else:
                ok = True
            for level in reversed(range(outer)):
                statement, proof = ("all", izf.bind(statement, level)), allI(proof)
            doc = document(izf.write_formula(statement), proof, "izf+brouwer")
            self.assertEqual(verdict(doc, "izf+brouwer"), ok)
            pairs.append((self.write(f"schema-{i}.json", doc),
                          self.write(f"schema-{i}.stmt.json", doc["statement"])))
            expected.append(ok)
        self.assertGreater(expected.count(True), INSTANCES // 2)
        self.assertEqual(self.lean(["with", "brouwer", "check"], pairs), expected)

    def test_mutants(self):
        rng, pairs, mine = random.Random(7), [], []
        docs = [json.loads(cert.read_text()) for name, (cert, _, _) in self.pairs.items()
                if name != "finiteInput"]
        for i in range(MUTANTS):
            doc = damage(rng.choice(docs), rng)
            pairs.append((self.write(f"mutant-{i}.json", doc),
                          self.write(f"mutant-{i}.stmt.json", doc["statement"])))
            mine.append(verdict(parse(pairs[-1][0].read_text())))
        for (path, _), a, b in zip(pairs, mine, self.lean(["check"], pairs)):
            self.assertEqual(a, b, path.read_text())
        print(f"\n{MUTANTS} damaged proofs, both checkers agree; {sum(mine)} still valid")
        self.assertTrue(0 < sum(mine) < MUTANTS // 2)


if __name__ == "__main__":
    unittest.main()
