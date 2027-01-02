#!/usr/bin/env python3
"""Check what the axioms in validator/zfc_check.py say by evaluating them in finite structures.

    python3 tests/test_axioms.py            (needs neither Lean nor Leap)

This covers the formulas written down in Python. The shared suite in test_validator.py checks
that the Lean checker uses the same ones.
"""

import itertools
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "validator"))
import zfc_check  # noqa: E402
from zfc_check import all_, conj, eq, ex, imp, mem  # noqa: E402


def holds(f, sets, env=()):
    """Evaluate f. sets[x] is the set of elements of x, and env[i] is the value of index i."""
    if f.k == "mem":
        return env[f.a] in sets[env[f.b]]
    if f.k == "eq":
        return env[f.a] == env[f.b]
    if f.k == "bot":
        return False
    if f.k == "imp":
        return not holds(f.a, sets, env) or holds(f.b, sets, env)
    assert f.k == "all", f.k
    return all(holds(f.a, sets, (x,) + env) for x in range(len(sets)))


def sets_below_rank(n):
    """The hereditarily finite sets of rank below n, numbered from 0."""
    level = []
    for _ in range(n):
        level = [frozenset(s) for size in range(len(level) + 1)
                 for s in itertools.combinations(level, size)]
    return [frozenset(i for i, x in enumerate(level) if x in y) for y in level]


def structures(size):
    """Every membership relation on `size` objects."""
    subsets = [frozenset(s) for n in range(size + 1)
               for s in itertools.combinations(range(size), n)]
    return itertools.product(subsets, repeat=size)


def textbook(sets):
    """What each axiom says about given values of its outer variables, in terms of Python sets."""
    every = range(len(sets))

    def has(elements):
        """Some object has exactly these elements."""
        return frozenset(elements) in sets

    def disjoint(f):
        return all(sets[x] for x in sets[f]) and all(
            x == y or not sets[x] & sets[y] for x in sets[f] for y in sets[f])

    def replaced(a, rel):
        """If rel gives each element of a exactly one value, those values form a set."""
        values = [[y for y in every if rel(x, y)] for x in sets[a]]
        return any(len(v) != 1 for v in values) or has(v[0] for v in values)

    return {
        "ext": lambda x, y: x == y or sets[x] != sets[y],
        "emptySet": lambda: has([]),
        "pairing": lambda a, b: has([a, b]),
        "union": lambda f: has(z for y in sets[f] for z in sets[y]),
        "powerset": lambda x: has(z for z in every if sets[z] <= sets[x]),
        "infinity, start": lambda w: any(not sets[e] for e in sets[w]),
        "infinity, step": lambda w, x: x not in sets[w] or any(
            sets[s] == sets[x] | {x} for s in sets[w]),
        "regularity": lambda x: not sets[x] or any(not sets[y] & sets[x] for y in sets[x]),
        "choice": lambda f: not disjoint(f) or any(
            all(len(sets[x] & c) == 1 for x in sets[f]) for c in sets),
        "separation": lambda p, a: has(
            z for z in sets[a] if a not in sets[z] or z in sets[p]),
        "replacement": lambda p, a: replaced(
            a, lambda x, y: y in sets[x] and (y not in sets[a] or y in sets[p])),
    }


class Axioms(unittest.TestCase):
    def test_sixteen_sets(self):
        sets = sets_below_rank(4)
        self.assertEqual(len(sets), 16)
        # Pairs and powersets of the sets of rank 3 have rank 4, so they are missing here.
        # Infinity fails in every finite structure.
        self.assertEqual({name: holds(axiom, sets) for name, axiom in zfc_check.AXIOMS.items()},
                         dict(ext=True, emptySet=True, pairing=False, union=True, powerset=False,
                              infinity=False, regularity=True, choice=True))
        self.assertTrue(holds(zfc_check.separation(mem(0, 2)), sets))
        self.assertTrue(holds(zfc_check.replacement(eq(0, 1)), sets))

    def test_small_structures(self):
        formulas = dict(zfc_check.AXIOMS)
        # No finite structure satisfies Infinity, so check its two halves for every candidate w.
        # Undo the encoding of ex and conj to reach them.
        both = formulas.pop("infinity").a.a.a
        start, step = both.a.a, both.a.b.a
        self.assertIs(zfc_check.AXIOMS["infinity"], ex(conj(start, step)))
        formulas["infinity, start"], formulas["infinity, step"] = all_(start), all_(step)
        # Instances with a parameter p. They use every variable that the schema provides.
        formulas["separation"] = all_(zfc_check.separation(imp(mem(2, 0), mem(0, 3))))
        formulas["replacement"] = all_(zfc_check.replacement(
            conj(mem(1, 0), imp(mem(1, 2), mem(1, 4)))))

        # Three objects cannot tell Union from its weaker form, where the set may have extra
        # elements. Here the members of 2 are {0} and {2}, and only 3 contains both 0 and 2.
        four = tuple(map(frozenset, ([0], [2], [0, 1], [0, 2, 3])))
        for sets in itertools.chain(structures(1), structures(2), structures(3), [four]):
            expected = textbook(sets)
            self.assertEqual(set(formulas), set(expected))
            for name, f in formulas.items():
                outer = 0
                while f.k == "all":
                    f, outer = f.a, outer + 1
                for values in itertools.product(range(len(sets)), repeat=outer):
                    # Index 0 is the variable bound last.
                    if holds(f, sets, values[::-1]) != expected[name](*values):
                        self.fail(f"{name} is wrong for {values} when the sets are {sets}")


if __name__ == "__main__":
    unittest.main()
