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
from zfc_check import eq, mem  # noqa: E402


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


if __name__ == "__main__":
    unittest.main()
