#!/usr/bin/env python3
"""Standalone validator for first-order intuitionistic certificates (docs/IZF.md).

It shares no code with the Lean checker and treats binders differently. The files use
de Bruijn indices. Here a free variable is a level, which keeps its value under a new binder,
so hypotheses are never shifted. Axioms and schemas are written with named variables.

    izf_check.py CERT.json [--theory none|izf|izf+brouwer]
                 [--expect-statement STMT.json] [--expect-source SOURCE.json]

Exit status: 0 accepted, 1 rejected, 2 usage or I/O error.

Acceptance means that the certificate derives ITS OWN `statement` in the selected theory.
Use `--expect-statement` to fix the claim. With `--expect-source` the claim is a goal of the
small source language, and this program translates it without relying on the Lean compiler.
"""

import argparse
import itertools
import sys

from zfc_check import Reject, _fields, _idx, _tag, parse

FORMAT = "lean2zfc.izf.v1"
SOURCE_FORMAT = "lean2zfc.izf.source.v1"
THEORIES = ("none", "izf", "izf+brouwer")

# ------------------------------------------------------------------------------------------------
# Formulas are nested tuples. A variable is an integer: a level if it is free (0 is the
# outermost), and -1-i if it is bound by the i-th enclosing quantifier.
# ------------------------------------------------------------------------------------------------

BOT = ("bot",)
_fresh = itertools.count(1 << 40)


def mem(x, y): return "mem", x, y
def eq(x, y): return "eq", x, y
def imp(p, q): return "imp", p, q
def conj(p, q): return "conj", p, q
def disj(p, q): return "disj", p, q
def neg(p): return imp(p, BOT)
def iff(p, q): return conj(imp(p, q), imp(q, p))


def _vars(f, change, k=0):
    """Apply change(variable, number of quantifiers passed) to every variable of f."""
    op = f[0]
    if op in ("mem", "eq"):
        return op, change(f[1], k), change(f[2], k)
    if op == "bot":
        return f
    if op in ("all", "ex"):
        return op, _vars(f[1], change, k + 1)
    return op, _vars(f[1], change, k), _vars(f[2], change, k)


def fill(body, *values):
    """Replace the slots of a body, slot 0 by the first value and so on."""
    return _vars(body, lambda x, k: values[-1 - x - k] if x < -k else x)


def bind(f, level):
    """Turn a free variable into slot 0."""
    return _vars(f, lambda x, k: -1 - k if x == level else x)


def _quantifier(op):
    def build(body):
        x = next(_fresh)
        return op, bind(body(x), x)
    return build


every, some = _quantifier("all"), _quantifier("ex")


def read_formula(obj, depth, slots=0):
    """Read a formula in a context of `depth` variables below `slots` extra binders."""
    if obj == "bot":
        return BOT
    op, args = _tag(obj)
    if op in ("mem", "eq"):
        def variable(i):
            if _idx(i) < slots:
                return -1 - i
            if i >= slots + depth:
                raise Reject(f"unbound variable {i}")
            return depth - 1 - (i - slots)
        i, j = _fields(args, "i", "j")
        return op, variable(i), variable(j)
    if op in ("imp", "conj", "disj"):
        p, q = _fields(args, "p", "q")
        return op, read_formula(p, depth, slots), read_formula(q, depth, slots)
    if op in ("all", "ex"):
        return op, read_formula(_fields(args, "body")[0], depth, slots + 1)
    raise Reject(f"unknown formula constructor {op!r}")


def write_formula(f):
    """The file representation of a closed formula."""
    op = f[0]
    if op == "bot":
        return "bot"
    if op in ("mem", "eq"):
        return {op: {"i": -1 - f[1], "j": -1 - f[2]}}
    if op in ("all", "ex"):
        return {op: {"body": write_formula(f[1])}}
    return {op: {"p": write_formula(f[1]), "q": write_formula(f[2])}}


# ------------------------------------------------------------------------------------------------
# Set-theoretic notions and axioms
# ------------------------------------------------------------------------------------------------

def every_in(a, body): return every(lambda x: imp(mem(x, a), body(x)))
def some_in(a, body): return some(lambda x: conj(mem(x, a), body(x)))
def is_empty(x): return every(lambda z: neg(mem(z, x)))
def is_unit(u): return every(lambda z: iff(mem(z, u), is_empty(z)))


def is_successor(s, x):
    return every(lambda z: iff(mem(z, s), disj(mem(z, x), eq(z, x))))


def inductive(w):
    return conj(some_in(w, is_empty), every_in(w, lambda x: some_in(w, lambda s: is_successor(s, x))))


def is_omega(w):
    return conj(inductive(w), every(lambda v: imp(inductive(v), every_in(w, lambda x: mem(x, v)))))


def is_pair(p, x, y):
    """p = {{x}, {x, y}}."""
    def one(z): return every(lambda u: iff(mem(u, z), eq(u, x)))
    def two(z): return every(lambda u: iff(mem(u, z), disj(eq(u, x), eq(u, y))))
    return every(lambda z: iff(mem(z, p), disj(one(z), two(z))))


def value(f, x, y):
    return some_in(f, lambda p: is_pair(p, x, y))


def is_sequence(f, w):
    return conj(
        every_in(f, lambda p: some_in(w, lambda x: some_in(w, lambda y: is_pair(p, x, y)))),
        every_in(w, lambda x: some_in(w, lambda y: conj(
            value(f, x, y), every(lambda z: imp(value(f, x, z), eq(z, y)))))))


def agree(a, b, k):
    return every_in(k, lambda i: every(lambda y: iff(value(a, i, y), value(b, i, y))))


AXIOMS = {
    "extensionality": every(lambda x: every(lambda y: imp(
        every(lambda z: iff(mem(z, x), mem(z, y))), eq(x, y)))),
    "empty": some(is_empty),
    "pairing": every(lambda a: every(lambda b: some(lambda c: every(lambda z: iff(
        mem(z, c), disj(eq(z, a), eq(z, b))))))),
    "union": every(lambda f: some(lambda u: every(lambda z: iff(
        mem(z, u), some_in(f, lambda y: mem(z, y)))))),
    "powerset": every(lambda x: some(lambda p: every(lambda z: iff(
        mem(z, p), every_in(z, lambda w: mem(w, x)))))),
    "infinity": some(inductive),
}


def separation(p):
    """p sees z, a. The separated set b is not available to it."""
    return every(lambda a: some(lambda b: every(lambda z: iff(
        mem(z, b), conj(mem(z, a), fill(p, z, a))))))


def collection(r):
    """r sees y, x, a. No uniqueness is required."""
    return every(lambda a: imp(
        every_in(a, lambda x: some(lambda y: fill(r, y, x, a))),
        some(lambda b: every_in(a, lambda x: some_in(b, lambda y: fill(r, y, x, a))))))


def set_induction(p):
    """p sees x."""
    return imp(every(lambda x: imp(every_in(x, lambda y: fill(p, y)), fill(p, x))),
               every(lambda x: fill(p, x)))


def weak_continuity(r):
    """r sees n, a, w, where w is the set of natural numbers."""
    def sequences(w, body): return every(lambda a: imp(is_sequence(a, w), body(a)))
    return every(lambda w: imp(is_omega(w), imp(
        sequences(w, lambda a: some_in(w, lambda n: fill(r, n, a, w))),
        sequences(w, lambda a: some_in(w, lambda k: some_in(w, lambda n: sequences(
            w, lambda b: imp(agree(a, b, k), fill(r, n, b, w)))))))))


# Name: field, number of slots, builder.
SCHEMAS = {
    "separation": ("predicate", 2, separation),
    "collection": ("relation", 3, collection),
    "setInduction": ("predicate", 1, set_induction),
    "weakContinuity": ("relation", 3, weak_continuity),
}


def read_axiom(obj, depth, theory, used):
    if type(obj) is str:
        name = obj
        if name not in AXIOMS:
            raise Reject(f"unknown axiom {name!r}")
        formula = AXIOMS[name]
    else:
        name, args = _tag(obj)
        if name not in SCHEMAS:
            raise Reject(f"unknown axiom {name!r}")
        field, slots, build = SCHEMAS[name]
        formula = build(read_formula(_fields(args, field)[0], depth, slots))
    if theory == "none":
        raise Reject("set axiom in pure logic")
    if name == "weakContinuity" and theory != "izf+brouwer":
        raise Reject("weak continuity requires izf+brouwer")
    used.add(name)
    return formula


# ------------------------------------------------------------------------------------------------
# Proofs
# ------------------------------------------------------------------------------------------------

def conclusion(proof, depth, hyps, theory, used):
    """The formula proved at `depth` free variables. The last hypothesis has index zero."""
    op, args = _tag(proof)

    def sub(d, extra=(), fresh=0):
        return conclusion(d, depth + fresh, hyps + extra, theory, used)

    def expect(d, kind):
        f = sub(d)
        if f[0] != kind:
            raise Reject(f"{op}: expected {kind}, found {f[0]}")
        return f[1:]

    def formula(f, slots=0):
        return read_formula(f, depth, slots)

    def variable(i):
        if _idx(i) >= depth:
            raise Reject(f"unbound variable {i}")
        return depth - 1 - i

    def same(p, q):
        if p != q:
            raise Reject(f"{op}: formulas differ")

    if op == "hyp":
        i, = _fields(args, "index")
        if _idx(i) >= len(hyps):
            raise Reject("unbound hypothesis")
        return hyps[-1 - i]
    if op == "ax":
        return read_axiom(_fields(args, "a")[0], depth, theory, used)
    if op == "absurd":
        goal, d = _fields(args, "goal", "d")
        goal = formula(goal)
        expect(d, "bot")
        return goal
    if op == "impI":
        p, body = _fields(args, "premise", "body")
        p = formula(p)
        return imp(p, sub(body, (p,)))
    if op == "impE":
        f, x = _fields(args, "f", "x")
        p, q = expect(f, "imp")
        same(sub(x), p)
        return q
    if op == "andI":
        left, right = _fields(args, "l", "r")
        return conj(sub(left), sub(right))
    if op in ("andL", "andR"):
        return expect(_fields(args, "d")[0], "conj")[op == "andR"]
    if op == "orL":
        q, d = _fields(args, "right", "d")
        q = formula(q)
        return disj(sub(d), q)
    if op == "orR":
        p, d = _fields(args, "left", "d")
        p = formula(p)
        return disj(p, sub(d))
    if op == "orE":
        d, left, right = _fields(args, "d", "l", "r")
        p, q = expect(d, "disj")
        goal = sub(left, (p,))
        same(sub(right, (q,)), goal)
        return goal
    # Under a new binder the fresh variable has level `depth`.
    if op == "allI":
        return "all", bind(sub(_fields(args, "body")[0], fresh=1), depth)
    if op == "allE":
        i, d = _fields(args, "i", "d")
        x = variable(i)
        return fill(expect(d, "all")[0], x)
    if op == "exI":
        body, witness, d = _fields(args, "body", "witness", "d")
        body, x = formula(body, 1), variable(witness)
        same(sub(d), fill(body, x))
        return "ex", body
    if op == "exE":
        goal, d, branch = _fields(args, "goal", "existence", "branch")
        goal = formula(goal)
        body, = expect(d, "ex")
        # goal was read without the witness, so equality keeps the witness local.
        same(sub(branch, (fill(body, depth),), 1), goal)
        return goal
    if op == "eqRefl":
        x = variable(_fields(args, "i")[0])
        return eq(x, x)
    if op == "eqSubst":
        body, e, d = _fields(args, "body", "e", "d")
        body = formula(body, 1)
        x, y = expect(e, "eq")
        same(sub(d), fill(body, x))
        return fill(body, y)
    if op == "fresh":
        goal, d = _fields(args, "goal", "d")
        goal = formula(goal)
        same(sub(d, fresh=1), goal)
        return goal
    raise Reject(f"unknown proof rule {op!r}")


def check(doc, theory="izf", expect=None):
    """Check a parsed document. `expect` is a closed formula. Returns the axioms used."""
    fmt, logic, tag, statement, proof = _fields(
        doc, "format", "logic", "theory", "statement", "proof")
    if fmt != FORMAT or logic != "intuitionistic":
        raise Reject("expected an intuitionistic certificate in format " + FORMAT)
    if tag != theory:
        raise Reject(f"certificate is for theory {tag!r}, expected {theory!r}")
    try:
        statement = read_formula(statement, 0)
        if expect is not None and statement != expect:
            raise Reject("certificate statement differs from expected statement")
        used = set()
        if conclusion(proof, 0, (), theory, used) != statement:
            raise Reject("proof conclusion differs from statement")
    except RecursionError:
        raise Reject("resource limit: too deeply nested") from None
    return sorted(used)


# ------------------------------------------------------------------------------------------------
# Source goals
# ------------------------------------------------------------------------------------------------

def translate(doc):
    """Translate a goal of the source language, rejecting everything outside it."""
    fmt, params, body = _fields(doc, "format", "params", "body")
    if fmt != SOURCE_FORMAT or type(params) is not list:
        raise Reject("expected a source goal in format " + SOURCE_FORMAT)

    def one_of(obj, *names):
        """A constructor without arguments, or a tagged one among `names`."""
        if type(obj) is str:
            return obj, None
        tag, args = _tag(obj)
        if tag not in names:
            raise Reject(f"unsupported source feature {tag!r}")
        return tag, args

    def kind(i, known):
        if _idx(i) >= len(known):
            raise Reject(f"unknown parameter {i}")
        return known[i]

    def read_type(obj, known):
        tag, args = one_of(obj, "param")
        if args is None:
            if tag not in ("empty", "unit"):
                raise Reject(f"unsupported source type {tag!r}")
            return tag
        i, = _fields(args, "i")
        if kind(i, known) != "set":
            raise Reject(f"parameter {i} is a predicate, expected a set")
        return i

    kinds = []
    for p in params:
        tag, args = one_of(p, "pred")
        if args is None and tag != "set":
            raise Reject(f"unsupported source parameter {tag!r}")
        kinds.append("set" if args is None else ("pred", read_type(_fields(args, "A")[0], kinds)))

    def statement(empty, unit, values):
        def carrier(ty):
            return {"empty": empty, "unit": unit}[ty] if type(ty) is str else values[ty]

        def element(obj, scope):
            """The type and the value of a term. scope lists the innermost element last."""
            tag, args = one_of(obj, "var")
            if args is None:
                if tag != "star":
                    raise Reject(f"unsupported source term {tag!r}")
                return "unit", empty
            i, = _fields(args, "i")
            if _idx(i) >= len(scope):
                raise Reject(f"unknown element {i}")
            return scope[-1 - i]

        def go(obj, scope):
            tag, args = one_of(obj, "eq", "holds", "imp", "conj", "disj", "all", "ex")
            if args is None:
                if tag != "bot":
                    raise Reject(f"unsupported source statement {tag!r}")
                return BOT
            if tag == "eq":
                a, b = (element(t, scope) for t in _fields(args, "a", "b"))
                if a[0] != b[0]:
                    raise Reject("equality between different types")
                return eq(a[1], b[1])
            if tag == "holds":
                i, a = _fields(args, "i", "a")
                wanted, (ty, x) = kind(i, kinds), element(a, scope)
                if wanted != ("pred", ty):
                    raise Reject("predicate applied to an element of another type")
                return mem(x, values[i])
            if tag in ("imp", "conj", "disj"):
                p, q = _fields(args, "p", "q")
                return tag, go(p, scope), go(q, scope)
            ty, p = _fields(args, "A", "body")
            ty = read_type(ty, kinds)
            restricted = every_in if tag == "all" else some_in
            return restricted(carrier(ty), lambda x: go(p, scope + ((ty, x),)))

        return go(body, ())

    def over_params(empty, unit, values=()):
        if len(values) == len(kinds):
            return statement(empty, unit, values)
        return every(lambda x: over_params(empty, unit, values + (x,)))

    try:
        return every(lambda e: imp(is_empty(e), every(lambda u: imp(is_unit(u), over_params(e, u)))))
    except RecursionError:
        raise Reject("resource limit: too deeply nested") from None


def main():
    ap = argparse.ArgumentParser(description="Check a lean2zfc IZF certificate.")
    ap.add_argument("cert")
    ap.add_argument("--theory", choices=THEORIES, default="izf", help="permitted set axioms")
    ap.add_argument("--expect-statement", metavar="FILE",
                    help="JSON formula that the certificate must prove")
    ap.add_argument("--expect-source", metavar="FILE",
                    help="source goal whose translation the certificate must prove")
    args = ap.parse_args()

    def load(path):
        with open(path, encoding="utf-8") as fh:
            return fh.read()

    try:
        text = load(args.cert)
        stmt = None if args.expect_statement is None else load(args.expect_statement)
        source = None if args.expect_source is None else load(args.expect_source)
    except (OSError, UnicodeDecodeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    try:
        goals = []
        if stmt is not None:
            goals.append(read_formula(parse(stmt), 0))
        if source is not None:
            goals.append(translate(parse(source)))
        if len(goals) == 2 and goals[0] != goals[1]:
            raise Reject("expected statement is not the translation of the source goal")
        used = check(parse(text), args.theory, goals[0] if goals else None)
    except (Reject, RecursionError) as e:
        print(f"REJECTED: {e}")
        return 1
    print(f"ACCEPTED logic=intuitionistic theory={args.theory} axioms={','.join(used) or 'none'}")
    if not goals:
        print("note: no expected statement was given, so only the certificate's own claim was checked")
    return 0


if __name__ == "__main__":
    sys.exit(main())
