#!/usr/bin/env python3
"""Standalone validator for PureZFC and propositional natural deduction certificates.

Implements docs/CERTIFICATE_SCHEMA.md. It shares no code with the Lean checker, uses only the
Python standard library, and writes the ZF axioms down independently (with named binders).

    zfc_check.py CERT.json [--logic LOGIC] [--theory none|zf|zfc] [--expect-statement STMT.json]

Exit status: 0 accepted, 1 rejected, 2 usage or I/O error.

What acceptance means: the certificate is a derivation of ITS OWN `statement` field under the
policy. Whoever relies on it must compare that statement with the one they care about; use
`--expect-statement` for that (docs/SPECIFICATION.md, section 3.3).
"""

import argparse
import json
import sys

FORMAT = "lean2zfc.pzfc.v0"
DAG_FORMAT = "lean2zfc.pzfc.dag.v1"


class Reject(Exception):
    """The certificate is not acceptable."""


# ------------------------------------------------------------------------------------------------
# Formulas: hash-consed, so equality is identity. `bound` = 1 + largest free index (0 if closed).
# ------------------------------------------------------------------------------------------------

class F:
    __slots__ = ("k", "a", "b", "bound", "size")


_table = {}


def _mk(k, a, b):
    key = (k, a, b)
    f = _table.get(key)
    if f is None:
        f = F()
        f.k, f.a, f.b = k, a, b
        if k == "mem" or k == "eq":
            f.bound, f.size = max(a, b) + 1, 1
        elif k == "bot":
            f.bound, f.size = 0, 1
        elif k == "imp":
            f.bound, f.size = max(a.bound, b.bound), a.size + b.size + 1
        else:
            f.bound, f.size = max(a.bound - 1, 0), a.size + 1
        _table[key] = f
    return f


def mem(i, j): return _mk("mem", i, j)
def eq(i, j): return _mk("eq", i, j)
BOT = _mk("bot", None, None)
def imp(a, b): return _mk("imp", a, b)
def all_(a): return _mk("all", a, None)
def neg(a): return imp(a, BOT)
def conj(a, b): return neg(imp(a, neg(b)))
def disj(a, b): return imp(neg(a), b)
def iff(a, b): return conj(imp(a, b), imp(b, a))
def ex(a): return neg(all_(neg(a)))


_shift_memo = {}


def shift(f, c, n):
    """Add n to every free index >= c."""
    if f.bound <= c or n == 0:
        return f
    key = (f, c, n)
    r = _shift_memo.get(key)
    if r is None:
        if f.k == "imp":
            r = imp(shift(f.a, c, n), shift(f.b, c, n))
        elif f.k == "all":
            r = all_(shift(f.a, c + 1, n))
        else:
            r = _mk(f.k, f.a + n if f.a >= c else f.a, f.b + n if f.b >= c else f.b)
        _shift_memo[key] = r
    return r


def up(f):
    return shift(f, 0, 1)


def rename(f, table, k=0):
    """Apply the finite map `table` (a function on indices) to the free indices, under k binders."""
    if f.bound <= k:
        return f
    if f.k == "imp":
        return imp(rename(f.a, table, k), rename(f.b, table, k))
    if f.k == "all":
        return all_(rename(f.a, table, k + 1))
    g = lambda i: i if i < k else table(i - k) + k
    return _mk(f.k, g(f.a), g(f.b))


def inst(f, v):
    """f with bound index 0 replaced by the free variable v, other free indices lowered by one."""
    return rename(f, lambda i: v if i == 0 else i - 1)


def free_in(k, f):
    if f.bound <= k:
        return False
    if f.k == "imp":
        return free_in(k, f.a) or free_in(k, f.b)
    if f.k == "all":
        return free_in(k + 1, f.a)
    return f.a == k or f.b == k


# ------------------------------------------------------------------------------------------------
# Axioms, written with named variables. `A(lambda x: ...)` is "for all x", `E` is "exists".
# A term under construction is a function from the binder depth to a formula; variables are levels.
# ------------------------------------------------------------------------------------------------

def _named():
    IN = lambda x, y: lambda d: mem(d - 1 - x, d - 1 - y)
    EQ = lambda x, y: lambda d: eq(d - 1 - x, d - 1 - y)
    NOT = lambda p: lambda d: neg(p(d))
    AND = lambda p, q: lambda d: conj(p(d), q(d))
    OR = lambda p, q: lambda d: disj(p(d), q(d))
    IMP = lambda p, q: lambda d: imp(p(d), q(d))
    IFF = lambda p, q: lambda d: iff(p(d), q(d))
    A = lambda body: lambda d: all_(body(d)(d + 1))
    E = lambda body: lambda d: ex(body(d)(d + 1))
    # "there is exactly one z with p(z)": some z has p, and every z' with p equals it
    E1 = lambda p: E(lambda z: AND(p(z), A(lambda w: IMP(p(w), EQ(w, z)))))

    ax = {
        # sets with the same elements are equal
        "ext": A(lambda x: A(lambda y: IMP(A(lambda z: IFF(IN(z, x), IN(z, y))), EQ(x, y)))),
        # there is a set without elements
        "emptySet": E(lambda x: A(lambda z: NOT(IN(z, x)))),
        # {a, b} exists
        "pairing": A(lambda a: A(lambda b: E(lambda p: A(lambda z:
            IFF(IN(z, p), OR(EQ(z, a), EQ(z, b))))))),
        # the union of a family exists
        "union": A(lambda F_: E(lambda U: A(lambda z:
            IFF(IN(z, U), E(lambda y: AND(IN(y, F_), IN(z, y))))))),
        # the set of all subsets exists
        "powerset": A(lambda x: E(lambda P: A(lambda z:
            IFF(IN(z, P), A(lambda w: IMP(IN(w, z), IN(w, x))))))),
        # a set containing the empty set and closed under x |-> x u {x}
        "infinity": E(lambda w: AND(
            E(lambda e: AND(IN(e, w), A(lambda z: NOT(IN(z, e))))),
            A(lambda x: IMP(IN(x, w), E(lambda s: AND(IN(s, w), A(lambda z:
                IFF(IN(z, s), OR(IN(z, x), EQ(z, x)))))))))),
        # every non-empty set has an element disjoint from it
        "regularity": A(lambda x: IMP(E(lambda y: IN(y, x)),
            E(lambda y: AND(IN(y, x), A(lambda z: IMP(IN(z, y), NOT(IN(z, x)))))))),
        # a family of pairwise disjoint non-empty sets has a transversal
        "choice": A(lambda F_: IMP(
            AND(A(lambda x: IMP(IN(x, F_), E(lambda z: IN(z, x)))),
                A(lambda x: A(lambda y: IMP(IN(x, F_), IMP(IN(y, F_), IMP(NOT(EQ(x, y)),
                    NOT(E(lambda z: AND(IN(z, x), IN(z, y)))))))))),
            E(lambda C: A(lambda x: IMP(IN(x, F_), E1(lambda z: AND(IN(z, x), IN(z, C)))))))),
    }
    return {name: f(0) for name, f in ax.items()}


AXIOMS = _named()


def separation(phi):
    # for all A exists B for all z: z in B <-> (z in A and phi);  phi sees z=0, B=1, A=2
    return all_(ex(all_(iff(mem(0, 1), conj(mem(0, 2), phi)))))


def replacement(psi):
    # psi sees x=0, y=1, A=2, B=3, parameters from 4 on.
    # Hypothesis: for all x in A there is exactly one y with psi. Context there: y=0, x=1, A=2.
    hyp = rename(psi, lambda i: {0: 1, 1: 0, 2: 2}.get(i, i - 1))
    unique = ex(conj(hyp, all_(imp(shift(hyp, 1, 1), eq(0, 1)))))
    # Conclusion: exists B for all y: y in B <-> exists x in A with psi. Context: x=0, y=1, B=2, A=3.
    con = rename(psi, lambda i: {2: 3, 3: 2}.get(i, i))
    return all_(imp(all_(imp(mem(0, 1), unique)),
                    ex(all_(iff(mem(0, 1), ex(conj(mem(0, 3), con)))))))


# ------------------------------------------------------------------------------------------------
# Strict parsing. Formula objects are interned while the JSON is being read.
# ------------------------------------------------------------------------------------------------

def _idx(x, what="index"):
    if type(x) is not int or x < 0:
        raise Reject(f"malformed {what}: {x!r}")
    return x


def _fm(x):
    if type(x) is not F:
        raise Reject("malformed formula")
    return x


def _fields(d, *names):
    if type(d) is not dict or len(d) != len(names) or any(n not in d for n in names):
        raise Reject(f"expected exactly the fields {list(names)}")
    return [d[n] for n in names]


def _object(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise Reject("duplicate key in JSON object")
    if "k" not in d:
        return d
    k = d["k"]
    if k == "mem" or k == "eq":
        _, i, j = _fields(d, "k", "i", "j")
        return _mk(k, _idx(i), _idx(j))
    if k == "bot":
        _fields(d, "k")
        return BOT
    if k == "imp":
        _, l, r = _fields(d, "k", "l", "r")
        return imp(_fm(l), _fm(r))
    if k == "all":
        _, body = _fields(d, "k", "body")
        return all_(_fm(body))
    raise Reject(f"unknown formula kind {k!r}")


def _expand_dag(doc):
    """Resolve backwards references without expanding shared trees into copies."""
    _, policy, statement, nodes, steps = _fields(doc, "format", "policy", "statement", "nodes", "steps")
    if type(nodes) is not list or type(steps) is not list:
        raise Reject("expected node and step arrays")
    pool = []

    def node(i):
        if _idx(i, "formula reference") >= len(pool):
            raise Reject("unknown or forward formula reference")
        return pool[i]

    def ref(i):
        return node(i)[0]

    for row in nodes:
        if type(row) is not list or not row:
            raise Reject("malformed formula table entry")
        op, *args = row
        height = 1
        if op == "bot" and not args:
            f = BOT
        elif op in ("eq", "mem") and len(args) == 2:
            f = _mk(op, _idx(args[0]), _idx(args[1]))
        elif op == "all" and len(args) == 1:
            child, h = node(args[0])
            f, height = all_(child), h + 1
        elif op == "imp" and len(args) == 2:
            left, h = node(args[0])
            right, k = node(args[1])
            f, height = imp(left, right), max(h, k) + 1
        else:
            raise Reject("unknown formula table constructor or wrong arity")
        if f.size > 4194304 or height > 512:
            raise Reject("excessive formula expansion")
        pool.append((f, height))

    for step in steps:
        rule, seq = _fields(step, "rule", "seq")
        _, hyps, conclusion = _fields(seq, "depth", "hyps", "concl")
        if type(hyps) is not list or type(rule) is not dict:
            raise Reject("invalid shared step")
        seq["hyps"] = [ref(h) for h in hyps]
        seq["concl"] = ref(conclusion)
        owner = rule.get("axiom", rule)
        if type(owner) is not dict:
            raise Reject("invalid axiom")
        for field in ("phi", "psi"):
            if field in owner:
                owner[field] = ref(owner[field])
    return dict(format=FORMAT, policy=policy, statement=ref(statement), steps=steps)


def _decimal(token):
    """Match Lean's JsonNumber scale exactly, without rounding through float."""
    mantissa, _, exponent = token.lower().partition("e")
    shift = int(exponent or "0")
    places = len(mantissa.partition(".")[2])
    if shift < places or shift > 100_000:
        raise Reject("expected an integer index")
    return int(mantissa.replace(".", "")) * 10 ** (shift - places)


def parse(text):
    try:
        doc = json.loads(text, object_pairs_hook=_object, parse_float=_decimal)
        if type(doc) is dict and doc.get("format") == DAG_FORMAT:
            return _expand_dag(doc)
        return doc
    except (ValueError, RecursionError) as e:
        raise Reject(f"cannot parse JSON: {e}") from None


# ------------------------------------------------------------------------------------------------
# Checking
# ------------------------------------------------------------------------------------------------

def _axiom(ax, depth, policy):
    if type(ax) is not dict or "name" not in ax:
        raise Reject("malformed axiom")
    name = ax["name"]
    if type(name) is not str:
        raise Reject("expected a string axiom name")
    if name == "separation":
        _, phi = _fields(ax, "name", "phi")
        if _fm(phi).bound > depth + 3 or free_in(1, phi):
            raise Reject("separation side condition violated")
        return separation(phi)
    if name == "replacement":
        _, psi = _fields(ax, "name", "psi")
        if _fm(psi).bound > depth + 4 or free_in(3, psi):
            raise Reject("replacement side condition violated")
        return replacement(psi)
    _fields(ax, "name")
    if name not in AXIOMS:
        raise Reject(f"unknown axiom {name!r}")
    if name == "choice" and policy != "zfc":
        raise Reject("Axiom of Choice used under policy zfOnly")
    return AXIOMS[name]


def _step(k, step, done, policy):
    rule, seq = _fields(step, "rule", "seq")
    d, hyps, concl = _fields(seq, "depth", "hyps", "concl")
    _idx(d, "depth")
    if type(hyps) is not list:
        raise Reject("malformed hypothesis list")
    hyps = tuple(_fm(h) for h in hyps)
    _fm(concl)
    if concl.bound > d or any(h.bound > d for h in hyps):
        raise Reject("sequent mentions a variable outside its depth")
    if type(rule) is not dict or "op" not in rule:
        raise Reject("malformed rule")
    op = rule["op"]

    def prem(p):
        if _idx(p, "premise") >= k:
            raise Reject(f"premise {p} is not an earlier step")
        return done[p]

    def need(b, why=None):
        if not b:
            raise Reject(why or f"rule {op} does not apply")

    if op == "hyp":
        _fields(rule, "op")
        need(hyps == (concl,))
    elif op == "weaken":
        pd, ph, pc = prem(_fields(rule, "op", "p")[1])
        need(pd == d and pc is concl and set(ph) <= set(hyps))
    elif op == "mp":
        _, p, q = _fields(rule, "op", "p", "q")
        (pd, ph, pc), (qd, qh, qc) = prem(p), prem(q)
        need(pd == qd == d and set(ph) <= set(hyps) and set(qh) <= set(hyps) and pc is imp(qc, concl))
    elif op == "impIntro":
        _, p, phi = _fields(rule, "op", "p", "phi")
        pd, ph, pc = prem(p)
        need(pd == d and hyps == tuple(h for h in ph if h is not _fm(phi)) and concl is imp(_fm(phi), pc))
    elif op == "exFalso":
        need(prem(_fields(rule, "op", "p")[1]) == (d, hyps, BOT))
    elif op == "dne":
        need(prem(_fields(rule, "op", "p")[1]) == (d, hyps, neg(neg(concl))))
    elif op == "allIntro":
        pd, ph, pc = prem(_fields(rule, "op", "p")[1])
        need(concl.k == "all" and pd == d + 1 and pc is concl.a)
        need(ph == tuple(up(h) for h in hyps), "generalized variable occurs in a hypothesis")
    elif op == "allElim":
        _, p, v = _fields(rule, "op", "p", "v")
        pd, ph, pc = prem(p)
        need(pd == d and ph == hyps and _idx(v) < d and pc.k == "all" and concl is inst(pc.a, v))
    elif op == "eqRefl":
        _fields(rule, "op")
        need(not hyps and concl.k == "eq" and concl.a == concl.b)
    elif op == "eqSubst":
        _, phi, i, j = _fields(rule, "op", "phi", "i", "j")
        need(not hyps and _idx(i) < d and _idx(j) < d and _fm(phi).bound <= d + 1
             and concl is imp(eq(i, j), imp(inst(phi, i), inst(phi, j))))
    elif op == "liftDepth":
        pd, ph, pc = prem(_fields(rule, "op", "p")[1])
        need(pd + 1 == d and hyps == tuple(up(h) for h in ph) and concl is up(pc))
    elif op == "dropDepth":
        pd, ph, pc = prem(_fields(rule, "op", "p")[1])
        need(pd == d + 1 and ph == tuple(up(h) for h in hyps) and pc is up(concl))
    elif op == "axiom":
        need(not hyps)
        need(concl is _axiom(_fields(rule, "op", "axiom")[1], d, policy))
    else:
        raise Reject(f"unknown rule {op!r}")
    return d, hyps, concl


# Natural deduction has its own grammar. Never feed these propositions to the
# classical encodings of conjunction and disjunction used by PureZFC.
ND_FORMAT = "lean2zfc.nd.v1"
GG_FORMAT = "lean2zfc.nd.gg.v1"
LOGICS = ("minimal", "intuitionistic", "classical")


def _tag(obj):
    if type(obj) is not dict or len(obj) != 1:
        raise Reject("expected a single tagged constructor")
    return next(iter(obj.items()))


def _unpack_prop(obj):
    if obj in ("top", "bot"):
        return obj
    tag, body = _tag(obj)
    if tag == "atom":
        return tag, _idx(_fields(body, "i")[0])
    if tag in ("imp", "conj", "disj"):
        p, q = _fields(body, "p", "q")
        return tag, p, q
    raise Reject("expected a propositional formula")


def _walk_prop(root, unpack, visit):
    """Rebuild a formula bottom up. Translation can triple the input depth."""
    todo, values = [(None, root)], []
    while todo:
        tag, obj = todo.pop()
        if tag is not None:
            right, left = values.pop(), values.pop()
            values.append(visit((tag, left, right)))
            continue
        node = unpack(obj)
        if isinstance(node, tuple) and len(node) == 3:
            tag, left, right = node
            todo.extend(((tag, None), (None, right), (None, left)))
        else:
            values.append(visit(node))
    return values.pop()


def _prop(obj):
    return _walk_prop(obj, _unpack_prop, lambda p: p)


def negative(p):
    """Gentzen translation on the independently parsed formula tree."""
    def negation(q):
        return "imp", q, "bot"

    def translate(node):
        if node[0] == "atom":
            return negation(negation(node))
        if node[0] == "disj":
            return negation(("conj", negation(node[1]), negation(node[2])))
        return node

    return _walk_prop(p, lambda node: node, translate)


def _same_prop(p, q):
    """Nested tuple comparison also consumes the interpreter's call stack."""
    todo = [(p, q)]
    while todo:
        a, b = todo.pop()
        if a is b:
            continue
        if isinstance(a, tuple) and len(a) == 3:
            if not isinstance(b, tuple) or a[0] != b[0]:
                return False
            todo.extend(((a[1], b[1]), (a[2], b[2])))
        elif a != b:
            return False
    return True


def _natural_deduction(doc, logic, expect):
    _, declared, theory, statement, proof = _fields(
        doc, "format", "logic", "theory", "statement", "proof")
    if declared not in LOGICS or theory != "none":
        raise Reject("invalid logic or set axioms in natural deduction")
    goal = _prop(statement)
    if expect is not None and not _same_prop(_prop(expect), goal):
        raise Reject("certificate proves a different statement than expected")
    steps = 0
    used = 0

    def infer(d, ctx):
        nonlocal steps, used
        steps += 1
        if d == "truth":
            return "top"
        tag, body = _tag(d)
        if tag == "hyp":
            i = _idx(_fields(body, "i")[0])
            if i >= len(ctx):
                raise Reject("unbound hypothesis")
            return ctx[i]
        if tag == "intro":
            p, a = _fields(body, "p", "d")
            p = _prop(p)
            return "imp", p, infer(a, (p,) + ctx)
        if tag == "mp":
            f, x = _fields(body, "f", "x")
            fn = infer(f, ctx)
            if fn[0] != "imp" or not _same_prop(fn[1], infer(x, ctx)):
                raise Reject("implication premise mismatch")
            return fn[2]
        if tag == "pair":
            a, b = _fields(body, "a", "b")
            return "conj", infer(a, ctx), infer(b, ctx)
        if tag in ("left", "right"):
            pair = infer(_fields(body, "d")[0], ctx)
            if pair[0] != "conj":
                raise Reject("expected conjunction")
            return pair[1 if tag == "left" else 2]
        if tag == "inl":
            q, a = _fields(body, "q", "d")
            return "disj", infer(a, ctx), _prop(q)
        if tag == "inr":
            p, a = _fields(body, "p", "d")
            return "disj", _prop(p), infer(a, ctx)
        if tag == "cases":
            x, l, r = _fields(body, "d", "l", "r")
            disj, left, right = (infer(a, ctx) for a in (x, l, r))
            if (disj[0] != "disj" or left[0] != "imp" or not _same_prop(left[1], disj[1])
                    or not _same_prop(right, ("imp", disj[2], left[2]))):
                raise Reject("case branches mismatch")
            return left[2]
        if tag == "explosion":
            p, a = _fields(body, "p", "d")
            if infer(a, ctx) != "bot":
                raise Reject("expected falsity")
            used = max(used, 1)
            return _prop(p)
        if tag == "em":
            p = _prop(_fields(body, "p")[0])
            used = 2
            return "disj", p, ("imp", p, "bot")
        raise Reject("unknown natural deduction rule")

    try:
        if not _same_prop(infer(proof, ()), goal):
            raise Reject("proof does not derive the statement")
    except RecursionError:
        raise Reject("proof nested too deeply") from None
    if used > LOGICS.index(declared) or (logic is not None and used > LOGICS.index(logic)):
        raise Reject(f"proof uses {LOGICS[used]} rules beyond the allowed logic")
    return {"logic": declared, "theory": theory, "rules_used": LOGICS[used], "steps": steps}


def check(doc, policy=None, expect=None, *, logic=None, theory=None, source=None):
    """Raise Reject unless `doc` is an acceptable certificate. Returns statistics.

    `logic` and `theory` bound the permitted rules. The legacy `policy` overrides the
    PureZFC policy field. `expect` pins the statement.
    """
    if logic is not None and logic not in LOGICS:
        raise Reject("unknown logic")
    if theory not in (None, "none", "zf", "zfc") or policy not in (None, "zfOnly", "zfc"):
        raise Reject("unknown theory or policy")
    if policy is not None and theory is not None:
        raise Reject("specify either theory or policy")
    if type(doc) is dict and doc.get("format") == GG_FORMAT:
        _, declared, _, original, goal, _ = _fields(
            doc, "format", "logic", "theory", "source", "statement", "proof")
        if declared != "minimal":
            raise Reject("negative translation requires a minimal proof")
        if source is not None and not _same_prop(_prop(source), _prop(original)):
            raise Reject("wrong original statement")
        if not _same_prop(negative(_prop(original)), _prop(goal)):
            raise Reject("incorrect negative translation")
        target = dict(doc, format=ND_FORMAT)
        del target["source"]
        stats = check(target, policy, expect, logic=logic, theory=theory)
        return dict(stats, translation="goedel-gentzen")
    if source is not None:
        raise Reject("expected a negative translation certificate")
    if type(doc) is dict and doc.get("format") == ND_FORMAT:
        if policy is not None or theory not in (None, "none"):
            raise Reject("natural deduction has no set axioms")
        return _natural_deduction(doc, logic, expect)
    if logic not in (None, "classical") or theory == "none":
        raise Reject("PureZFC requires classical logic with set axioms")
    fmt, own_policy, statement, steps = _fields(doc, "format", "policy", "statement", "steps")
    if fmt != FORMAT:
        raise Reject(f"unknown format {fmt!r}")
    if own_policy not in ("zfOnly", "zfc"):
        raise Reject(f"unknown policy {own_policy!r}")
    # An explicit theory can restrict a certificate, never upgrade its declaration.
    policy = "zfOnly" if theory == "zf" else (policy or own_policy)
    if _fm(statement).bound != 0:
        raise Reject("statement is not closed")
    if expect is not None and statement is not expect:
        raise Reject("certificate proves a different statement than expected")
    if type(steps) is not list or not steps:
        raise Reject("certificate has no steps")
    done, size = [], 0
    for k, step in enumerate(steps):
        try:
            seq = _step(k, step, done, policy)
        except Reject as e:
            raise Reject(f"step {k}: {e}") from None
        done.append(seq)
        size += seq[2].size + sum(h.size for h in seq[1])
    if done[-1] != (0, (), statement):
        raise Reject("last step is not the closed statement without hypotheses")
    return {"policy": policy, "logic": "classical", "theory": "zf" if policy == "zfOnly" else "zfc",
            "choice_used": any(s["rule"]["op"] == "axiom" and s["rule"]["axiom"]["name"] == "choice"
                               for s in steps), "steps": len(steps), "formula_nodes": size,
            "statement_nodes": statement.size}


def main():
    # Older CPython JSON decoders count nested objects against the Python
    # recursion limit. A translated disjunction can add six JSON objects.
    # Keep this fixed allowance local to the standalone command.
    if sys.version_info < (3, 12) and sys.getrecursionlimit() < 4096:
        sys.setrecursionlimit(4096)
    ap = argparse.ArgumentParser(description="Check a lean2zfc certificate.")
    ap.add_argument("cert")
    ap.add_argument("--logic", choices=LOGICS, help="upper bound on logical rules")
    ap.add_argument("--theory", choices=("none", "zf", "zfc"), help="select set axioms")
    ap.add_argument("--policy", choices=["zfOnly", "zfc"],
                    help="check under this policy instead of the one named in the certificate")
    ap.add_argument("--expect-statement", metavar="FILE",
                    help="JSON formula that the certificate must prove")
    ap.add_argument("--expect-source", metavar="FILE", help="original formula before negative translation")
    args = ap.parse_args()
    try:
        with open(args.cert, encoding="utf-8") as fh:
            text = fh.read()
        source_text = None
        if args.expect_source is not None:
            with open(args.expect_source, encoding="utf-8") as fh:
                source_text = fh.read()
        expect_text = None
        if args.expect_statement is not None:
            with open(args.expect_statement, encoding="utf-8") as fh:
                expect_text = fh.read()
    except (OSError, UnicodeDecodeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    try:
        expect = parse(expect_text) if expect_text is not None else None
        if expect_text is not None and expect is None:
            raise Reject("expected a formula")
        source = parse(source_text) if source_text is not None else None
        if source_text is not None and source is None:
            raise Reject("expected a source formula")
        stats = check(parse(text), args.policy, expect, logic=args.logic, theory=args.theory, source=source)
    except Reject as e:
        print(f"REJECTED: {e}")
        return 1
    print("ACCEPTED " + " ".join(f"{k}={v}" for k, v in stats.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
