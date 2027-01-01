"""Translate PureZFC syntax and natural deduction sequents to Hilbert deductions."""

from functools import cache
from .proof import render, step as S, var

TRUE, FALSE = S("wtru"), S("wfal")


def cl(x): return S("cv", x)
def eq(x, y): return S("wceq", cl(x), cl(y))
def mem(x, y): return S("wcel", cl(x), cl(y))
def imp(p, q): return S("wi", p, q)
def both(p, q): return S("wa", p, q)
def iff(p, q): return S("wb", p, q)
def neg(p): return S("wn", p)
def all_(x, p): return S("wal", p, x)
def ex(x, p): return S("wex", p, x)
def free(level): return var(f"l2x{level}")


# Unlike proof steps, input formulas can arrive with no cached subtrees.
# Visit children before parents without using a Python call frame per edge.
_heights = {}
_formulas = {}


def height(f):
    """Quantifier height determines canonical bound-variable names."""
    todo = [f]
    while todo:
        node = todo[-1]
        if node not in _heights:
            if node.k in ("all", "imp") and node.a not in _heights:
                todo.append(node.a)
                continue
            if node.k == "imp" and node.b not in _heights:
                todo.append(node.b)
                continue
            if node.k == "all":
                _heights[node] = 1 + _heights[node.a]
            elif node.k == "imp":
                _heights[node] = max(_heights[node.a], _heights[node.b])
            else:
                _heights[node] = 0
        todo.pop()
    return _heights[f]


def formula(f, env):
    # Free variables have stable levels across lift/drop. Bound names
    # strictly decrease along a branch and can be reused by siblings.
    root = f, env[:f.bound]
    todo = [root]
    while todo:
        key = todo[-1]
        if key in _formulas:
            todo.pop()
            continue
        node, names = key
        if node.k == "all":
            x = var(f"l2b{height(node)}")
            child = node.a, ((x,) + names)[:node.a.bound]
            if child not in _formulas:
                todo.append(child)
                continue
            result = all_(x, _formulas[child])
        elif node.k == "imp":
            left = node.a, names[:node.a.bound]
            right = node.b, names[:node.b.bound]
            if left not in _formulas:
                todo.append(left)
                continue
            if right not in _formulas:
                todo.append(right)
                continue
            result = imp(_formulas[left], _formulas[right])
        elif node.k == "bot":
            result = FALSE
        else:
            result = (eq if node.k == "eq" else mem)(names[node.a], names[node.b])
        _formulas[key] = result
        todo.pop()
    return _formulas[root]


@cache
def congr(x, y, p, q):
    """Prove x = y -> (p <-> q) by structural congruence, including under binders."""
    h = eq(x, y)
    if p is q:
        return S("biidd", h, p)
    if p.label != q.label:
        raise ValueError("substitution changed formula shape")
    a, b = p.args
    c, d = q.args
    if p.label == "wi":
        return S("imbi12d", h, a, c, b, d, congr(x, y, a, c), congr(x, y, b, d))
    if p.label == "wal":
        if b is not d or b in (x, y):
            raise ValueError("variable capture in congruence")
        return S("albidv", h, a, c, b, congr(x, y, a, c))

    def arg(t, u):
        if t is u:
            return S("eqidd", h, t)
        if t is cl(x) and u is cl(y):
            return S("id", h)
        raise ValueError("invalid atomic substitution")

    rule = {"wceq": "eqeq12d", "wcel": "eleq12d"}[p.label]
    return S(rule, h, a, c, b, d, arg(a, c), arg(b, d))


@cache
def rename(p, x, y):
    if p is x:
        return y
    if not p.args:
        return p
    if p.label == "wal" and p.args[1] in (x, y):
        raise ValueError("capture in bound-variable change")
    return S(p.label, *(rename(t, x, y) for t in p.args))


def chain(p, q, r, pq, qr):
    return S("bitri", p, q, r, pq, qr)


def alpha(x, y, p, q):
    return S("cbvalv", p, q, x, y, congr(x, y, p, q))


@cache
def convert(src, dst):
    """Prove src <-> dst. Expand the native connectives and rename binders
    inside out. The destination uses only implication, falsity, all, =, e."""
    if src is dst:
        return S("biid", src)
    op = src.label
    if op == "wn":
        a, = src.args
        mid, lemma = imp(a, FALSE), S("dfnot", a)
    else:
        a, b = src.args
        if op == "wi":
            c, d = dst.args
            return S("imbi12i", a, c, b, d, convert(a, c), convert(b, d))
        if op == "wal":
            c, d = dst.args
            inner = rename(c, d, b) if b is not d else c
            res = S("albii", a, inner, b, convert(a, inner))
            if b is d:
                return res
            return chain(src, all_(b, inner), dst, res, alpha(b, d, inner, c))
        if op == "wa":
            mid, lemma = neg(imp(a, neg(b))), S("df-an", a, b)
        elif op == "wo":
            mid, lemma = imp(neg(a), b), S("df-or", a, b)
        elif op == "wb":
            mid, lemma = both(imp(a, b), imp(b, a)), S("dfbi2", a, b)
        elif op == "wex":
            mid, lemma = neg(all_(b, neg(a))), S("df-ex", a, b)
        else:
            raise ValueError(f"unmatched atom: {render(src)} vs {render(dst)[:120]}")
    return chain(src, mid, dst, lemma, convert(mid, dst))


def context(hyps):
    result = TRUE
    for p in hyps:
        result = both(result, p)
    return result


@cache
def project(ctx, target):
    """Prove ctx -> target for a subcontext or one of its assumptions."""
    if ctx is target:
        return S("id", ctx)
    if target is TRUE:
        return S("trud", ctx)
    if target.label == "wa":
        a, b = target.args
        return S("jca", ctx, a, b, project(ctx, a), project(ctx, b))
    a, b = ctx.args
    if b is target:
        return S("simpr", a, b)
    return S("syl", ctx, a, target, S("simpl", a, b), project(a, target))


def translate(doc, library):
    """Maintain a proof of (context -> conclusion) for every step."""
    from .axioms import axiom
    done = []
    for st in doc["steps"]:
        seq, r = st["seq"], st["rule"]
        env = tuple(free(i) for i in reversed(range(seq["depth"])))
        ctx = context(formula(f, env) for f in seq["hyps"])
        goal = formula(seq["concl"], env)
        op = r["op"]

        def use(idx, new=ctx):
            old, p, proof = done[idx]
            if new is old:
                return proof
            return S("syl", new, old, p, project(new, old), proof)

        if op == "hyp":
            proof = project(ctx, goal)
        elif op in ("weaken", "liftDepth", "dropDepth"):
            proof = use(r["p"])
        elif op == "mp":
            proof = S("mpd", ctx, done[r["q"]][1], goal, use(r["q"]), use(r["p"]))
        elif op == "impIntro":
            p, q = goal.args
            proof = S("ex", ctx, p, q, use(r["p"], both(ctx, p)))
        elif op == "exFalso":
            proof = S("syl", ctx, FALSE, goal, use(r["p"]), S("falim", goal))
        elif op == "dne":
            nn = neg(neg(goal))
            old = done[r["p"]][1]
            proof = S("notnotrd", ctx, goal,
                      S("sylibr", ctx, old, nn, use(r["p"]), convert(nn, old)))
        elif op == "allIntro":
            body, y = goal.args
            p, x = done[r["p"]][1], free(len(env))
            gen = S("alrimiv", ctx, p, x, use(r["p"]))
            proof = S("sylib", ctx, all_(x, p), goal, gen, alpha(x, y, p, body))
        elif op == "allElim":
            prev = done[r["p"]][1]
            p, x = prev.args
            y = env[r["v"]]
            spec = S("spvv", p, goal, x, y, congr(x, y, p, goal))
            proof = S("syl", ctx, prev, goal, use(r["p"]), spec)
        else:
            if op == "eqRefl":
                direct = S("equid", goal.args[0].args[0])
            elif op == "eqSubst":
                h, pq = goal.args
                p, q = pq.args
                direct = S("biimpd", h, p, q, congr(env[r["i"]], env[r["j"]], p, q))
            elif op == "axiom":
                direct = axiom(r["axiom"], env, goal, library)
            else:
                raise ValueError(f"unknown rule {op}")
            proof = S("a1i", goal, ctx, direct)
        done.append((ctx, goal, proof))
    stmt = formula(doc["statement"], ())
    return stmt, S("ax-mp", TRUE, stmt, S("tru"), done[-1][2])
