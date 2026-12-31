"""ZF schemas and the proofs bridging the two presentations of the axioms."""

from .proof import step as S, var
from .logic import (all_, both, chain, cl, congr, convert, eq, ex, formula,
                    iff, imp, mem, neg, rename)

# Names distinct from both proof parameters and the canonical bound-variable pool.
X, Y, Z, W, V, U = (var("l2a" + c) for c in "xyzwvu")


def _generalize(xs, body, proof):
    for x in reversed(xs):
        proof = S("ax-gen", body, x, proof)
        body = all_(x, body)
    return body, proof


def axiom(ax, env, goal, library):
    src, proof = _native(ax, env, library)
    return S("mpbi", src, goal, proof, convert(src, goal))


def _native(ax, env, library):
    x, y, z, w = X, Y, Z, W
    name = ax["name"]
    if name == "ext":
        body = imp(all_(z, iff(mem(z, x), mem(z, y))), eq(x, y))
        return _generalize([x, y], body, S("ax-ext", x, y, z))
    if name == "emptySet":
        return ex(x, all_(y, neg(mem(y, x)))), S("ax-nul", x, y)
    if name == "regularity":
        body = imp(ex(y, mem(y, x)), ex(y, both(mem(y, x),
                   all_(z, imp(mem(z, y), neg(mem(z, x)))))))
        return _generalize([x], body, S("ax-reg", x, y, z))
    if name == "infinity":
        start = ex(y, both(mem(y, x), all_(z, neg(mem(z, y)))))
        succ = all_(w, iff(mem(w, z), S("wo", mem(w, y), eq(w, y))))
        step = all_(y, imp(mem(y, x), ex(z, both(mem(z, x), succ))))
        return ex(x, both(start, step)), S("ax-inf2", x, y, z, w)
    if name == "separation":
        # The witness y is excluded from p. The domain z may occur in p.
        p = formula(ax["phi"], (x, y, z) + env)
        body = ex(y, all_(x, iff(mem(x, y), both(mem(x, z), p))))
        return _generalize([z], body, S("axsepg" if library else "z-sep", p, x, y, z))
    if name == "replacement":
        p = formula(ax["psi"], (x, y, w, z) + env)
        # axrep5 requires only single-valuedness. Drop the existence
        # conjunct from the stronger certificate hypothesis under E. z.
        pz = rename(p, y, z)
        single = all_(y, imp(p, eq(y, z)))
        strong, weak = ex(z, both(pz, single)), ex(z, single)
        domain = mem(x, w)
        a, b = imp(domain, strong), imp(domain, weak)
        left, middle = all_(x, a), all_(x, b)
        right = ex(z, all_(y, iff(mem(y, z), ex(x, both(domain, p)))))
        drop = S("eximi", both(pz, single), single, z, S("simpr", pz, single))
        weaken = S("alimi", a, b, x, S("imim2i", strong, weak, domain, drop))
        rep = (S("axrep5", p, x, y, z, w, S("nfv", p, z)) if library else
               S("z-rep", p, x, y, z, w))
        return _generalize([w], imp(left, right), S("syl", left, middle, right, weaken, rep))
    if name == "pairing":
        pred = S("wo", eq(w, x), eq(w, y))
        body = all_(w, iff(mem(w, z), pred))
        proof = _pair(pred, body) if library else S("z-pair", x, y, z, w)
        return _generalize([x, y], ex(z, body), proof)
    if name in ("union", "powerset"):
        if name == "union":
            a, b = mem(z, w), mem(w, x)
            pred = ex(w, both(b, a))
            native = ex(w, both(a, b))
            equivalence = S("exbii", both(a, b), both(b, a), w, S("ancom", a, b))
            base = S("axun2", x, y, z, w)
            standalone = S("z-union", x, y, z, w)
        else:
            pred = all_(w, imp(mem(w, z), mem(w, x)))
            native = S("wss", cl(z), cl(x))
            equivalence = S("df-ss", w, cl(z), cl(x))
            base = S("axpow3", x, y, z)
            standalone = S("z-power", x, y, z, w)
        member = mem(z, y)
        body = ex(y, all_(z, iff(member, pred)))
        if not library:
            return _generalize([x], body, standalone)
        link = S("bibi12i", member, member, native, pred, S("biid", member), equivalence)
        a, b = iff(member, native), iff(member, pred)
        if name == "powerset":
            link = chain(iff(native, member), a, b, S("bicom", native, member), link)
            a = iff(native, member)
        left, right = all_(z, a), all_(z, b)
        rewrite = S("exbii", left, right, y, S("albii", a, b, z, link))
        return _generalize([x], body, S("mpbi", ex(y, left), body, base, rewrite))
    if name == "choice":
        return _choice(library)
    raise ValueError(f"unhandled axiom {name}")


def _pair(pred, body):
    """Use existence of {x,y}, then transfer its membership characterization to z."""
    a, b, c, d = map(cl, (X, Y, Z, W))
    pair = S("cpr", a, b)
    h = S("wceq", c, pair)
    exists = S("isseti", Z, pair, S("prex", a, b))
    elem = S("wcel", d, pair)
    step = S("bitrdi", h, mem(W, Z), elem, pred, S("eleq2", c, pair, d),
             S("elpr", d, a, b, S("vex", W)))
    gen = S("alrimiv", h, body.args[0], W, step)
    infer = S("eximi", h, body, Z, gen)
    return S("ax-mp", ex(Z, h), ex(Z, body), exists, infer)


def _binary(label, left, right):
    """Lift two triples (native, target, equivalence proof) through a connective."""
    a, b, ab = left
    c, d, cd = right
    rule = {"wa": "anbi12i", "wi": "imbi12i"}[label]
    return S(label, a, c), S(label, b, d), S(rule, a, b, c, d, ab, cd)


def _restricted(x, triple):
    p, q, pq = triple
    native = S("wral", p, x, cl(X))
    a, b, ab = _binary("wi", (mem(x, X), mem(x, X), S("biid", mem(x, X))), triple)
    mid, dst = all_(x, a), all_(x, b)
    return native, dst, chain(native, mid, dst, S("df-ral", p, x, cl(X)),
                              S("albii", a, b, x, ab))


def _choice(library):
    """Translate set.mm ac8, Choice for a disjoint family, including uniqueness."""
    x, y, z, w, v, u = X, Y, Z, W, V, U
    pred = both(mem(v, z), mem(v, y))
    other = both(mem(u, z), mem(u, y))
    unique = all_(u, imp(other, eq(u, v)))
    sel = ex(v, both(pred, unique))
    if not library:
        nonempty = all_(z, imp(mem(z, x), ex(v, mem(v, z))))
        disjoint = imp(neg(eq(z, w)), neg(ex(v, both(mem(v, z), mem(v, w)))))
        pairs = all_(z, all_(w, imp(mem(z, x), imp(mem(w, x), disjoint))))
        body = imp(both(nonempty, pairs), ex(y, all_(z, imp(mem(z, x), sel))))
        return _generalize([x], body, S("z-choice", x, y, z, w, v, u))

    # Nonempty and pairwise disjoint.
    nonempty = _restricted(z, (S("wne", cl(z), S("c0")), ex(v, mem(v, z)),
                               S("n0", v, cl(z))))
    a, b = mem(v, z), mem(v, w)
    ab = both(a, b)
    empty = S("wceq", S("cin", cl(z), cl(w)), S("c0"))
    mid = all_(v, imp(a, neg(b)))
    none = all_(v, neg(ab))
    ne = neg(ex(v, ab))
    first = chain(empty, mid, none, S("disj1", v, cl(z), cl(w)),
                  S("albii", imp(a, neg(b)), neg(ab), v, S("imnan", a, b)))
    second = chain(none, neg(neg(none)), ne, S("notnotb", none),
                   S("bicomi", ne, neg(neg(none)),
                     S("notbii", ex(v, ab), neg(none), S("df-ex", ab, v))))
    neq = S("wne", cl(z), cl(w)), neg(eq(z, w)), S("df-ne", cl(z), cl(w))
    disjoint = _binary("wi", neq, (empty, ne, chain(empty, none, ne, first, second)))
    inner = _restricted(w, disjoint)
    outer, nested, expand = _restricted(z, inner)
    a, b = mem(z, x), inner[1].args[0]
    moved = all_(w, imp(a, b))
    move = S("bicomi", moved, nested.args[0], S("19.21v", a, b, w))
    flat = all_(z, moved)
    shift = S("albii", nested.args[0], moved, z, move)
    hyp = _binary("wa", nonempty, (outer, flat, chain(outer, nested, flat, expand, shift)))

    # Expand v in the intersection, then E! v to an explicit witness and
    # a uniqueness implication. eu8 uses the opposite orientation of equality.
    member = S("wcel", cl(v), S("cin", cl(z), cl(y)))
    eu, eu2 = S("weu", member, v), S("weu", pred, v)
    rewrite = S("eubii", member, pred, v, S("elin", cl(v), cl(z), cl(y)))
    rev = all_(u, imp(other, eq(v, u)))
    expanded = ex(v, both(pred, rev))
    subst = S("anbi12d", eq(v, u), mem(v, z), mem(u, z), mem(v, y), mem(u, y),
              congr(v, u, mem(v, z), mem(u, z)), congr(v, u, mem(v, y), mem(u, y)))
    eu8 = S("eu8", pred, other, v, u, subst)
    flip = S("albii", imp(other, eq(v, u)), imp(other, eq(u, v)), u,
             S("imbi2i", eq(v, u), eq(u, v), other, S("equcom", v, u)))
    p, q, proof = _binary("wa", (pred, pred, S("biid", pred)), (rev, unique, flip))
    link = chain(eu2, expanded, sel, eu8, S("exbii", p, q, v, proof))
    l, r, lr = _restricted(z, (eu, sel, chain(eu, eu2, sel, rewrite, link)))
    result = ex(y, l), ex(y, r), S("exbii", l, r, y, lr)
    native, target, conversion = _binary("wi", hyp, result)
    return _generalize([x], target, S("mpbi", native, target, S("ac8", x, y, z, w, v), conversion))
