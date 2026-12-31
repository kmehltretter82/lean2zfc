"""Hash-consed Metamath proof trees, including syntax proofs, and compressed output."""

from collections import Counter
from functools import cache
import textwrap


class Node:
    __slots__ = ("label", "args")

    def __init__(self, label, args):
        self.label, self.args = label, args


@cache
def step(label, *args):
    """Children are mandatory hypotheses in database order, then the rule fires."""
    return Node(label, args)


def var(name):
    return step("l2v." + name)


def render(p):
    """Render the final closed formula, never an intermediate sequent."""
    if p.label.startswith("l2v."):
        return p.label[4:]
    if p.label == "cv":
        return render(p.args[0])
    if p.label == "wfal":
        return "F."
    left, right = map(render, p.args)
    if p.label == "wal":
        return f"A. {right} {left}"
    if p.label == "wi":
        return f"( {left} -> {right} )"
    return left + {"wcel": " e. ", "wceq": " = "}[p.label] + right


def number(n):
    """One-based proof index. The final digit is base 20, earlier digits bijective base 5."""
    if n < 1:
        raise ValueError("Metamath proof indices start at one")
    q, d = divmod(n - 1, 20)
    s = chr(65 + d)
    while q:
        q, d = divmod(q - 1, 5)
        s = chr(85 + d) + s
    return s


def postorder(root):
    # A proof of thousands of dependent steps may exceed Python's call stack.
    seen, order, work = set(), [], [(root, False)]
    while work:
        node, ready = work.pop()
        if ready:
            order.append(node)
        elif node not in seen:
            seen.add(node)
            work.append((node, True))
            work.extend((x, False) for x in reversed(node.args))
    return order


def theorem(statement, proof, name):
    """Return a single closed $p and the labels it uses. No generated $a or $e."""
    order = postorder(proof)
    refs = Counter(x for p in order for x in p.args)
    labels = Counter(p.label for p in order)
    floats = sorted(label for label in labels if label.startswith("l2v."))
    variables = [f[4:] for f in floats]
    mandatory = {p.label for p in postorder(statement) if p.label.startswith("l2v.")}
    if not mandatory.issubset(floats):
        raise ValueError("statement variable absent from proof")
    # Mandatory $f hypotheses come first, implicitly. All other labels are explicit.
    implicit = [f for f in floats if f in mandatory]
    explicit = [f for f, _ in labels.most_common() if f not in mandatory]
    codes = {label: number(i) for i, label in enumerate(implicit + explicit, 1)}
    saved, chunks = {}, []
    work = [(proof, False)]
    while work:
        p, ready = work.pop()
        if p in saved:
            chunks.append(saved[p])
        elif ready or not p.args:
            chunks.append(codes[p.label])
            if p.args and refs[p] > 1:
                chunks.append("Z")
                saved[p] = number(len(codes) + len(saved) + 1)
        else:
            work.append((p, True))
            work.extend((x, False) for x in reversed(p.args))
    lines = ["${"]
    if variables:
        lines.append("$v " + " ".join(variables) + " $.")
        for f, x in zip(floats, variables):
            lines.append(f"{name}.{f} $f setvar {x} $.")
        if len(variables) > 1:
            lines.append("$d " + " ".join(variables) + " $.")
    lines.append(f"{name} $p |- {render(statement)} $=")
    names = [name + "." + f if f in floats else f for f in explicit]
    lines.append("( " + " ".join(names) + " )")
    data = "".join(chunks)
    lines.extend(data[i:i+76] for i in range(0, len(data), 76))
    lines.extend(["$.", "$}"])
    wrap = textwrap.TextWrapper(width=78, break_long_words=False, break_on_hyphens=False)
    return "\n".join(wrap.fill(line) for line in lines) + "\n", set(explicit) - set(floats)
