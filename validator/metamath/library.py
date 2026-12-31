"""Audit transitive proof dependencies against a byte-pinned set.mm database."""

import hashlib
import re

REVISION = "62ea0aa218114d9cfba5e13a3ab4063b3d6338ae"
SHA256 = "36f7e40d61227f1acaf7d8f06e6733e1727fd951379971c6b415a29e68040942"
LOGIC = {"ax-mp", "ax-gen"} | {f"ax-{i}" for i in range(1, 14)}
ZF = {"ax-ext", "ax-rep", "ax-sep", "ax-nul", "ax-pow", "ax-pr", "ax-un",
      "ax-reg", "ax-inf", "ax-inf2"}
CHOICE = {"ax-ac", "ax-ac2", "ax-cc", "ax-dc"}


class Library:
    """Index the pinned database. Independent proof checking is still required.

    This is deliberately not a parser for arbitrary user-supplied databases.
    All references in a compressed proof's label list are included, even if a
    label is unused. Floating and essential hypotheses have no dependencies.
    """

    def __init__(self, path):
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != SHA256:
            raise ValueError(f"expected unmodified set.mm at revision {REVISION}")
        self.dependencies = {}
        self.axioms = set()
        text = re.sub(rb"\$\(.*?\$\)", b" ", data, flags=re.DOTALL)
        for part in text.split(b"$."):
            head, _, proof = part.partition(b"$=")
            tokens = head.split()
            if not tokens:
                continue
            if b"$a" in tokens:
                pos = tokens.index(b"$a")
                label = tokens[pos-1].decode("ascii")
                if tokens[pos+1] == b"|-":
                    self.axioms.add(label)
                self.dependencies[label] = ()
            elif b"$p" in tokens:
                label = tokens[tokens.index(b"$p")-1].decode("ascii")
                words = proof.decode("ascii").split()
                if not words or any("?" in word for word in words):
                    self.dependencies[label] = None
                elif words[0] == "(":
                    self.dependencies[label] = tuple(words[1:words.index(")")])
                else:
                    self.dependencies[label] = tuple(words)
            elif b"$f" in tokens or b"$e" in tokens:
                kind = b"$f" if b"$f" in tokens else b"$e"
                self.dependencies[tokens[tokens.index(kind)-1].decode("ascii")] = ()

    def audit(self, labels, policy):
        pending = list(labels)
        seen = set()
        while pending:
            label = pending.pop()
            if label in seen:
                continue
            seen.add(label)
            deps = self.dependencies.get(label)
            if deps is None:
                raise ValueError(f"missing or incomplete set.mm dependency {label}")
            pending.extend(deps)
        # Syntax and definitions in this specific set.mm are part of the
        # reviewed library. Deny any other non-whitelisted assertion axiom.
        used = {a for a in self.axioms & seen if not a.startswith("df-")}
        allowed = LOGIC | ZF | (CHOICE if policy == "zfc" else set())
        if used - allowed:
            raise ValueError(f"forbidden dependencies: {sorted(used - allowed)}")
        return sorted(used - LOGIC)
