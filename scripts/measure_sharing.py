#!/usr/bin/env python3
"""Count distinct subformulas across the sequents of each valid ZF certificate.

This measures possible sharing. It does not change validation or the wire format.
"""

import argparse
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "validator"))
import zfc_check  # noqa: E402


def distinct_nodes(doc):
    # The validator interns formulas. Walk only nodes reachable from counted
    # roots, excluding unused axioms, rule arguments and checker intermediates.
    seen = set()
    for step in doc["steps"]:
        seq = step["seq"]
        pending = [seq["concl"], *seq["hyps"]]
        while pending:
            f = pending.pop()
            if f in seen:
                continue
            seen.add(f)
            if f.k == "imp":
                pending.extend((f.a, f.b))
            elif f.k == "all":
                pending.append(f.a)
    return len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=pathlib.Path)
    for path in parser.parse_args().files:
        doc = zfc_check.parse(path.read_text(encoding="utf-8"))
        total = zfc_check.check(doc, policy="zfOnly")["formula_nodes"]
        count = distinct_nodes(doc)
        print(f"{path} expanded={total} distinct={count} ratio={total / count:.1f}")


if __name__ == "__main__":
    main()
