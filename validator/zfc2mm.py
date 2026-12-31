#!/usr/bin/env python3
"""Check a lean2zfc certificate and export one or both Metamath proof formats."""

import argparse
from pathlib import Path
import re
import sys

import zfc_check
from metamath.library import CHOICE, Library
from metamath.logic import translate
from metamath.proof import theorem


BASE = Path(__file__).with_name("metamath")


def export(doc, name, policy, library=None):
    """Emit one checked input. Call zfc_check.check before invoking this function."""
    if not re.fullmatch(r"[a-zA-Z0-9._-]+", name):
        raise ValueError("theorem name must use ASCII letters, digits, dot, underscore or hyphen")
    label = "l2zfc." + name
    stmt, proof = translate(doc, library is not None)
    body, deps = theorem(stmt, proof, label)
    if library is None:
        prelude = (BASE / "standalone.mm").read_text(encoding="ascii")
        used = sorted(d for d in deps if d.startswith(("z-", "ax-")) and d not in ("ax-gen", "ax-mp"))
        choice = "z-choice" in deps
        if choice:
            if policy != "zfc":
                raise ValueError("Choice requires --policy zfc")
            prelude += (BASE / "choice.mm").read_text(encoding="ascii")
    else:
        used = library.audit(deps, policy)
        choice = bool(CHOICE.intersection(used))
        prelude = "$[ set.mm $]\n"
    report = f"policy={policy} choice={'yes' if choice else 'no'} dependencies={','.join(used) or 'logic-only'}"
    return prelude + f"$( {report} $)\n" + body, report


def run(args):
    targets = [p for p in (args.standalone, args.setmm) if p]
    if not targets:
        raise ValueError("specify --standalone OUTPUT or --setmm OUTPUT or both")
    inputs = [args.cert]
    if args.expect_statement:
        inputs.append(args.expect_statement)
    if args.setmm:
        inputs.append(args.setmm.with_name("set.mm"))
    if len(set(p.resolve() for p in targets)) != len(targets) or any(
            t.resolve() == i.resolve() or t.name == "set.mm" for t in targets for i in inputs):
        raise ValueError("use distinct input and output paths, reserving set.mm for the library")

    expected = None
    if args.expect_statement:
        expected = zfc_check.parse(args.expect_statement.read_text(encoding="utf-8"))
        if not isinstance(expected, zfc_check.F):
            raise ValueError("expected a formula in --expect-statement")
    doc = zfc_check.parse(args.cert.read_text(encoding="utf-8"))
    # Neither the caller nor the document can silently grant the other Choice.
    policy = "zfc" if (args.policy == "zfc" and isinstance(doc, dict)
                        and doc.get("policy") == "zfc") else "zfOnly"
    stats = zfc_check.check(doc, policy=policy, expect=expected)
    outputs = []
    for path in targets:
        library = Library(path.with_name("set.mm")) if path == args.setmm else None
        text, report = export(doc, args.name, policy, library)
        outputs.append((path, text, report))
    for path, text, report in outputs:
        path.write_text(text, encoding="ascii")
        print(f"{path} l2zfc.{args.name} steps={stats['steps']} bytes={len(text)} {report}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cert", type=Path)
    parser.add_argument("--standalone", type=Path, metavar="OUT.mm", help="self-contained database")
    parser.add_argument("--setmm", type=Path, metavar="OUT.mm", help="include pinned set.mm beside OUT.mm")
    parser.add_argument("--name", default="result", help="theorem label suffix (default: result)")
    parser.add_argument("--policy", choices=("zfOnly", "zfc"), default="zfOnly")
    parser.add_argument("--expect-statement", type=Path, metavar="FORMULA.json")
    try:
        run(parser.parse_args())
    except (OSError, ValueError, RecursionError, zfc_check.Reject) as e:
        print(f"REJECTED: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
