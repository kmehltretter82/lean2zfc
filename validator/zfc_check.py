#!/usr/bin/env python3
import json
import sys
from dataclasses import dataclass
from typing import Any, Callable, Optional

Formula = tuple
Env = list[int]


@dataclass(frozen=True)
class Diagnostic:
    ok: bool
    kind: str = ""
    step: Optional[int] = None
    rule: Optional[str] = None
    message: str = ""

    def as_dict(self) -> dict[str, Any]:
        result: dict[str, Any] = {"ok": self.ok}
        if not self.ok:
            result["kind"] = self.kind
            if self.step is not None:
                result["step"] = self.step
            if self.rule is not None:
                result["rule"] = self.rule
            if self.message:
                result["message"] = self.message
        return result


class SchemaError(Exception):
    pass


def _object(value: Any, keys: set[str]) -> dict[str, Any]:
    if not isinstance(value, dict) or set(value) != keys:
        raise SchemaError(f"expected object with keys {sorted(keys)}")
    return value


def _index(value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise SchemaError("expected a non-negative integer")
    return value


def parse_formula(value: Any) -> Formula:
    if not isinstance(value, dict) or "k" not in value:
        raise SchemaError("expected a formula object")
    kind = value["k"]
    if kind in ("mem", "eq"):
        obj = _object(value, {"k", "i", "j"})
        return (kind, _index(obj["i"]), _index(obj["j"]))
    if kind == "bot":
        _object(value, {"k"})
        return ("bot",)
    if kind == "imp":
        obj = _object(value, {"k", "l", "r"})
        return ("imp", parse_formula(obj["l"]), parse_formula(obj["r"]))
    if kind == "all":
        obj = _object(value, {"k", "body"})
        return ("all", parse_formula(obj["body"]))
    raise SchemaError(f"unknown formula kind {kind!r}")


def formula_json(formula: Formula) -> dict[str, Any]:
    kind = formula[0]
    if kind in ("mem", "eq"):
        return {"k": kind, "i": formula[1], "j": formula[2]}
    if kind == "bot":
        return {"k": "bot"}
    if kind == "imp":
        return {"k": "imp", "l": formula_json(formula[1]), "r": formula_json(formula[2])}
    if kind == "all":
        return {"k": "all", "body": formula_json(formula[1])}
    raise SchemaError(f"unknown formula kind {kind!r}")


def lift_renaming(f: Callable[[int], int]) -> Callable[[int], int]:
    return lambda i: 0 if i == 0 else f(i - 1) + 1


def ren(f: Callable[[int], int], formula: Formula) -> Formula:
    kind = formula[0]
    if kind in ("mem", "eq"):
        return (kind, f(formula[1]), f(formula[2]))
    if kind == "bot":
        return formula
    if kind == "imp":
        return ("imp", ren(f, formula[1]), ren(f, formula[2]))
    if kind == "all":
        return ("all", ren(lift_renaming(f), formula[1]))
    raise SchemaError(f"unknown formula kind {kind!r}")


def shift(cutoff: int, amount: int, formula: Formula) -> Formula:
    return ren(lambda i: i if i < cutoff else i + amount, formula)


def inst(formula: Formula, value: int) -> Formula:
    return ren(lambda i: value if i == 0 else i - 1, formula)


def wf_at(depth: int, formula: Formula) -> bool:
    kind = formula[0]
    if kind in ("mem", "eq"):
        return formula[1] < depth and formula[2] < depth
    if kind == "bot":
        return True
    if kind == "imp":
        return wf_at(depth, formula[1]) and wf_at(depth, formula[2])
    if kind == "all":
        return wf_at(depth + 1, formula[1])
    raise SchemaError(f"unknown formula kind {kind!r}")


def occurs_free(index: int, formula: Formula) -> bool:
    kind = formula[0]
    if kind in ("mem", "eq"):
        return formula[1] == index or formula[2] == index
    if kind == "bot":
        return False
    if kind == "imp":
        return occurs_free(index, formula[1]) or occurs_free(index, formula[2])
    if kind == "all":
        return occurs_free(index + 1, formula[1])
    raise SchemaError(f"unknown formula kind {kind!r}")


def neg(phi: Formula) -> Formula:
    return ("imp", phi, ("bot",))


def conj(phi: Formula, psi: Formula) -> Formula:
    return neg(("imp", phi, neg(psi)))


def disj(phi: Formula, psi: Formula) -> Formula:
    return ("imp", neg(phi), psi)


def biimp(phi: Formula, psi: Formula) -> Formula:
    return conj(("imp", phi, psi), ("imp", psi, phi))


def ex(phi: Formula) -> Formula:
    return neg(("all", neg(phi)))


def exu(phi: Formula) -> Formula:
    return ex(conj(phi, ("all", ("imp", shift(1, 1, phi), ("eq", 0, 1)))))


def mem(i: int, j: int) -> Formula:
    return ("mem", i, j)


def eq(i: int, j: int) -> Formula:
    return ("eq", i, j)


BOT = ("bot",)


def ext_formula() -> Formula:
    return ("all", ("all", ("imp", ("all", biimp(mem(0, 2), mem(0, 1))), eq(1, 0))))


def empty_formula() -> Formula:
    return ex(("all", neg(mem(0, 1))))


def pairing_formula() -> Formula:
    return ("all", ("all", ex(("all", biimp(mem(0, 1), disj(eq(0, 3), eq(0, 2)))))))


def union_formula() -> Formula:
    return ("all", ex(("all", biimp(mem(0, 1), ex(conj(mem(0, 3), mem(1, 0)))))))


def powerset_formula() -> Formula:
    return ("all", ex(("all", biimp(mem(0, 1), ("all", ("imp", mem(0, 1), mem(0, 3)))))))


def infinity_formula() -> Formula:
    empty = ex(conj(mem(0, 1), ("all", neg(mem(0, 1)))))
    successor = ("all", ("imp", mem(0, 1),
        ex(conj(mem(0, 2), ("all", biimp(mem(0, 1), disj(mem(0, 2), eq(0, 2))))))))
    return ex(conj(empty, successor))


def regularity_formula() -> Formula:
    return ("all", ("imp", ex(mem(0, 1)),
        ex(conj(mem(0, 1), ("all", ("imp", mem(0, 1), neg(mem(0, 2))))))))


def choice_formula() -> Formula:
    nonempty = ("all", ("imp", mem(0, 1), ex(mem(0, 1))))
    disjoint = ("all", ("all", ("imp", mem(1, 2), ("imp", mem(0, 2),
        ("imp", neg(eq(1, 0)), neg(ex(conj(mem(0, 2), mem(0, 1)))))))))
    selector = ex(("all", ("imp", mem(0, 2), exu(conj(mem(0, 1), mem(0, 2))))))
    return ("all", ("imp", conj(nonempty, disjoint), selector))


def separation_formula(phi: Formula) -> Formula:
    return ("all", ex(("all", biimp(mem(0, 1), conj(mem(0, 2), phi)))))


def replacement_formula(psi: Formula) -> Formula:
    psi1 = ren(lambda i: 1 if i == 0 else 0 if i == 1 else 2 if i == 2 else i - 1, psi)
    psi2 = ren(lambda i: 3 if i == 2 else 2 if i == 3 else i, psi)
    functional = ("all", ("imp", mem(0, 1), exu(psi1)))
    image = ex(("all", biimp(mem(0, 1), ex(conj(mem(0, 3), psi2)))))
    return ("all", ("imp", functional, image))


AXIOM_NAMES = {
    "ext", "emptySet", "pairing", "union", "powerset", "infinity",
    "regularity", "choice", "separation", "replacement",
}


def axiom_formula(name: str, parameter: Optional[Formula] = None) -> Formula:
    if name == "ext":
        return ext_formula()
    if name == "emptySet":
        return empty_formula()
    if name == "pairing":
        return pairing_formula()
    if name == "union":
        return union_formula()
    if name == "powerset":
        return powerset_formula()
    if name == "infinity":
        return infinity_formula()
    if name == "regularity":
        return regularity_formula()
    if name == "choice":
        return choice_formula()
    if name == "separation":
        if parameter is None:
            raise SchemaError("separation requires phi")
        return separation_formula(parameter)
    if name == "replacement":
        if parameter is None:
            raise SchemaError("replacement requires psi")
        return replacement_formula(parameter)
    raise SchemaError(f"unknown axiom {name!r}")


def axiom_side_ok(depth: int, name: str, parameter: Optional[Formula]) -> bool:
    if name == "separation":
        return parameter is not None and wf_at(depth + 3, parameter) and not occurs_free(1, parameter)
    if name == "replacement":
        return parameter is not None and wf_at(depth + 4, parameter) and not occurs_free(3, parameter)
    return True


def parse_axiom(value: Any) -> tuple[str, Optional[Formula]]:
    if not isinstance(value, dict) or "name" not in value:
        raise SchemaError("expected an axiom object")
    name = value["name"]
    if name not in AXIOM_NAMES:
        raise SchemaError(f"unknown axiom {name!r}")
    if name == "separation":
        obj = _object(value, {"name", "phi"})
        return name, parse_formula(obj["phi"])
    if name == "replacement":
        obj = _object(value, {"name", "psi"})
        return name, parse_formula(obj["psi"])
    _object(value, {"name"})
    return name, None


RULE_FIELDS = {
    "hyp": {"op"},
    "weaken": {"op", "p"},
    "mp": {"op", "p", "q"},
    "impIntro": {"op", "p", "phi"},
    "exFalso": {"op", "p"},
    "dne": {"op", "p"},
    "allIntro": {"op", "p"},
    "allElim": {"op", "p", "v"},
    "eqRefl": {"op"},
    "eqSubst": {"op", "phi", "i", "j"},
    "liftDepth": {"op", "p"},
    "dropDepth": {"op", "p"},
    "axiom": {"op", "axiom"},
}


def parse_rule(value: Any) -> tuple[str, dict[str, Any]]:
    if not isinstance(value, dict) or "op" not in value:
        raise SchemaError("expected a rule object")
    op = value["op"]
    if op not in RULE_FIELDS:
        raise SchemaError(f"unknown rule {op!r}")
    obj = _object(value, RULE_FIELDS[op])
    return op, obj


def parse_sequent(value: Any) -> tuple[int, list[Formula], Formula]:
    obj = _object(value, {"depth", "hyps", "concl"})
    depth = _index(obj["depth"])
    if not isinstance(obj["hyps"], list):
        raise SchemaError("hyps must be an array")
    return depth, [parse_formula(h) for h in obj["hyps"]], parse_formula(obj["concl"])


def _failure(kind: str, step: Optional[int] = None, rule: Optional[str] = None,
             message: str = "") -> Diagnostic:
    return Diagnostic(False, kind, step, rule, message)


def diagnose(document: Any) -> Diagnostic:
    try:
        obj = _object(document, {"format", "policy", "statement", "steps"})
        if obj["format"] != "lean2zfc.pzfc.v0":
            raise SchemaError("unsupported format")
        policy = obj["policy"]
        if policy not in ("zfOnly", "zfc"):
            raise SchemaError("unknown policy")
        statement = parse_formula(obj["statement"])
        raw_steps = obj["steps"]
        if not isinstance(raw_steps, list):
            raise SchemaError("steps must be an array")
    except SchemaError as error:
        return _failure("schemaError", message=str(error))
    if not wf_at(0, statement):
        return _failure("statementNotClosed")
    if not raw_steps:
        return _failure("emptyCertificate")
    sequents: list[tuple[int, list[Formula], Formula]] = []
    for k, raw_step in enumerate(raw_steps):
        try:
            step = _object(raw_step, {"rule", "seq"})
            op, rule = parse_rule(step["rule"])
            sequent = parse_sequent(step["seq"])
        except SchemaError as error:
            return _failure("schemaError", k, message=str(error))
        depth, hyps, concl = sequent
        if not wf_at(depth, concl) or any(not wf_at(depth, h) for h in hyps):
            return _failure("illFormedSequent", k)
        sequents.append(sequent)

        def premise(index: Any) -> tuple[int, list[Formula], Formula]:
            p = _index(index)
            if p >= k:
                raise SchemaError(f"badPremise:{p}")
            return sequents[p]

        try:
            if op == "hyp":
                valid = hyps == [concl]
                if not valid:
                    return _failure("ruleMismatch", k, op)
            elif op == "weaken":
                q = premise(rule["p"])
                if q[0] != depth or q[2] != concl or any(h not in hyps for h in q[1]):
                    return _failure("ruleMismatch", k, op)
            elif op == "mp":
                q1 = premise(rule["p"])
                q2 = premise(rule["q"])
                if q1[2][0] != "imp":
                    return _failure("ruleMismatch", k, op)
                a, b = q1[2][1], q1[2][2]
                if q1[0] != depth or q2[0] != depth or q1[1] != hyps or q2[1] != hyps \
                        or q2[2] != a or concl != b:
                    return _failure("ruleMismatch", k, op)
            elif op == "impIntro":
                q = premise(rule["p"])
                phi = parse_formula(rule["phi"])
                if q[0] != depth or hyps != [h for h in q[1] if h != phi] \
                        or concl != ("imp", phi, q[2]):
                    return _failure("ruleMismatch", k, op)
            elif op == "exFalso":
                q = premise(rule["p"])
                if q[0] != depth or q[1] != hyps or q[2] != BOT:
                    return _failure("ruleMismatch", k, op)
            elif op == "dne":
                q = premise(rule["p"])
                if q[0] != depth or q[1] != hyps or q[2] != neg(neg(concl)):
                    return _failure("ruleMismatch", k, op)
            elif op == "allIntro":
                q = premise(rule["p"])
                if concl[0] != "all" or q[0] != depth + 1 or q[2] != concl[1]:
                    return _failure("ruleMismatch", k, op)
                if q[1] != [shift(0, 1, h) for h in hyps]:
                    return _failure("escapedHypothesis", k)
            elif op == "allElim":
                q = premise(rule["p"])
                v = _index(rule["v"])
                if q[2][0] != "all":
                    return _failure("ruleMismatch", k, op)
                if q[0] != depth or q[1] != hyps or v >= depth or concl != inst(q[2][1], v):
                    return _failure("ruleMismatch", k, op)
            elif op == "eqRefl":
                if hyps or concl[0] != "eq" or concl[1] != concl[2]:
                    return _failure("ruleMismatch", k, op)
            elif op == "eqSubst":
                phi = parse_formula(rule["phi"])
                i, j = _index(rule["i"]), _index(rule["j"])
                expected = ("imp", eq(i, j), ("imp", inst(phi, i), inst(phi, j)))
                if hyps or i >= depth or j >= depth or not wf_at(depth + 1, phi) or concl != expected:
                    return _failure("ruleMismatch", k, op)
            elif op == "liftDepth":
                q = premise(rule["p"])
                if q[0] + 1 != depth or hyps != [shift(0, 1, h) for h in q[1]] \
                        or concl != shift(0, 1, q[2]):
                    return _failure("ruleMismatch", k, op)
            elif op == "dropDepth":
                q = premise(rule["p"])
                if q[0] != depth + 1 or q[1] != [shift(0, 1, h) for h in hyps] \
                        or q[2] != shift(0, 1, concl):
                    return _failure("ruleMismatch", k, op)
            elif op == "axiom":
                name, parameter = parse_axiom(rule["axiom"])
                if hyps:
                    return _failure("ruleMismatch", k, op)
                if name == "choice" and policy == "zfOnly":
                    return _failure("choiceForbidden", k)
                if not axiom_side_ok(depth, name, parameter):
                    return _failure("schemaSideCondition", k)
                if concl != axiom_formula(name, parameter):
                    return _failure("ruleMismatch", k, op)
        except SchemaError as error:
            message = str(error)
            if message.startswith("badPremise:"):
                return _failure("badPremise", k, op, message)
            return _failure("schemaError", k, op, message)
    if sequents[-1] != (0, [], statement):
        return _failure("rootMismatch")
    return Diagnostic(True)


def check_zfc(document: Any) -> bool:
    return diagnose(document).ok


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(f"usage: {argv[0]} CERTIFICATE.json", file=sys.stderr)
        return 2
    try:
        with open(argv[1], encoding="utf-8") as handle:
            document = json.load(handle)
    except (OSError, json.JSONDecodeError) as error:
        print(f"schemaError: {error}", file=sys.stderr)
        return 2
    result = diagnose(document)
    if result.ok:
        print("ok")
        return 0
    location = "" if result.step is None else f" at step {result.step}"
    rule = "" if result.rule is None else f" ({result.rule})"
    print(f"{result.kind}{location}{rule}: {result.message}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
