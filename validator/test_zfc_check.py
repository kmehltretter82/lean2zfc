import copy
import itertools
import json
import pathlib
import subprocess
import unittest

from validator.zfc_check import (
    AXIOM_NAMES,
    axiom_formula,
    choice_formula,
    diagnose,
    ext_formula,
    infinity_formula,
    mem,
    eq,
    regularity_formula,
    replacement_formula,
    separation_formula,
)

ROOT = pathlib.Path(__file__).resolve().parents[1]
ARTIFACTS = ROOT / "artifacts"
VECTORS = ARTIFACTS / "vectors"
GOLDEN = ROOT / ".lake" / "build" / "bin" / "lean2zfc-golden"
VECTOR = ROOT / ".lake" / "build" / "bin" / "lean2zfc-vector"


def lean_diagnose(path: pathlib.Path) -> dict:
    output = subprocess.check_output([str(VECTOR), str(path)], cwd=ROOT, text=True)
    return json.loads(output)


def normalized(diagnostic: dict) -> dict:
    result = {"ok": diagnostic["ok"]}
    if not diagnostic["ok"]:
        result["kind"] = diagnostic["kind"]
        if "step" in diagnostic:
            result["step"] = diagnostic["step"]
        if diagnostic["kind"] == "ruleMismatch" and "rule" in diagnostic:
            result["rule"] = diagnostic["rule"]
    return result


class CrossCheckerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        subprocess.run(
            ["lake", "build", "lean2zfc-golden", "lean2zfc-vector"],
            cwd=ROOT,
            check=True,
            capture_output=True,
        )
        subprocess.run([str(GOLDEN), str(ARTIFACTS)], cwd=ROOT, check=True, capture_output=True)
        VECTORS.mkdir(parents=True, exist_ok=True)

    def load(self, name: str) -> dict:
        return json.loads((ARTIFACTS / f"{name}.json").read_text())

    def assert_agreement(self, name: str, document: dict, kind: str = "",
                         step: int | None = None) -> None:
        path = VECTORS / f"{name}.json"
        path.write_text(json.dumps(document, separators=(",", ":")))
        python = diagnose(document).as_dict()
        lean = lean_diagnose(path)
        self.assertEqual(normalized(python), normalized(lean), name)
        if kind:
            self.assertFalse(python["ok"], name)
            self.assertEqual(python["kind"], kind, name)
            if step is not None:
                self.assertEqual(python.get("step"), step, name)
        else:
            self.assertTrue(python["ok"], name)

    def test_positive_golden_certificates(self) -> None:
        for path in sorted(ARTIFACTS.glob("*.json")):
            with self.subTest(certificate=path.name):
                self.assert_agreement(path.stem, json.loads(path.read_text()))

    def test_embedded_axioms_match_lean(self) -> None:
        for name in sorted(AXIOM_NAMES):
            with self.subTest(axiom=name):
                document = self.load(f"axiom-{name}")
                axiom = document["steps"][0]["rule"]["axiom"]
                parameter = axiom.get("phi", axiom.get("psi"))
                from validator.zfc_check import parse_formula
                expected = axiom_formula(name, parse_formula(parameter) if parameter else None)
                self.assertEqual(parse_formula(document["statement"]), expected)
                self.assert_agreement(f"axiom-{name}", document)

    def test_tampered_step(self) -> None:
        document = self.load("existsSelf")
        document["steps"][2]["seq"]["concl"] = {"k": "bot"}
        self.assert_agreement("tampered-step", document, "ruleMismatch", 2)

    def test_escaped_hypothesis(self) -> None:
        document = self.load("generalization")
        equality = {"k": "eq", "i": 0, "j": 0}
        document["steps"][0] = {
            "rule": {"op": "hyp"},
            "seq": {"depth": 1, "hyps": [equality], "concl": equality},
        }
        self.assert_agreement("escaped-hypothesis", document, "escapedHypothesis", 1)

    def test_bad_schema_side_conditions(self) -> None:
        separation = self.load("axiom-separation")
        separation["steps"][0]["rule"]["axiom"]["phi"] = {"k": "mem", "i": 0, "j": 1}
        self.assert_agreement("bad-separation", separation, "schemaSideCondition", 0)
        replacement = self.load("axiom-replacement")
        replacement["steps"][0]["rule"]["axiom"]["psi"] = {"k": "mem", "i": 0, "j": 3}
        self.assert_agreement("bad-replacement", replacement, "schemaSideCondition", 0)

    def test_choice_under_zf_only(self) -> None:
        document = self.load("axiom-choice")
        document["policy"] = "zfOnly"
        self.assert_agreement("choice-zf-only", document, "choiceForbidden", 0)

    def test_wrong_statement(self) -> None:
        document = self.load("existsSelf")
        document["statement"] = {"k": "all", "body": {"k": "eq", "i": 0, "j": 0}}
        self.assert_agreement("wrong-statement", document, "rootMismatch")

    def test_bad_premise_and_ill_formed_step(self) -> None:
        bad_premise = self.load("existsSelf")
        bad_premise["steps"][2]["rule"]["p"] = 99
        self.assert_agreement("bad-premise", bad_premise, "badPremise", 2)
        ill_formed = self.load("existsSelf")
        ill_formed["steps"][2]["seq"]["depth"] = 0
        self.assert_agreement("ill-formed", ill_formed, "illFormedSequent", 2)

    def test_strict_schema_errors(self) -> None:
        document = self.load("existsSelf")
        document["steps"][0]["seq"]["concl"]["extra"] = 0
        self.assertEqual(diagnose(document).kind, "schemaError")
        document = self.load("existsSelf")
        del document["steps"][1]["rule"]["p"]
        result = diagnose(document)
        self.assertEqual(result.kind, "schemaError")
        self.assertEqual(result.step, 1)
        document = self.load("existsSelf")
        document["steps"][0]["seq"]["depth"] = True
        self.assertEqual(diagnose(document).kind, "schemaError")


def evaluate(formula: tuple, environment: list, domain: list[frozenset]) -> bool:
    kind = formula[0]
    if kind == "mem":
        return environment[formula[1]] in environment[formula[2]]
    if kind == "eq":
        return environment[formula[1]] == environment[formula[2]]
    if kind == "bot":
        return False
    if kind == "imp":
        return not evaluate(formula[1], environment, domain) or evaluate(formula[2], environment, domain)
    if kind == "all":
        return all(evaluate(formula[1], [value] + environment, domain) for value in domain)
    raise ValueError(kind)


def finite_set_domain() -> list[frozenset]:
    domain = {frozenset()}
    for _ in range(3):
        values = list(domain)
        subsets = {
            frozenset(combination)
            for size in range(len(values) + 1)
            for combination in itertools.combinations(values, size)
        }
        domain.update(subsets)
    return list(domain)


class FiniteModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.domain = finite_set_domain()

    def test_axiom_layouts_in_concrete_model(self) -> None:
        self.assertEqual(len(self.domain), 16)
        self.assertTrue(evaluate(ext_formula(), [], self.domain))
        self.assertTrue(evaluate(regularity_formula(), [], self.domain))
        self.assertTrue(evaluate(choice_formula(), [], self.domain))
        self.assertTrue(evaluate(separation_formula(mem(0, 2)), [], self.domain))
        self.assertTrue(evaluate(replacement_formula(eq(0, 1)), [], self.domain))
        self.assertFalse(evaluate(infinity_formula(), [], self.domain))


if __name__ == "__main__":
    unittest.main()
