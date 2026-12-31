# lean2zfc

`lean2zfc` produces first-order **ZF proof certificates** for a bounded fragment of
Lean 4. Each certificate contains a derivation using only membership and equality
as atomic predicates. A Lean checker and a separate standard-library Python program
can validate it. The target calculus also supports ZFC. The source command always
checks under `zfOnly`.

**Milestones 1–3, 6a and 5 are complete.** The command accepts named theorems
about Booleans, functions with empty domain and natural numbers, including
`Nat.zero_add`. The latter produces 8,216 steps and 186 MB of JSON. See the
[measurements and decision point](docs/ROADMAP.md#milestone-5-results-and-decision-point)
before planning larger examples. The global `compile_sound` theorem remains deferred.

## Try a named theorem

Build with Leap for the pinned Lean 4.36.0 toolchain. The build runs the Lean tests.

```sh
~/.local/bin/leap build --wfail
mkdir -p artifacts
```

Save the following as `artifacts/Example.lean`. Omitting `to` and both paths checks
the proof and reports counts without writing files.

```lean
import Lean2ZFC

theorem empty_fn_ext (f g : Empty → Bool) : f = g := by
  funext x
  exact Empty.elim x

#zfc_certify empty_fn_ext to "artifacts/empty.cert.json" "artifacts/empty.stmt.json"
#zfc_certify Nat.zero_add
```

```sh
~/.local/bin/leap lean artifacts/Example.lean
python3 validator/zfc_check.py artifacts/empty.cert.json --policy zfOnly --expect-statement artifacts/empty.stmt.json
```

The second file is the expected sentence computed from the source snapshot. Keep
that expectation under your control when checking a certificate received from
someone else. Without it the Python command checks the certificate's own claim.

## Check the proof with Metamath

The [Metamath exporter](docs/METAMATH.md) reads the same JSON certificate. It can
produce a self-contained database with a fixed set of rules, a proof against
the standard `set.mm` library, or both in one run. The latter adds no axioms.
Both preserve the expanded first-order statement. The standalone proof of
`Nat.zero_add` takes about 2.4 MB.

```sh
python3 validator/zfc2mm.py artifacts/empty.cert.json --expect-statement artifacts/empty.stmt.json --name empty --standalone artifacts/empty.mm
metamath 'read artifacts/empty.mm' 'verify proof *' 'exit'
```

The default is ZF. A proof using Choice requires both a `zfc` certificate and
explicit `--policy zfc`. The [guide](docs/METAMATH.md) includes the pinned library,
the axiom audit, the ZFC example and the verification commands.

## Scope

The core has `Empty`, `Unit`, `Bool`, `Nat`, simple functions, first-order logic,
equality, primitive recursion and induction. The front end supports a subset of
kernel proof terms for these constructs. It preserves actual universe arguments
when specializing helpers. An unsupported construction or exhausted budget gives
`UnsupportedFeature` or `ResourceLimitReached`. Neither diagnostic says anything
about provability in ZF. Dependent function types, internal universes, arbitrary
recursion and user-supplied axioms are outside this source fragment.

This is an independent community project with no affiliation with the Lean FRO.

---

## Three-Layer Architecture

The compiler keeps all set encodings outside the first-order certificate kernel.

```text
┌──────────────────────────────────────────────────────────────────────────┐
│ Layer 1: ZLeanCore (Typed Construction Language)                         │
│   Empty, Unit, Bool, Nat, Eq, Graph Functions (lam / app / funext),       │
│   explicit conversions (β, ι, δ), recursion and induction                │
└────────────────────────────────────┬─────────────────────────────────────┘
                                     │
                                     ▼
┌──────────────────────────────────────────────────────────────────────────┐
│ Layer 2: Relational Set Interpretation (Compiler Internal)               │
│   First-order defining formulas DenotesType(Γ, A, Y), DenotesVal(Γ, t, y)│
│   with existence, uniqueness (∃!), membership, and equality combinators  │
└────────────────────────────────────┬─────────────────────────────────────┘
                                     │
                                     ▼
┌──────────────────────────────────────────────────────────────────────────┐
│ Layer 3: Relational PureZFC Sequent-DAG Certificate                      │
│   De Bruijn variables + {∈, =} + Classical FOL + ZF / ZFC Axioms         │
│   Checked by: (1) Lean-verified checkZFC   (2) Standalone zfc_check.py   │
└──────────────────────────────────────────────────────────────────────────┘
```

1. **Why ZFC set graphs for dependent types?** In ZFC, $\emptyset$ is an ordinary set and functions are graphs with exact domains. Empty-domain types such as $\mathrm{Empty} \to \mathrm{Bool}$ have interpretation $\{\emptyset\}$, so any two inhabitants are equal by ordinary set extensionality without Partial Equivalence Relations (PERs).
2. **Why pure relational `PureZFC` at Layer 3?** Emitting certificates directly over $\{\in, =\}$ avoids putting definition-environment totality checks, proof-level definition elimination, or Metamath `$d` dummy-variable allocation inside the verified kernel and global compiler proofs.

---

## Three-Part Correctness Contract

| Guarantee | Target Artifact / Theorem | What It Establishes |
| :--- | :--- | :--- |
| **A. Target Checker Soundness** | `checkZFC_sound` (Lean 4) + reviewed `zfc_check.py` | Any certificate accepted under `policy ∈ {zfOnly, zfc}` with root sequent `(depth = 0, hyps = [], concl = stmt)` is derivable in `PureZF` (resp. `PureZFC`). *(Lean's proof covers `checkZFC`; `zfc_check.py` is an independently tested implementation of the same spec.)* |
| **B. Core Compiler Soundness** *(deferred, optional)* | `compile_sound` (Lean 4) | Not needed to trust an individual certificate ([`SPECIFICATION.md` §3.3](docs/SPECIFICATION.md)). Every valid `ZLeanCore` derivation compiles under `policy` to a `ZFCCert` accepted by `checkZFC` whose target formula equals `closeAllParams E Γ Ξ φ` (closing all open set, data, and hypothesis parameters). |
| **C. Source Correspondence** | `checkCorrespondence_sound` and `certifySource_sound` | Binds the compiled `ZLeanCore` statement and definitions to a canonical snapshot from the pinned `Lean.Environment`, permitting audited statement-preserving replacements (such as set-graph `funext`) without spoofing conclusions or dropping premises. |

---

The per-run theorems `certify_sound` and `certifySource_sound` connect accepted
outputs to derivability. The latter is relative to the extracted snapshot and
its [structural reading](Lean2ZFC/Source/Read.lean). Extraction, the mathematical
interpretation of the translation, serialization and the Python implementation
remain review boundaries. The [specification](docs/SPECIFICATION.md#42-statement-correspondence-and-trust-boundary)
details the contract.

## Relationship to Prior Work

- **Lisa (2024 *Mechanized HOL Reasoning in Set Theory*; Mar 2026 *Are Dependent Types in Set Theory Feasible?*):** Develops types-as-sets, contextual lambda/value representations, ADTs, and top-level polymorphism in first-order set theory (2024), and extends this to dependent products, Tarski–Grothendieck universes, and proof-producing typechecking in Lisa's extended logic (2026; inductive types and recursive definitions are not discussed in the 2026 paper, which refers back to the 2024 HOL work). `lean2zfc` targets bare relational `ZF`/`ZFC` (zero Grothendieck universes), checks every output with a Lean-verified checker (with a global compiler-correctness proof as an optional later goal), and supports `Nat` and primitive recursion. `Fin` is planned.
- **`con-leche` (2026):** Verifies an external Lean declaration checker in Lean via a uniform semantic model assuming `ZF⁻ + an ω-chain of Grothendieck universes`. `lean2zfc` instead produces per-theorem object-level derivations in plain `ZF`/`ZFC`.
- **Carneiro (`hol2mm`, `MM0`, `ConZF`):** `hol2mm` translates OpenTheory/HOL proofs into `set.mm` ZFC; `ConZF` proves the consistency of first-order ZF from excluded middle as a hypothesis using two predicative universes without `Classical.choice`, `propext`, or `Quot.sound`—demonstrating why source axiom checklists alone cannot certify ZFC interpretability.
- **Bresolin & Mamino ([*Reflections on Trusting Lean*](https://arxiv.org/abs/2610.30433), Oct 2026):** Shows that a sentence of second-order arithmetic is provable in ZFC plus infinitely many strongly inaccessible cardinals if and only if its translation is inhabited in Lean's type theory. This is a provability equivalence for arithmetic sentences only; it produces no per-theorem certificates and does not identify which theorems need only `ZF`/`ZFC`, which is what `lean2zfc` aims to do for its supported fragment.

---

## Documentation

- **[`docs/SPECIFICATION.md`](docs/SPECIFICATION.md)** — The v0 and natural-number specification covers `PureZFC` sequent-DAG calculus, `ZLeanCore` v0 syntax/typing/conversion rules, strengthened $\exists!$ relational invariants, `ChoicePolicy`, and Guarantee C snapshot contract.
- **[`docs/ROADMAP.md`](docs/ROADMAP.md)** — Execution order, go / no-go test, staged milestones (1–7, with dependent features split across 6a–6d), v0 showcase theorems, and mandatory negative rejection suite.

## Testing and layout

```sh
python3 tests/test_validator.py
scripts/lean2zfc list
scripts/lean2zfc emit myNot_myNot artifacts/not.cert.json artifacts/not.stmt.json
python3 scripts/measure_sharing.py artifacts/not.cert.json
```

The cross-check suite uses Leap and Python for negative cases, mutation testing,
the closed set-theory lemmas, and both hand-written and named inputs. The
`scripts/lean2zfc` driver operates on the hand-written examples and library.
Use `#zfc_certify` for Lean declarations.

| Directory | Contents |
| --- | --- |
| [Source](Lean2ZFC/Source/) | Snapshot, structural reader, proof lowering, correspondence proof and command |
| [ZLeanCore](Lean2ZFC/ZLeanCore/) | Syntax, typing, conversion and derivation checks |
| [Compile](Lean2ZFC/Compile/) | Relational translation, unfolding, compiler, per-run proof and hand-written examples |
| [ZF](Lean2ZFC/ZF/) and [Build](Lean2ZFC/Build/) | Set theory lemmas, proof extraction, schema replay and certificate builder |
| [PureZFC](Lean2ZFC/PureZFC/) | Sequent kernel, soundness theorem, relational predicates and JSON |
| [validator](validator/), [schema](schema/) | Independent checker, Metamath exporters and [certificate format](docs/CERTIFICATE_SCHEMA.md) |
| [Lean2ZFCTests](Lean2ZFCTests/), [tests](tests/), [scripts](scripts/) | Lean tests, cross-checks, driver and measurement tools |

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
