# lean2zfc

`lean2zfc` produces independently checkable proof certificates for a bounded
fragment of Lean 4. Choose the logical rules and the set axioms separately.
Both Lean and a standalone Python checker can replay propositional, ZF and
ZFC certificates. An experimental [IZF checker](docs/IZF.md) runs in Lean.

**[Roadmap status](docs/ROADMAP.md)** — Milestones 1–3, 5, 6a and 8 are
complete. Milestones 6b–7 cover the bounded operations listed below.
The named Lean theorem `Nat.zero_add` takes 8,216 steps. Shared JSON stores
the certificate in 952,426 bytes, compared with 185,962,182 bytes for the
expanded format. The optional global `compile_sound` theorem remains deferred.

## Choose a target for a named Lean theorem

| Logical rules | No set axioms | ZF | ZFC |
| --- | --- | --- | --- |
| Minimal | `using minimal` | unsupported | unsupported |
| Intuitionistic | `using intuitionistic` | unsupported | unsupported |
| Classical | `using classical` | `using classical with zf` | `using classical with zfc` |

A bare `#zfc_certify` keeps the original classical ZF default. Use `with zfc`
to permit Choice. The named theorem compiler currently produces proofs without Choice.
This option does not implement a translation of arbitrary `Classical.choice`.

With no set axioms the checker handles propositional natural deduction. Minimal
logic can derive `False` from a contradiction. Intuitionistic logic adds the rule
that derives any proposition from `False`. Classical logic adds excluded middle.
The compiler's first-order set encoding uses classical logic throughout.

From the project root, build with Leap and create the output directory.

```sh
~/.local/bin/leap build --wfail
mkdir -p artifacts
```

Save this example as `artifacts/LogicExample.lean`.

```lean
import Lean2ZFC

theorem contra (P : Prop) (h : P) (n : ¬P) : False := n h
theorem explode (P : Prop) (h : False) : P := False.elim h
theorem excluded (P : Prop) : P ∨ ¬P := Classical.em P

#zfc_certify contra using minimal to "artifacts/contra.json" "artifacts/contra.stmt.json"
#zfc_certify explode using intuitionistic
#zfc_certify excluded using classical
#zfc_certify Nat.zero_add using classical with zf
```

```sh
~/.local/bin/leap lean artifacts/LogicExample.lean
scripts/lean2zfc check artifacts/contra.json
python3 validator/zfc_check.py artifacts/contra.json --logic minimal --theory none --expect-statement artifacts/contra.stmt.json
```

The Python checker reports the strongest rule used in the submitted propositional
proof. A different proof of the same statement may use weaker rules.
See [formats and replay](docs/CERTIFICATE_SCHEMA.md) for the trust boundary.

## Check an intuitionistic set proof

The [IZF prototype](docs/IZF.md) checks hand-written first-order proofs.
For example, `outside` uses Separation to construct a set outside any given
set. Run these commands from the project root.

```sh
~/.local/bin/leap build --wfail
mkdir -p artifacts/izf
scripts/lean2zfc izf emit outside artifacts/izf/outside.json artifacts/izf/outside.stmt.json
scripts/lean2zfc izf check artifacts/izf/outside.json artifacts/izf/outside.stmt.json
```

For an audit, supply an independently reviewed statement. Emitting both
files together tests replay. Translating named Lean theorems to IZF and
independent Python replay of IZF proofs remain open.

Use `#certify` or `#zfc_certify` on a named `IZF.Certificate`. Plain `izf`
checks the standard set axioms. Add [`with brouwer`](docs/IZF.md#izf-with-brouwer)
to permit weak continuity for numbers (WC-N).

```lean
import Lean2ZFC
open Lean2ZFC.IZF

def outsideSet : Certificate := (Examples.outside, Examples.outsideProof)
#certify outsideSet using izf
#certify Examples.finiteInput using izf with brouwer
```

`finiteInput` proves that at each input, a finite prefix fixes the output of
a function from natural number sequences to natural numbers. The proof uses
WC-N, so plain IZF replay rejects it. The extension adds no axiom to Lean.

## Translate classical logic

`#zfc_negative` reads a classical propositional theorem and emits a minimal
proof of its [Gödel–Gentzen translation](docs/ROADMAP.md#milestone-8).
The three paths are the certificate, translated statement and original statement.
For the `excluded` example above, run these checks.

```lean
#zfc_negative excluded to "artifacts/em.json" "artifacts/em.target.json" "artifacts/em.source.json"
```

```sh
python3 validator/zfc_check.py artifacts/em.json --logic minimal --theory none --expect-statement artifacts/em.target.json --expect-source artifacts/em.source.json
```

The conclusion changes. For example, explosion `False → P` becomes
`False → ¬¬P`. Recovering the original proposition requires a separate proof.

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

Use a certificate path ending in `.dag.json` for [shared formulas](docs/CERTIFICATE_SCHEMA.md#shared-formulas).
Both checkers and both Metamath exporters accept this format.
The writer checks [the same row limits](docs/CERTIFICATE_SCHEMA.md#shared-formulas)
as the readers before opening either output. For larger formulas, omit
`.dag` to request expanded JSON, which can be much larger.
The original expanded JSON remains the default. Expected statements always
use the original formula syntax.

## Indexed types and set parameters

`#zfc_certify` accepts closed `Fin` bounds, including the empty-domain example
with `Fin 0`. Use `#zfc_family` for the [supported operation laws](docs/SPECIFICATION.md#6-bounded-families)
involving variable bounds. This command reads the Lean statement and builds
a new ZF proof using graphs, ordinal membership and equality substitution.
It does not translate arbitrary dependent proof terms.

```lean
import Lean2ZFC

def stepFin (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩
theorem stepVal (n : Nat) : (stepFin n).val = n := rfl
#zfc_family stepVal to "artifacts/step.dag.json" "artifacts/step.stmt.json"
```

For vectors, subtypes, lists, and quotient examples see
[Family.lean](Lean2ZFCTests/Family.lean). A separate ZFC command constructs a
selector graph for an arbitrary set of nonempty sets.

```sh
scripts/lean2zfc choice zfc artifacts/select.dag.json artifacts/select.stmt.json
python3 validator/zfc_check.py artifacts/select.dag.json --theory zfc --expect-statement artifacts/select.stmt.json
```

## Check the proof with Metamath

The [Metamath exporter](docs/METAMATH.md) reads first-order ZF and ZFC certificates only. It can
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

The core has `Empty`, `Unit`, `Bool`, `Nat`, closed `Fin`, simple functions, first-order logic,
equality, primitive recursion and induction. The front end supports a subset of
kernel proof terms for these constructs. It preserves actual universe arguments
when specializing helpers. An unsupported construction or exhausted budget gives
`UnsupportedFeature` or `ResourceLimitReached`. Neither diagnostic says anything
about provability in ZF. General dependent functions, internal universes, arbitrary
recursion and user-supplied axioms are outside this source fragment.

This is an independent community project with no affiliation with the Lean FRO.

---

## Incomplete Lean proofs

`#zfc_certify` and `#zfc_negative` reject `sorryAx` in the extracted dependency
closure. For an unfinished lemma H, make H an explicit hypothesis. The checked
result is then an implication with H still present. The family command instead
re-proves supported statements independently. It provides no evidence about the
completeness of the original Lean proof.

## Three-Layer Architecture for the simple core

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

## Three-Part Correctness Contract for the simple core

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

- **Lisa (2024 *Mechanized HOL Reasoning in Set Theory*; Mar 2026 *Are Dependent Types in Set Theory Feasible?*):** Develops types-as-sets, contextual lambda/value representations, ADTs, and top-level polymorphism in first-order set theory (2024), and extends this to dependent products, Tarski–Grothendieck universes, and proof-producing typechecking in Lisa's extended logic (2026; inductive types and recursive definitions are not discussed in the 2026 paper, which refers back to the 2024 HOL work). `lean2zfc` targets bare relational `ZF`/`ZFC` (zero Grothendieck universes), checks every output with a Lean-verified checker (with a global compiler-correctness proof as an optional later goal), and supports `Nat`, primitive recursion and closed `Fin` bounds.
- **`con-leche` (2026):** Verifies an external Lean declaration checker in Lean via a uniform semantic model assuming `ZF⁻ + an ω-chain of Grothendieck universes`. `lean2zfc` instead produces per-theorem object-level derivations in plain `ZF`/`ZFC`.
- **Carneiro (`hol2mm`, `MM0`, `ConZF`):** `hol2mm` translates OpenTheory/HOL proofs into `set.mm` ZFC; `ConZF` proves the consistency of first-order ZF from excluded middle as a hypothesis using two predicative universes without `Classical.choice`, `propext`, or `Quot.sound`—demonstrating why source axiom checklists alone cannot certify ZFC interpretability.
- **Bresolin & Mamino ([*Reflections on Trusting Lean*](https://arxiv.org/abs/2610.30433), Oct 2026):** Shows that a sentence of second-order arithmetic is provable in ZFC plus infinitely many strongly inaccessible cardinals if and only if its translation is inhabited in Lean's type theory. This is a provability equivalence for arithmetic sentences only; it produces no per-theorem certificates and does not identify which theorems need only `ZF`/`ZFC`, which is what `lean2zfc` aims to do for its supported fragment.

---

## Documentation

- **[LeanZF design idea](docs/LEANZF.md)** — A proposed Lean 4 dialect with set-indexed types and independently checked ZF or ZFC proofs.
- **[`docs/SPECIFICATION.md`](docs/SPECIFICATION.md)** — The v0 and natural-number specification covers `PureZFC` sequent-DAG calculus, `ZLeanCore` v0 syntax/typing/conversion rules, strengthened $\exists!$ relational invariants, `ChoicePolicy`, and Guarantee C snapshot contract.
- **[`docs/ROADMAP.md`](docs/ROADMAP.md)** — Execution order, go / no-go test, staged milestones (1–7, with dependent features split across 6a–6d), v0 showcase theorems, and mandatory negative rejection suite.

## Testing and layout

```sh
python3 tests/test_axioms.py
python3 tests/test_validator.py
scripts/lean2zfc list
scripts/lean2zfc emit myNot_myNot artifacts/not.cert.json artifacts/not.stmt.json
python3 scripts/measure_sharing.py artifacts/not.cert.json
```

The extended Lean core arithmetic benchmarks take about 15 seconds to generate.
The Metamath test needs the [local verifier and pinned database](docs/METAMATH.md)
and about 4.4 GB of memory.

```sh
mkdir -p artifacts/dag
~/.local/bin/leap lean scripts/arithmetic.lean
python3 scripts/measure_sharing.py artifacts/dag/*.dag.json
METAMATH=artifacts/mm/metamath SET_MM=artifacts/mm/set.mm ZFC_DAG=artifacts/dag python3 tests/test_metamath.py -v
```

The axiom test evaluates the Python validator's axioms in small finite structures
and needs only Python.

The cross-check suite uses Leap and Python for negative cases, mutation testing,
the closed set-theory lemmas, and both hand-written and named inputs. The
`scripts/lean2zfc` driver operates on the hand-written examples and library.
Use `#zfc_certify` for Lean declarations.

| Directory | Contents |
| --- | --- |
| [Source](Lean2ZFC/Source/) | Snapshot, structural reader, proof lowering, correspondence proof and command |
| [Logic.lean](Lean2ZFC/Logic.lean) | Propositional proof calculus, proof-producing checker and JSON replay |
| [ZLeanCore](Lean2ZFC/ZLeanCore/) | Syntax, typing, conversion and derivation checks |
| [Compile](Lean2ZFC/Compile/) | Relational translation, unfolding, compiler, per-run proof and hand-written examples |
| [ZF](Lean2ZFC/ZF/) and [Build](Lean2ZFC/Build/) | Set theory lemmas, proof extraction, schema replay and certificate builder |
| [PureZFC](Lean2ZFC/PureZFC/) | Sequent kernel, soundness theorem, relational predicates and JSON |
| [validator](validator/), [schema](schema/) | Independent checker, Metamath exporters and [certificate format](docs/CERTIFICATE_SCHEMA.md) |
| [Lean2ZFCTests](Lean2ZFCTests/), [tests](tests/), [scripts](scripts/) | Lean tests, cross-checks, driver and measurement tools |

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
