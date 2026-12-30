# lean2zfc

> **Status:** Specification & roadmap frozen. **Milestone 1 implemented** (`PureZFC` checker, `ZLeanCore` v0 checker, JSON schema, unit tests); `checkZFC_sound` and `compile_sound` are still unproved. Global compiler-correctness, target-checker soundness, and correspondence theorems described below are **planned verification objectives**, not yet proved in code.

**`lean2zfc`** is a planned, formally verified compiler from a positively specified dependent fragment of Lean 4 (`ZLeanCore`) into independently checkable derivations in bare first-order **ZF / ZFC** set theory (`PureZFC`, over primitive $\{\in, =\}$, with zero Grothendieck universes or inaccessible cardinals).

---

## Project Goals

- **Explicit first-order ZF/ZFC certificates:** For each supported Lean declaration, emit a self-contained sequent-DAG proof over $\{\in, =\}$ tracking whether the Axiom of Choice was used (`ZF` vs. `ZFC`).
- **Lean-verified compilation (Objective):** Prove in Lean 4 that any well-typed `ZLeanCore` derivation compiles to a target certificate accepted by a formally verified `PureZFC` checker for the exact closed relational translation of the core statement.
- **Checked source correspondence (Objective):** Validate via a small pure correspondence checker (`checkCorrespondence`) that the compiled `ZLeanCore` environment and statement match a canonical snapshot extracted from the source `Lean.Environment`.
- **Independent validation:** Provide a separate, standalone validator (`zfc_check.py`) checking the frozen serialized certificate format outside Lean.

### Non-Goals & Scope Discipline

- **No heuristic foundational claims:** Failure to compile a Lean declaration means *only* that its statement or proof uses a construction outside `ZLeanCore` or exceeds lowering resource bounds—never that the theorem requires large cardinals.
- **Specialization is preprocessing, not certification:** Call-site specialization (preserving actual universe levels) only simplifies inputs; the ZF/ZFC guarantee comes strictly from the verified target derivation.
- **Independent community project:** `lean2zfc` is an independent research and engineering project interoperating with Lean 4 and is not affiliated with or endorsed by the Lean FRO.

---

## Three-Layer Architecture

Rather than adding function symbols or description primitives to the first-order certificate kernel, `lean2zfc` separates three layers:

```text
┌──────────────────────────────────────────────────────────────────────────┐
│ Layer 1: ZLeanCore (Typed Construction Language)                         │
│   Empty, Unit, Bool, Eq, Graph Functions (lam / app / funext), boolIf,   │
│   explicit conversions (β, ι, δ), and staged extensions (Nat, Fin, Pi)   │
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

1. **Why ZFC set graphs for dependent types?** In ZFC, $\emptyset$ is an ordinary set and functions are graphs with exact domains. Empty-domain types such as $\mathrm{Fin}\ 0 \to \mathrm{Bool}$ have interpretation $\{\emptyset\}$, so any two inhabitants are equal by ordinary set extensionality without Partial Equivalence Relations (PERs).
2. **Why pure relational `PureZFC` at Layer 3?** Emitting certificates directly over $\{\in, =\}$ avoids putting definition-environment totality checks, proof-level definition elimination, or Metamath `$d` dummy-variable allocation inside the verified kernel and global compiler proofs.

---

## Three-Part Correctness Contract

| Guarantee | Target Artifact / Theorem | What It Establishes |
| :--- | :--- | :--- |
| **A. Target Checker Soundness** | `checkZFC_sound` (Lean 4) + reviewed `zfc_check.py` | Any certificate accepted under `policy ∈ {zfOnly, zfc}` with root sequent `(depth = 0, hyps = [], concl = stmt)` is derivable in `PureZF` (resp. `PureZFC`). *(Lean's proof covers `checkZFC`; `zfc_check.py` is an independently tested implementation of the same spec.)* |
| **B. Core Compiler Soundness** | `compile_sound` (Lean 4) | Every valid `ZLeanCore` derivation compiles under `policy` to a `ZFCCert` accepted by `checkZFC` whose target formula equals `closeAllParams E Γ Ξ φ` (closing all open set, data, and hypothesis parameters). |
| **C. Source Correspondence** | Canonical `SourceSnapshot` + `checkCorrespondence` | Binds the compiled `ZLeanCore` statement and definitions to a canonical snapshot from the pinned `Lean.Environment`, permitting audited statement-preserving replacements (such as set-graph `funext`) without spoofing conclusions or dropping premises. |

---

## Relationship to Prior Work

- **Lisa (2024 *Mechanized HOL Reasoning in Set Theory*; Mar 2026 *Are Dependent Types in Set Theory Feasible?*):** Develops types-as-sets, contextual lambda/value representations, ADTs, and top-level polymorphism in first-order set theory (2024), and extends this to dependent products, Tarski–Grothendieck universes, and proof-producing typechecking in Lisa's extended logic (2026; inductive types and recursive definitions are not discussed in the 2026 paper, which refers back to the 2024 HOL work). `lean2zfc` targets bare relational `ZF`/`ZFC` (zero Grothendieck universes), aims for a global compiler-correctness proof in Lean 4, and extends incrementally to `Nat`, `Fin`, and primitive recursion.
- **`con-leche` (2026):** Verifies an external Lean declaration checker in Lean via a uniform semantic model assuming `ZF⁻ + an ω-chain of Grothendieck universes`. `lean2zfc` instead produces per-theorem object-level derivations in plain `ZF`/`ZFC`.
- **Carneiro (`hol2mm`, `MM0`, `ConZF`):** `hol2mm` translates OpenTheory/HOL proofs into `set.mm` ZFC; `ConZF` proves the consistency of first-order ZF from excluded middle as a hypothesis using two predicative universes without `Classical.choice`, `propext`, or `Quot.sound`—demonstrating why source axiom checklists alone cannot certify ZFC interpretability.

---

## Documentation

- **[`docs/SPECIFICATION.md`](docs/SPECIFICATION.md)** — Complete Frozen v0 technical specification: `PureZFC` sequent-DAG calculus, `ZLeanCore` v0 syntax/typing/conversion rules, strengthened $\exists!$ relational invariants, `ChoicePolicy`, and Guarantee C snapshot contract.
- **[`docs/ROADMAP.md`](docs/ROADMAP.md)** — Staged milestones (Milestones 1–7, with dependent features split across 6a–6d), v0 showcase theorems, and mandatory negative rejection suite.

## Building & Testing

```bash
lake build        # Lean 4.36.0 (see lean-toolchain); tests are `#guard`s and run during the build
```

Layout: `Lean2ZFC/PureZFC/` (syntax, axioms, certificates, `checkZFC`, JSON), `Lean2ZFC/ZLeanCore/` (v0 syntax and checker), `Lean2ZFCTests/` (positive and negative suites), `schema/` and [`docs/CERTIFICATE_SCHEMA.md`](docs/CERTIFICATE_SCHEMA.md) (frozen certificate format).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
