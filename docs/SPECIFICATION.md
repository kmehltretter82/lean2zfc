# Technical Specification (Frozen v0)

This document specifies the interfaces, calculi, and correctness obligations for the initial **`lean2zfc`** vertical slice (**v0**, Milestones 1–5) and the invariants governing later dependent extensions (Milestones 6a–7).

---

## 1. Layer 3: Relational `PureZFC` Sequent-DAG Kernel

### 1.1 Syntax (De Bruijn)

`PureZFC` is single-sorted classical first-order logic with equality over primitive binary predicates $\{\in, =\}$:

```text
VarIdx   i, j ::= 0 | 1 | 2 | ...              (De Bruijn index)
Formula  φ, ψ ::= mem i j                      (x_i ∈ x_j)
                | eq  i j                      (x_i = x_j)
                | bot                          (⊥)
                | imp φ ψ                      (φ → ψ)
                | all φ                        (∀ x, φ; binds index 0)
```

Standard connectives (`¬`, `∧`, `∨`, `↔`, `∃`, `∃!`, bounded quantifiers) are defined abbreviations in Layer 2 or expanded consistently into the core grammar above.

A formula `φ` satisfies `wfAt d φ` iff every free De Bruijn index in `φ` is strictly less than `d : Nat`.

### 1.2 Explicit Sequent Discipline & Proof Sharing

A certificate `ZFCCert` is an array of steps (`Array CertStep`), where step $k$ may reference only earlier step indices $j < k$. Each step carries an explicit sequent:

```text
Sequent := {
  depth : Nat,             -- number of enclosing free-variable binders
  hyps  : List Formula,    -- active local assumptions (all wfAt depth)
  concl : Formula          -- conclusion at this step (wfAt depth)
}
```

Scope and context invariants enforced by `checkZFC`:
1. **Well-formedness:** Every `ψ ∈ hyps` and `concl` satisfies `wfAt depth`.
2. **Hypothesis discipline:**
   - `hyp` introduces `φ ⊢ φ` when `wfAt depth φ`.
   - `mp` combines `(depth, hyps₁, φ → ψ)` and `(depth, hyps₂, φ)` only at matching `depth` (with explicit hypothesis list equality or checked weakening).
   - `impIntro` discharges `φ` from `hyps` at the same `depth`.
3. **Quantifier generalization (`allIntro`):** Transitions from `(depth + 1, hyps', φ)` to `(depth, hyps, all φ)` **if and only if** `hyps' = hyps.map (shift 0 1)` (ensuring De Bruijn index `0` is not free in any undischarged hypothesis).
4. **Root acceptance:** `checkZFC policy cert stmt = true` requires `wfAt 0 stmt`, a non-empty step array, and a final step equal to:
   ```text
   { depth := 0, hyps := [], concl := stmt }
   ```
   Escaped local hypotheses and open free variables are rejected at the root boundary.
5. **Proof sharing accounting:** Step-array indexing shares repeated subderivations. Formula size and substitution growth are *not* automatically shared by step indexing and are measured separately.

### 1.3 Axiom Basis & End-to-End `ChoicePolicy`

`ChoicePolicy` has two values:
- `ChoicePolicy.zfOnly` — admits classical first-order logic with equality plus **Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Regularity**, and the **Separation** and **Replacement** axiom schemas.
- `ChoicePolicy.zfc` — additionally admits the **Axiom of Choice** (formulated in disjoint-family $\{\in, =\}$ form so no ordered-pair encoding is presupposed in the axiom statement).

Schema side-conditions checked syntactically on De Bruijn indices:
- **Separation:** In $\forall A\,\exists B\,\forall z\,(z \in B \leftrightarrow (z \in A \land \varphi))$, the witness variable $B$ must **not** occur free in $\varphi$ (parameters above $A$ are universally closed or in `depth`).
- **Replacement:** In $\forall A\,\bigl((\forall x \in A\,\exists! y\,\psi) \to \exists B\,\forall y\,(y \in B \leftrightarrow \exists x \in A\,\psi)\bigr)$, the witness variable $B$ must **not** occur free in $\psi$.

`ChoicePolicy` governs the **entire** certificate (including all helper/library subderivations). Planned Guarantee A theorem in Lean 4:

```lean
theorem checkZFC_sound (policy : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) :
    checkZFC policy cert stmt = true →
    Derivable (theoryOf policy) stmt
```
where `theoryOf .zfOnly = PureZF` and `theoryOf .zfc = PureZFC`.

> **Boundary Note on `zfc_check.py`:** `checkZFC_sound` verifies the pure Lean checker `checkZFC` only. It does not formally verify `zfc_check.py`, JSON parsing, or serialization; `zfc_check.py` is an independently reviewed and tested implementation of the frozen JSON certificate format.
>
> **Boundary Note on `ZFSet`:** Evaluating formulas in Lean's `ZFSet` model neither proves first-order `ZF`/`ZFC` derivability nor validates statement correspondence, and is never used as a primary soundness guarantee.

---

## 2. Layer 1: `ZLeanCore` v0 Specification

Admitted source constructions are defined positively by their typing, conversion, and relational interpretation rules.

### 2.1 Four-Way Stratification of Types & Universes

1. **External Set Parameters (Deferred to Milestone 7):** Pre-nex top-level `Type 0` (`Sort 1`) parameters mapped to universally quantified first-order set variables—never to a single proper-class graph over all sets.
2. **Object Types (`CoreTy`):** Concrete expressions denoting genuine sets in context $\Gamma$.
3. **Admitted Set-Indexed Families (Milestones 6b–6d):** Expressions $x : A \vdash B(x) : \texttt{CoreTy}$ carrying an explicit first-order defining formula $\operatorname{DenotesType}((\Gamma, x:A), B(x), Y)$ with proved unique set existence $\forall x \in A\,\exists! Y$, enabling first-order Replacement.
4. **Excluded Internal Universes:** `Sort k` is never an object type; internal quantification over `Type`, type-valued choice, and `Type 1+` inductive types (`PSet`) are unrepresentable in `CoreTy`.

### 2.2 Frozen v0 Grammar

In v0, `Sort 1` value types/terms and `Sort 0` propositions/proofs are strictly stratified:

```text
CoreTy    A, B, C ::= Empty | Unit | Bool | Fn A B

CoreTm    t, u    ::= var idx
                    | emptyElim C t_empty
                    | unit
                    | bfalse | btrue
                    | lam A t                      -- binds var 0 : A
                    | app t u
                    | boolIf C t_false t_true t_b  -- non-dependent Sort 1 eliminator
                    | const c

CoreProp  φ, ψ    ::= True | False
                    | Not φ | And φ ψ | Or φ ψ | Imp φ ψ | Iff φ ψ
                    | Forall A φ | Exists A φ      -- binds var 0 : A
                    | Eq A t₁ t₂

TermConv  κ       ::= cRefl t | cSymm κ | cTrans κ₁ κ₂
                    | cCongEmptyElim C κ
                    | cCongLam A κ | cCongApp κ₁ κ₂
                    | cCongBoolIf C κ₀ κ₁ κ_b
                    | cBeta A t u                  -- (lam A t) u ≡ t[u/0]
                    | cIotaFalse C t₀ t₁           -- boolIf C t₀ t₁ bfalse ≡ t₀
                    | cIotaTrue  C t₀ t₁           -- boolIf C t₀ t₁ btrue  ≡ t₁
                    | cDelta c                     -- const c ≡ body(c)

PropConv  K       ::= fcRefl φ | fcSymm K | fcTrans K₁ K₂
                    | fcCongNot K | fcCongBin op K₁ K₂
                    | fcCongQuant q A K
                    | fcCongEq A κ₁ κ₂

CoreDeriv d, e    ::= hyp h
                    | trueIntro | falseElim φ d
                    | andIntro d e | andElimL d | andElimR d
                    | orIntroL ψ d | orIntroR φ e | orElim d e₁ e₂
                    | impIntro φ d | impElim d e
                    | iffIntro d₁ d₂ | iffElimL d e | iffElimR d e
                    | notIntro φ d | notElim d e
                    | forallIntro A d | forallElim d t
                    | existsIntro A φ t d | existsElim d e
                    | em φ
                    | emptyInd φ t_empty
                    | boolInd φ d_false d_true t_b
                    | eqRefl A t
                    | eqSubst A t₁ t₂ φ d_eq d_lhs
                    | funext A B f g d_ptwise      -- certified set-graph extensionality
                    | conv K d
                    | thmRef name
```

### 2.3 Future Extensions (Specified Separately in Milestones 6a–7)

- **Type-Directed Proof Erasure (when propositions enter value positions, e.g. `Subtype`):**
  Propositions `φ` have truth formula $\tau_{\text{prop}}(\varphi)$ and, when needed as a set carrier, $\llbracket \varphi \rrbracket_{\text{prop}} = \{z \in \{\emptyset\} \mid \tau_{\text{prop}}(\varphi)\}$. Proof terms erase in value positions to $\emptyset$. Proposition-valued `Forall A φ` and data-valued `PiData A B` remain distinct AST nodes.
- **Explicit Fiber Transport (`castType`, Milestone 6c):**
  For $h : n =_I m$ and $v : B(n)$, `castType B h v : B(m)` preserves the underlying value representation while obligating the compiler to emit an explicit equality-substitution proof of membership in the target fiber $B(m)$.

---

## 3. Layer 2: Relational Interpretation & Strengthened Invariants

### 3.1 Canonical Set Encodings (v0)

- `Empty` $\mapsto \emptyset$ ($\forall z,\; z \notin Y$)
- `Unit` $\mapsto \{\emptyset\}$ ($1$)
- `Bool` $\mapsto \{\emptyset, \{\emptyset\}\}$ ($2$), with `bfalse` $\mapsto \emptyset$ and `btrue` $\mapsto \{\emptyset\}$
- Kuratowski ordered pair: $\langle x, y \rangle = \{\{x\}, \{x, y\}\}$
- `Fn A B` $\mapsto \{f \in \mathcal{P}(A \times B) \mid \forall x \in A\,\exists! y,\; y \in B \land \langle x, y \rangle \in f\}$
- `lam A t` $\mapsto \{p \in A \times B \mid \exists x \in A\,\exists y \in B,\; p = \langle x, y \rangle \land \operatorname{DenotesVal}((\Gamma, x:A), t, y)\}$
- `app f a`: relational application $\operatorname{App}(f, a, y) \equiv \langle a, y \rangle \in f$ (justified under $f \in B^A \land a \in A$)

### 3.2 Strengthened Compiler Invariants & Composed Contract (Guarantee B)

Let $\tau(\Gamma)$ assert that each context variable $x_i$ belongs to a set $Y_i$ satisfying $\operatorname{DenotesType}(\Gamma_{<i}, A_i, Y_i)$, and let $\tau(\Xi)$ conjoin the translations of active proof hypotheses.

The compiler's mutual induction proves four relational invariants under `policy`:

1. **Type Existence & Uniqueness:**
   $$\tau(\Gamma) \vdash_{\text{policy}} \exists! Y,\; \operatorname{DenotesType}(\Gamma, A, Y)$$
2. **Value Existence, Uniqueness & Membership:**
   $$\tau(\Gamma) \vdash_{\text{policy}} \exists! y,\; \operatorname{DenotesVal}(\Gamma, t, y) \land \forall Y\,\bigl(\operatorname{DenotesType}(\Gamma, A, Y) \to y \in Y\bigr)$$
3. **Conversion Preservation:** For $\kappa : t_1 \equiv t_2 : A$,
   $$\tau(\Gamma) \vdash_{\text{policy}} \forall y_1\,\forall y_2\,\bigl((\operatorname{DenotesVal}(\Gamma, t_1, y_1) \land \operatorname{DenotesVal}(\Gamma, t_2, y_2)) \to y_1 = y_2\bigr)$$
4. **Proposition Preservation:** For $d : \varphi$,
   $$\tau(\Gamma) \land \tau(\Xi) \vdash_{\text{policy}} \tau_{\text{prop}}(\Gamma, \varphi)$$

Composed Guarantee B specification:

```lean
theorem compile_sound (policy : ChoicePolicy)
    (E : CoreEnv) (Γ : TypeCtx) (Ξ : HypCtx) (d : CoreDeriv) (φ : CoreProp) :
    checkCoreEnv policy E = true →
    checkCore policy E Γ Ξ d φ = true →
    let out := compile policy E Γ Ξ d φ
    checkZFC policy out.cert out.statement = true ∧
    out.statement = closeAllParams E Γ Ξ φ
```

`closeAllParams E Γ Ξ φ` universally closes **all** open parameters (external set parameters when present, all data variables in $\Gamma$ guarded by their relational type-membership formulas, and all hypotheses in $\Xi$), producing a closed `wfAt 0` sentence suitable for direct composition with `checkZFC_sound`.

---

## 4. Lowering Policy & Source Correspondence (Guarantee C)

### 4.1 Specialization & Bounded Conversion Reconstruction

1. **Preserve actual universe instantiations:** Polymorphic constants `@c.{u₁, …, uₖ}` are instantiated at the exact levels `u₁, …, uₖ` occurring at each call site (`@id.{1} Nat n` stays at `Sort 1`; universe levels are never blindly replaced by `0`).
2. **Resource bounds:** Specialization and unfolding enforce explicit depth and instance budgets (`maxSpecializations`, `maxUnfoldDepth`, `maxConvSteps`) so polymorphic recursion such as $g(n+1, A, x) = g(n, A \times A, (x, x))$ terminates cleanly with `ResourceLimitReached`.
3. **Proof-producing conversion:** Lowering reconstructs explicit `TermConv` / `PropConv` derivations rather than treating `Meta.isDefEq` as an unverified oracle.

### 4.2 Canonical Source Snapshot & Statement Correspondence

- **Trusted Extraction Boundary:** A small, auditable snapshotter reads the pinned `Lean.Environment` (`Lean 4.36.0`) to extract `SourceSnapshot`—recording the target declaration's exact name, universe parameters, kernel `Expr` type, and transitive referenced definitions.
- **Verified Correspondence Checker (`checkCorrespondence`):** Validates a pure relation `Corresponds snapshot (E, Γ, Ξ, φ)` ensuring the `ZLeanCore` statement and referenced mathematical definitions match `snapshot` structurally.
- **Statement-Preserving Replacements:** Guarantee C requires exact correspondence of the *theorem statement* (and definitions appearing in the statement), while permitting internal proof steps such as `funext` to map to `ZLeanCore.funext` (which compiles to a direct `ZF` proof of graph extensionality rather than replaying Lean's `Quot`-based proof of `funext`).

---

## Appendix A. Implementation Amendments (Milestones 1–2)

Details fixed while implementing the Milestone 1 checker and Milestone 2 proof path. They refine, and do not weaken, the frozen v0 spec.

1. **Variable-context rules (`liftDepth`, `dropDepth`).** The spec's rules alone cannot instantiate a universal at depth 0, so even `∃x, x = x` is underivable. We add `liftDepth` (weaken by an unused variable) and `dropDepth` (remove an unused variable; sound because first-order domains are non-empty). Both are plain index-shift conditions on the sequent. See `docs/CERTIFICATE_SCHEMA.md`.
2. **Equality.** Equality is axiomatized by `eqRefl` and the Leibniz schema `eqSubst`. Atoms contain variables only, so this is complete for `{∈, =}`.
3. **Classical logic.** `exFalso` and `dne` (double-negation elimination) on top of `hyp/weaken/mp/impIntro/allIntro/allElim`. `weaken` is a checked subset relation; `mp` requires identical hypothesis lists.
4. **Index layouts for schema instances.** Separation: `φ` in layout `z=0, B=1, A=2`, parameters `≥ 3`. Replacement: `ψ` in layout `x=0, y=1, A=2, B=3`, parameters `≥ 4`. The checker re-lays `ψ` out for the two places it occurs. Side conditions: `B` not free.
5. **Choice.** Disjoint-family form: every `F` of pairwise disjoint, non-empty sets has a selector `C` with `∃! z (z ∈ x ∧ z ∈ C)` for each `x ∈ F`.
6. **`ZLeanCore` proposition names.** `True/False/Not/And/Or/Imp/Iff/Forall/Exists/Eq` are spelled `top/bot/not/and/or/imp/iff/all/ex/eq` in Lean. `orElim`, `iffIntro` take implication premises (`φ→χ`, `ψ→χ`; `φ→ψ`, `ψ→φ`). `notIntro φ d` and `impIntro φ d` check `d` under the extra hypothesis `φ`. `existsElim d e` takes `e : ∀x:A, φ → ψ` with `x` not free in `ψ`.
7. **Environment.** `CoreEnv` is an ordered list; a declaration may only refer to earlier ones, and names are unique.
8. **Tarskian semantics and derivability.** `Structure.eval` uses environments `ρ : Nat → M`; a universal quantifier conses a value onto `ρ`, `shift 0 1` is evaluated after removing that head, and `inst φ v` is evaluated in `cons (ρ v) ρ`. `Derivable (theoryOf policy)` mirrors every certificate rule. Its sanity theorem assumes `Nonempty M` and a model of all axioms admitted by the theory; this non-emptiness is used precisely by `dropDepth`. `checkZFC_sound` is proved by induction over the prefix of accepted steps and the root check. `#print axioms checkZFC_sound` reports only `propext`, `Classical.choice`, and `Quot.sound`.
9. **Builder contexts.** The state-monad builder emits explicit sequents but remains subordinate to `checkZFC`. Before `mp`, it aligns both premise hypothesis lists to `h₁ ++ h₂.filter (fun φ => !h₁.contains φ)`, inserting `weaken` steps as needed. Derived equality transport uses `eqSubst`; the other logical combinators expand only the five-constructor connectives already fixed above.
10. **Relational set statements.** No constants are added to the formula grammar. `charAt k Q` says that the set at external index `k` has members satisfying `Q`; closed Unit/Bool/Kuratowski statements use explicit empty, singleton, and pair predicates. Products are constructed by Separation on `P(P(⋃{A,B}))`, with auxiliary witnesses eliminated before the root. Graphs use Separation on the product and `Fn A B` uses Separation on its powerset. The Separation formula describes the candidate element `z`, not the new witness `B`, so the side condition remains valid.
11. **Schema instantiation indices.** Instantiating the outer universal of a schema lowers its parameter indices with `inst`. Builders must therefore lay out schema parameters one index higher before that instantiation. This convention is required by the existing `inst` rule and does not change the certificate format.
12. **Certificate measurements.** `formulaSize` counts AST nodes and `certificateStats` reports step count, statement JSON bytes, maximum step-formula nodes, and complete certificate JSON bytes. Expanded connectives cause substantial growth (the largest Milestone 2 document is about 19.5 MB), so later milestones must measure before optimizing.
13. **Independent validation and axiom checks.** `validator/zfc_check.py` implements the schema directly and returns structured diagnostics. Lean-generated golden files and mutated vectors are checked by both implementations, including failing step indices. Extensionality, Empty, Pairing, Union, Powerset, and Separation are exercised by derived combinators; identity Replacement and Choice are evaluated in a 16-element hereditarily finite model, Regularity is checked in the same model, and Infinity has accepted empty-witness and successor-closure consequences. `Parse.lean` and `Vector.lean` are cross-checking utilities only; they do not enlarge the proved soundness boundary. The serialized format and JSON schema are unchanged.
