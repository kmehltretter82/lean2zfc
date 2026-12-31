# Technical Specification (v0 and natural numbers)

This document specifies the implemented v0 fragment, its natural-number extension (6a), and
the interface to named Lean declarations (5). The global correctness theorem (4) and
dependent extensions (6b–7) remain objectives.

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

`ChoicePolicy` governs the **entire** certificate (including all helper/library subderivations). Lean proves Guarantee A in [Sound.lean](../Lean2ZFC/PureZFC/Sound.lean).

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

### 2.3 Future Extensions (Milestones 6b–7)

- **Type-Directed Proof Erasure (when propositions enter value positions, e.g. `Subtype`):**
  Propositions `φ` have truth formula $\tau_{\text{prop}}(\varphi)$ and, when needed as a set carrier, $\llbracket \varphi \rrbracket_{\text{prop}} = \{z \in \{\emptyset\} \mid \tau_{\text{prop}}(\varphi)\}$. Proof terms erase in value positions to $\emptyset$. Proposition-valued `Forall A φ` and data-valued `PiData A B` remain distinct AST nodes.
- **Explicit Fiber Transport (`castType`, Milestone 6c):**
  For $h : n =_I m$ and $v : B(n)$, `castType B h v : B(m)` preserves the underlying value representation while obligating the compiler to emit an explicit equality-substitution proof of membership in the target fiber $B(m)$.

### 2.4 Natural numbers, recursion and induction (6a)

```text
CoreTy    A ::= … | nat
CoreTm    t ::= … | zero | succ t | natRec C z s n
TermConv  κ ::= … | cCongSucc κ | cCongNatRec C κz κs κn
                  | cIotaZero C z s | cIotaSucc C z s n
CoreDeriv d ::= … | natInd φ d0 dS t | boolNe
```

- `zero : nat` and `succ : nat → nat` are term constructors. In `natRec C z s n : C`,
  the result type is constant, `z : C`, `s : nat → C → C`, and `n : nat`.
- Congruence requires conversions at the corresponding argument types. With
  `R n := natRec C z s n`, the computation rules witness `R zero ≡ z` and
  `R (succ n) ≡ app (app s n) (R n)`.
- For `φ` in the context extended by a natural number, `natInd` checks
  `d0 : φ[zero]`, `dS : ∀ n : nat, φ[n] → φ[succ n]` and `t : nat`.
  It concludes `φ[t]`. The step retains the index binder for the induction hypothesis.
- `boolNe` proves `¬ (false = true)`. The core has no primitive successor
  injectivity or zero/successor disjointness rule.
- The core body for addition is `fun m n => natRec nat m (fun _ r => succ r) n`.
  Its two equations use delta, beta and iota conversions. Left identity uses induction.

---

## 3. Layer 2: Relational Interpretation & Strengthened Invariants

### 3.1 Canonical set encodings

[Rel.lean](../Lean2ZFC/PureZFC/Rel.lean) defines the first-order formulas.
Its `sat_*` theorems identify their meanings with the predicates in
[Lib.lean](../Lean2ZFC/ZF/Lib.lean). [Denote.lean](../Lean2ZFC/Compile/Denote.lean)
defines the translation of core syntax. The abbreviation `exs k [A, …, Z]` writes a
block of existential quantifiers and conjuncts as `¬∀x₁ … xₖ, A → … → Z → ⊥`.
With zero binders it just encodes conjunction in classical logic.

- `Empty` denotes ∅, `Unit` denotes {∅}, and `Bool` denotes {∅, {∅}}. The sole unit
  value and false both denote ∅. True denotes {∅}.
- `isOPair p a b` says the elements of p are exactly the subsets of {a,b} containing a.
  The theorem `sat_isOPair_kuratowski` identifies this with {{a}, {a,b}}.
  `isApp f a y` asserts that this pair of a and y belongs to f.
  `isIs f a y` adds uniqueness among all possible outputs.
- `isDom A f` says every member of f is a pair whose first component belongs to A.
  `isFun A B f` adds that every a in A has a y in B with `isIs f a y`.
  `Fn A B` denotes the set of exactly these graphs.
- A lambda denotes a graph satisfying `isDom` and, for every input in the domain,
  having a unique output satisfying the body's value formula. Application existentially
  binds the values of the function and argument and uses `isApp`. Boolean elimination
  binds the selector and both values, selecting the first when the selector is empty.
- `nat` denotes ω. A set is inductive when it contains ∅ and is closed under
  `n ↦ n ∪ {n}`. Membership in ω means membership in every inductive set.
  Zero denotes ∅ and successor uses this set operation.
- `isRecClosed z s R` requires the pair (∅, z) in R and closure from (n, v) to
  (succ n, s n v), with both applications expressed by graph membership.
  `isRec z s n y` requires (n, y) in every such R. No recursion axiom is added.
- Equality asserts that both terms have a common value. Quantifiers use membership
  guards. `closeAllParams` first closes over the contexts and expands the closed
  constant bodies in dependency order, then applies `Truth`.

### 3.2 Strengthened Compiler Invariants & Composed Contract (Guarantee B)

Let $\tau(\Gamma)$ assert that each context variable $x_i$ belongs to a set $Y_i$ satisfying $\operatorname{DenotesType}(\Gamma_{<i}, A_i, Y_i)$, and let $\tau(\Xi)$ conjoin the translations of active proof hypotheses.

A global proof would establish four relational invariants under `policy`.

1. **Type Existence & Uniqueness:**
   $$\tau(\Gamma) \vdash_{\text{policy}} \exists! Y,\; \operatorname{DenotesType}(\Gamma, A, Y)$$
2. **Value Existence, Uniqueness & Membership:**
   $$\tau(\Gamma) \vdash_{\text{policy}} \exists! y,\; \operatorname{DenotesVal}(\Gamma, t, y) \land \forall Y\,\bigl(\operatorname{DenotesType}(\Gamma, A, Y) \to y \in Y\bigr)$$
3. **Conversion Preservation:** For $\kappa : t_1 \equiv t_2 : A$,
   $$\tau(\Gamma) \vdash_{\text{policy}} \forall y_1\,\forall y_2\,\bigl((\operatorname{DenotesVal}(\Gamma, t_1, y_1) \land \operatorname{DenotesVal}(\Gamma, t_2, y_2)) \to y_1 = y_2\bigr)$$
4. **Proposition Preservation:** For $d : \varphi$,
   $$\tau(\Gamma) \land \tau(\Xi) \vdash_{\text{policy}} \tau_{\text{prop}}(\Gamma, \varphi)$$

Composed Guarantee B specification (deferred; see §3.3):

```lean
theorem compile_sound (policy : ChoicePolicy)
    (E : CoreEnv) (Γ : List CoreTy) (Ξ : List CoreProp) (d : CoreDeriv) (φ : CoreProp) :
    checkCoreEnv E = true →
    checkCore E Γ Ξ d φ = true →
    ∃ out, compile policy E Γ Ξ d φ = .ok out ∧
      checkZFC policy out.cert out.statement = true ∧
      out.statement = closeAllParams E Γ Ξ φ
```

`closeAllParams E Γ Ξ φ` universally closes **all** open parameters (external set parameters when present, all data variables in $\Gamma$ guarded by their relational type-membership formulas, and all hypotheses in $\Xi$), producing a closed `wfAt 0` sentence suitable for direct composition with `checkZFC_sound`.

### 3.3 Per-Run Acceptance Check (Status of Guarantee B)

Guarantee B is a **deferred** objective (Milestone 4; see [`ROADMAP.md`](ROADMAP.md)). Until it is proved, `compile` is untrusted, and each run is accepted only if all of the following hold:

1. `checkCoreEnv E = true` and `checkCore E Γ Ξ d φ = true`.
2. `stmt := closeAllParams E Γ Ξ φ` is computed from the core input, **never** read from the compiler's output or from the certificate file.
3. `checkZFC policy out.cert stmt = true`. The root rule (§1.2) then forces the certificate to prove exactly `stmt`.

The proved theorem `certify_sound` combines these checks with Guarantee A. An accepted run yields `Derivable (theoryOf policy) stmt` without any assumption about `compile`: a compiler bug can cause a rejection, but not a false acceptance. When `zfc_check.py` is used, the `statement` field of the certificate must likewise be compared with the serialized `stmt`, because the validator only checks that the certificate proves its *own* `statement`.

`closeAllParams`, and the `DenotesType` / `DenotesVal` / proposition translations it uses, determine what the certified sentence *means*. They must be reviewed by hand whether or not `compile_sound` is ever proved.

---

## 4. Lowering Policy & Source Correspondence (Guarantee C)

### 4.1 Specialization and bounded conversion reconstruction

[Snapshot.lean](../Lean2ZFC/Source/Snapshot.lean) reads a named kernel theorem from the
pinned Lean 4.36.0 environment. A `SourceSnapshot` records its kernel name, level
parameters, exact type and proof expressions, and a name-sorted transitive list of
definitions and inlineable helper theorems with their types, levels and bodies.
Extraction follows dependencies before reducing arguments. It stops at the proofs
of the explicit logical replacements in `proofRule`. Kernel constructors, recursors
and projections use their pinned meanings. Extraction rejects unsafe, opaque and
axiom dependencies, including the fresh axiom generated by `native_decide`.

The `MetaM` entry point `Source.lower` obtains this snapshot and runs a bounded pure
reader. The supported statements are closed. A polymorphic helper is instantiated
with the actual call-site levels. For example, `@id.{1} Nat n` specializes at level 1.
The reader tracks leading type arguments, separates data and hypothesis indices,
reduces administrative lets, matchers and projections, and preserves named
monomorphic data definitions. It projects the actual addition and numeral instances.
For the supported `Nat.brecOn` form, it opens both constructor branches and allows
only the immediate recursive result at the same extra parameters. Other access to
the history is rejected.

| Limit | Default | Scope |
| :--- | ---: | :--- |
| `maxSpecializations` | 128 | Distinct names, level lists and leading type arguments |
| `maxUnfoldDepth` | 64 | Nested definition expansion |
| `maxConvSteps` | 2,048 | Conversion search, also the upper bound for a single unary numeral |
| `maxDeclarations` | 1,024 | Referenced declarations during extraction |
| `maxNodes` | 50,000 | Reader and conversion work counter |

Term, proposition, proof and conversion traversals also use a depth bound of 512.
These limits apply to lowering. They do not bound certificate size or runtime of
the compiler. `UnsupportedFeature` and `ResourceLimitReached` describe the front
end's limits. Upper universes, proof dependencies such as `propext`,
`Lean.ofReduceBool` and generated native-decision axioms, and growing polymorphic
recursion are rejection cases.

[Lower.lean](../Lean2ZFC/Source/Lower.lean) reconstructs core proof terms.
[Conversion.lean](../Lean2ZFC/Source/Conversion.lean) supplies explicit `TermConv`
and `PropConv` evidence for implicit conversions. The core checker replays it.
The `funext` rule proves equality of set graphs from pointwise equality without
traversing the quotient-based proof of Lean's lemma.

### 4.2 Statement correspondence and trust boundary

[Read.lean](../Lean2ZFC/Source/Read.lean) specifies the structural reading of the
source theorem type and referenced mathematical definitions. Its output fixes the
ordered definition list and proposition before proof lowering. Proof reconstruction
cannot add to this environment. The pure checker in
[Correspondence.lean](../Lean2ZFC/Source/Correspondence.lean) repeats the reading
from the snapshot. `checkCorrespondence_sound` proves that acceptance implies
`Corresponds`, requiring the same name, exact ordered environment (including types
and bodies), empty external contexts, and equality of the entire core proposition.
All parameters and premises occur inside that proposition.

`#zfc_certify` uses `certifySource` under `zfOnly`. The theorem `certifySource_sound`
combines this result with `certify_sound`. For any accepted candidate, the output
statement is the closed translation of the snapshot reading and is derivable in
pure ZF. The result is relative to the extracted snapshot and the chosen structural
and relational readings. Extraction from the environment, the adequacy of these
readings as interpretations of Lean, file I/O and the independent Python checker
remain review boundaries. There is no general proof that every Lean proof lowers.

---

## Appendix A. Implementation Amendments

1. **Variable-context rules (`liftDepth`, `dropDepth`).** The spec's rules alone cannot instantiate a universal at depth 0, so even `∃x, x = x` is underivable. We add `liftDepth` (weaken by an unused variable) and `dropDepth` (remove an unused variable; sound because first-order domains are non-empty). Both are plain index-shift conditions on the sequent. See `docs/CERTIFICATE_SCHEMA.md`.
2. **Equality.** Equality is axiomatized by `eqRefl` and the Leibniz schema `eqSubst`. Atoms contain variables only, so this is complete for `{∈, =}`.
3. **Classical logic.** `exFalso` and `dne` (double-negation elimination) on top of `hyp/weaken/mp/impIntro/allIntro/allElim`. `weaken` checks inclusion. At equal depths, `mp` also permits weakening by checking that the hypotheses of each premise are a subset of the result’s hypotheses.
4. **Index layouts for schema instances.** Separation: `φ` in layout `z=0, B=1, A=2`, parameters `≥ 3`. Replacement: `ψ` in layout `x=0, y=1, A=2, B=3`, parameters `≥ 4`. The checker re-lays `ψ` out for the two places it occurs. Side conditions: `B` not free.
5. **Choice.** Disjoint-family form: every `F` of pairwise disjoint, non-empty sets has a selector `C` with `∃! z (z ∈ x ∧ z ∈ C)` for each `x ∈ F`.
6. **`ZLeanCore` proposition names.** `True/False/Not/And/Or/Imp/Iff/Forall/Exists/Eq` are spelled `top/bot/not/and/or/imp/iff/all/ex/eq` in Lean. `orElim`, `iffIntro` take implication premises (`φ→χ`, `ψ→χ`; `φ→ψ`, `ψ→φ`). `notIntro φ d` and `impIntro φ d` check `d` under the extra hypothesis `φ`. `existsElim d e` takes `e : ∀x:A, φ → ψ` with `x` not free in `ψ`.
7. **Environment.** `CoreEnv` is an ordered list; a declaration may only refer to earlier ones, and names are unique. The core checks take no `policy` argument. The target checker enforces the policy after unfolding all referenced core constants for translation.
8. **Hypothesis contexts.** `checkCore` requires every `ψ ∈ Ξ` to be well-formed in `Γ`, even if the derivation does not use it. Otherwise `closeAllParams` could produce an open or ill-typed statement, and `compile_sound` would be false as stated.
