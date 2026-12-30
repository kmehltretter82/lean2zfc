# Staged Implementation Roadmap

The roadmap is structured to finish and verify one small, complete vertical slice (**Frozen v0**, Milestones 1–5) before introducing natural numbers, indexed families, or dependent functions.

---

## Frozen v0 Slice (Milestones 1–5)

### v0 Positive Showcase Targets (`policy = .zfOnly`)

1. **Boolean recursion & implicit conversion:**
   ```lean
   def myNot (b : Bool) : Bool :=
     match b with
     | false => true
     | true => false

   theorem myNot_myNot (b : Bool) : myNot (myNot b) = b := by
     cases b <;> rfl
   ```
   Exercises `Unit`-thunked match lowering (`Lean 4.36.0`), `cDelta`, `cBeta`, `cIotaFalse`/`cIotaTrue` conversion evidence, `boolInd`, and `eqSubst`.

2. **Empty-domain graph extensionality:**
   ```lean
   theorem empty_fn_ext (f g : Empty → Bool) : f = g := by
     funext x
     exact Empty.elim x
   ```
   Exercises $\llbracket \mathrm{Empty} \to \mathrm{Bool} \rrbracket = \{\emptyset\}$ and statement-preserving replacement of `funext` with `ZLeanCore.funext` in pure `ZF` (`policy = .zfOnly`, zero `Quot` machinery).

### Mandatory v0 Negative / Rejection Suite

Every milestone check must confirm that **all** of the following fail with the expected diagnostic:

1. **Escaped local hypothesis / invalid generalization:** A `ZFCCert` step reusing an undischarged hypothesis outside its scope or applying `allIntro` when index `0` occurs free in `hyps` $\implies$ rejected by both `checkZFC` and `zfc_check.py`.
2. **Invalid schema side-condition:** A Separation or Replacement step in which the witness set variable occurs free in the defining formula $\implies$ rejected by both `checkZFC` and `zfc_check.py`.
3. **Policy violation:** A certificate using `ax-choice` when checked under `ChoicePolicy.zfOnly` $\implies$ rejected by both `checkZFC` and `zfc_check.py`.
4. **Conclusion spoofing:** A valid `ZF` certificate for $\exists x,\; x = x$ paired with the `SourceSnapshot` for `myNot_myNot` $\implies$ rejected by `checkCorrespondence` / statement-match check.
5. **Unsupported source constructions:** Declarations relying on `propext`, `PSet : Type 1`, `Lean.ofReduceBool` (`native_decide`), or unbounded polymorphic recursion $g(n+1, A \times A)$ $\implies$ cleanly rejected by lowering with `UnsupportedFeature` or `ResourceLimitReached` (making no claim about ZFC provability).

---

## Milestone Table

| Milestone | Concrete Deliverable | Acceptance Criteria |
| :--- | :--- | :--- |
| **1. Freeze Specs & Serialized Schema** *(done)* | Initialize Lake package `Lean2ZFC`; define `PureZFC` sequent-DAG AST/checker (`ChoicePolicy`), frozen JSON certificate schema, and `ZLeanCore` v0 AST/checker | Compiles with zero `sorry`s; unit tests confirm rejection of escaped hypotheses, invalid schema side-conditions, and Choice under `.zfOnly` |
| **2. Target Proof Path (Guarantee A)** *(done)* | Proved `checkZFC_sound` against a Tarskian `Derivable` calculus; implemented the state-monad proof builder, relational `ZF` combinators ($\emptyset$, $1$, $2$, Kuratowski pairs, products, function graphs, and `Fn`), and standalone `validator/zfc_check.py` | Non-trivial relational `ZF` certificates accepted by both Lean `checkZFC` and `zfc_check.py`; negative tests 1–3 rejected by both with agreeing diagnostics. Full build and 10 cross-checker/model tests pass |
| **3. v0 Compiler Implementation** | Implement `DenotesType`, `DenotesVal`, `closeAllParams`, and `compile` for `ZLeanCore` v0 | Compiles `myNot_myNot` and `empty_fn_ext` to `zfc_check.py`-accepted `PureZF` certificates; report step counts and serialized formula sizes |
| **4. v0 Compiler Verification (Guarantee B)** | Prove all four relational invariants ($\exists!$ type, $\exists!$ value + membership, conversion equality, proposition truth) and `compile_sound` in Lean 4 | `compile_sound` checks in Lean 4 with **zero `sorry`s** and standard Lean kernel axioms only (`#print axioms compile_sound`) |
| **5. Source Snapshot & Lowering (Guarantee C)** | Implement canonical `SourceSnapshot` extractor, bounded `MetaM` specializer/lowerer (including `funext` replacement), verified `checkCorrespondence`, and `#zfc_certify` | End-to-end certification of named Lean `theorem` declarations; negative tests 4–5 (spoofing `True`, dropped premises, `PSet`, `ofReduceBool`, polymorphic recursion) all rejected |
| **6a. `Nat`, Recursion & Induction** | Extend `ZLeanCore`, `compile`, and `compile_sound` with `Nat` ($\omega$), primitive $\omega$-recursion, and Peano induction | Certify recursive `Nat.add` with its $\iota$-computation rules and an inductive proof of `∀ n : Nat, 0 + n = n` |
| **6b. Indexed Family `Fin`** | Add `Fin n` ($\{k \in \omega \mid k \in n\}$) with proved set existence and fiber membership rules | Certify `∀ f g : Fin 0 → Bool, f = g` end-to-end in `PureZF` |
| **6c. Dependent Functions & Transport** | Add `PiData (x : A) B(x)` and `castType` fiber-membership transport | Define `stepFin : (n : Nat) → Fin (n + 1)` (`n ↦ ⟨n, ...⟩`) and certify a concrete theorem (`∀ n : Nat, Fin.val (stepFin n) = n`, plus a `castType` transport theorem) |
| **6d. Fixed-Carrier Vectors** | Represent length-indexed vectors initially as `Fin n → Bool` / `Fin n → Nat` using existing graph-function infrastructure | Certify dependent vector-indexing theorems and measure certificate step/formula growth |
| **7. Modular Further Extensions** | Add individually with full `compile_sound` proofs + rejection tests: pre-nex external set parameters, `Subtype`, `List`, `Quotient`/`Quot`, and set-bounded `Choice` (`policy = .zfc`) | Zero `sorry`s per extension; `ChoicePolicy` accurately separates `ZF` from `ZFC` certificates |

---

## Optional Future Directions (Post-Milestone 7)

- **Certified Definitional Extensions / Formula Interning:** Add conservative defined symbols (with explicit domain guards/defaulting and proof-level definition elimination) or formula DAG interning if serialized formula sizes warrant compression.
- **Downstream `set.mm` / `iset.mm` Emitter:** Translate typed `ZLeanCore` / Layer 2 derivations into audited Metamath `set.mm` (excluding `ax-groth`) or constructive `iset.mm` certificates, isolating Metamath variable allocation and `$d` conditions to that backend.
