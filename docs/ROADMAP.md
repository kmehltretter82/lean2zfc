# Staged Implementation Roadmap

The first stage now certifies named Lean declarations through `Nat` and checks each proof independently.

## Execution Order (revised 2026-12-31)

**Completed 1 → 2 → 3 → 6a → 5. The next step is a decision about 4, 6b–6d and 7.**

Milestone numbers are stable identifiers.

- A global proof would show that valid core inputs always compile successfully.
  Individual outputs already go through the checked path in
  [§3.3 of the specification](SPECIFICATION.md).
- Every v0 type is finite. Doing 6a before 5 made it possible to measure the cost
  of the first infinite type with hand-written core inputs.

### Milestones 3 and 6a measurements

The go/no-go test was an induction proof of `∀ n : Nat, 0 + n = n`. The **budget fixed
on 2026-12-31 before the first Nat run** was 10 million formula nodes, 250 MB of JSON,
30 seconds and 1 GB maximum resident memory in the standalone checker. The original
v0 measurements used to set it were 1.78 million nodes for `myNot_myNot` and 0.97 million
for `empty_fn_ext`.

The first attempt at `zero_add` failed at **68.6 million nodes and 1.4 GB**. Using
the lambda body once brought the count to 46.2 million. Shorter pair, graph and
application predicates brought it to 20.6 million. Opening conjuncts as separate
hypotheses reached 17.9 million. Combining existential binders and conjuncts in
`Formula.exs` and refactoring lambda lemmas brought it within the original budget.
These changes affect the actual target formulas. The checker axiom basis is unchanged.

The following results use the revised encoding and hand-written core inputs on an
8 GB Apple Silicon Mac. Both checkers accepted every proof under `zfOnly`.
The Python checker rejected the `zero_add` certificate against the `add_zero` statement.

| Core theorem | Steps | Formula nodes | JSON | Python wall time | Max RSS |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `myNot_myNot` | 3,245 | 0.66 M | 14 MB | 0.7 s | 50 MB |
| `empty_fn_ext` | 1,971 | 0.37 M | 8 MB | 0.4 s | 36 MB |
| `add_zero` | 6,106 | 4.98 M | 100 MB | 5.3 s | 222 MB |
| `add_succ` | 7,314 | 7.33 M | 148 MB | 10.2 s | 313 MB |
| `zero_add` | 8,219 | 9.24 M | 186 MB | 13.6 s | 391 MB |

### Milestone 5 results and decision point

`#zfc_certify` starts with named declarations in the pinned environment. The first
three below are in [Examples.lean](../Lean2ZFCTests/Examples.lean). The fourth is the
library theorem. The exported statements matched their hand-written core counterparts
byte for byte. The two induction proofs also produced identical certificate files.

| Source theorem | Steps | Formula nodes | JSON bytes | Leap | Python wall time | Max RSS |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `myNot_myNot` | 3,667 | 915,915 | 18,692,373 | 1.81 s | 1.37 s | 58 MB |
| `empty_fn_ext` | 1,971 | 373,964 | 7,766,418 | 0.37 s | 0.96 s | 36 MB |
| `zero_add` | 8,216 | 9,230,531 | 185,962,182 | 21.79 s | 13.19 s | 389 MB |
| `Nat.zero_add` | 8,216 | 9,230,531 | 185,962,182 | 20.00 s | 11.30 s | 389 MB |

Node counts include each conclusion and all hypotheses at every step. MB is decimal.
Leap times cover extraction through checked acceptance, excluding startup and writing
JSON. Python times and maximum resident sizes are individual runs of `/usr/bin/time -l`
with `--policy zfOnly --expect-statement`. Timing varies with machine load. The tactic
proof of the Boolean example transports equalities through the cases, which costs
more than the direct hand-written proof.

The [Lean rejection tests](../Lean2ZFCTests/Source.lean) cover a wrong certificate,
spoofed conclusions, a changed definition, extra context, a dropped premise and
unsupported sources. The [cross-check suite](../tests/test_validator.py) checks all
62 closed library lemmas. Both checkers agreed on 400 mutations, of which 154
remained valid. An axiom audit of `checkZFC_sound`, `certify_sound`,
`checkCorrespondence_sound` and `certifySource_sound` reported only `propext`,
`Classical.choice` and `Quot.sound`. These dependencies belong to the Lean proofs
about the checkers. All named certificates above passed the first-order ZF policy.

[measure_sharing.py](../scripts/measure_sharing.py) traversed the same sequent
roots after validation. The named Boolean example has 5,151 distinct subformulas
and the empty-domain example has 3,049. In the induction certificate the **9,230,531
occurrences use only 14,421 distinct subformulas**. The ratio of about 640 to 1
measures repetition in formulas. A file would also need references, rules and
context lists. The Python validator already shares formulas internally after parsing.

**Recommendation.** Pause language expansion and the global compiler proof for one
compression experiment. The named induction proof leaves only **769,469 nodes (7.7%)**
in the budget. Try sharing repeated formulas in a separate, versioned encoding. Keep
the existing expanded checker as an oracle and measure both expanded and unique nodes,
bytes, time and memory on these cases. Sharing can reduce bytes and allocation while
leaving the expanded node count unchanged. Investigate smaller derivations or
conservative definitions if the expanded count remains the obstacle. Then use
`Fin 0` as the next bounded experiment if extending the fragment is the priority.
Milestone 4 remains valuable for a general interpretation theorem. The per-run
guarantee already protects the current results. Stopping here preserves a working
ZF-only slice with independently checked exports.

---

## Frozen v0 Slice (Milestones 1–3 and 5; Milestone 4 deferred)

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
5. **Unsupported source constructions:** Declarations relying on `propext`, `PSet : Type 1`, `Lean.ofReduceBool` or the pinned version’s generated `native_decide` axiom, or unbounded polymorphic recursion $g(n+1, A \times A)$ $\implies$ cleanly rejected by lowering with `UnsupportedFeature` or `ResourceLimitReached` (making no claim about ZFC provability).

---

## Milestone Table

| Milestone | Concrete Deliverable | Acceptance Criteria |
| :--- | :--- | :--- |
| **1. Freeze Specs & Serialized Schema** *(done)* | Initialize Lake package `Lean2ZFC`; define `PureZFC` sequent-DAG AST/checker (`ChoicePolicy`), frozen JSON certificate schema, and `ZLeanCore` v0 AST/checker | Compiles with zero `sorry`s; unit tests confirm rejection of escaped hypotheses, invalid schema side-conditions, and Choice under `.zfOnly` |
| **2. Target Proof Path (Guarantee A)** *(done)* | Prove `checkZFC_sound` in Lean 4; implement & review standalone `validator/zfc_check.py`; build relational `ZF` combinators ($\emptyset$, $1$, $2$, Kuratowski pairs, function graphs) | Non-trivial relational `ZF` certificates accepted by both Lean `checkZFC` and `zfc_check.py`; negative tests 1–3 rejected by both |
| **3. v0 Compiler Implementation** *(done)* | Implement `DenotesType`, `DenotesVal`, `closeAllParams`, `compile`, and the per-run acceptance check (`SPECIFICATION.md` §3.3) for `ZLeanCore` v0 | Compiles `myNot_myNot` and `empty_fn_ext` to `PureZF` certificates accepted by `checkZFC` and `zfc_check.py` for exactly `closeAllParams E Γ Ξ φ`; a certificate for a different statement is rejected; report step counts and serialized formula sizes |
| **4. Compiler Verification (Guarantee B)** *(deferred, optional)* | Prove all four relational invariants ($\exists!$ type, $\exists!$ value + membership, conversion equality, proposition truth) and `compile_sound` in Lean 4, for v0 plus whichever extensions exist by then | `compile_sound` checks in Lean 4 with **zero `sorry`s** and standard Lean kernel axioms only (`#print axioms compile_sound`) |
| **5. Source Snapshot & Lowering (Guarantee C)** *(done)* | Implement canonical `SourceSnapshot` extractor, bounded `MetaM` specializer/lowerer for v0 and `Nat` (including `funext` replacement), verified `checkCorrespondence`, and `#zfc_certify` | End-to-end certification of named Lean `theorem` declarations; negative tests 4–5 (spoofing `True`, dropped premises, `PSet`, `ofReduceBool`, polymorphic recursion) all rejected |
| **6a. `Nat`, Recursion & Induction** *(done)* | Extend `ZLeanCore` and `compile` with `Nat` ($\omega$), primitive $\omega$-recursion, and Peano induction, starting from hand-written `ZLeanCore` input | Passes the go / no-go test above: certify recursive `Nat.add` with its $\iota$-computation rules and an inductive proof of `∀ n : Nat, 0 + n = n` |
| **6b. Indexed Family `Fin`** | Add `Fin n` ($\{k \in \omega \mid k \in n\}$) with proved set existence and fiber membership rules | Certify `∀ f g : Fin 0 → Bool, f = g` end-to-end in `PureZF` |
| **6c. Dependent Functions & Transport** | Add `PiData (x : A) B(x)` and `castType` fiber-membership transport | Define `stepFin : (n : Nat) → Fin (n + 1)` (`n ↦ ⟨n, ...⟩`) and certify a concrete theorem (`∀ n : Nat, Fin.val (stepFin n) = n`, plus a `castType` transport theorem) |
| **6d. Fixed-Carrier Vectors** | Represent length-indexed vectors initially as `Fin n → Bool` / `Fin n → Nat` using existing graph-function infrastructure | Certify dependent vector-indexing theorems and measure certificate step/formula growth |
| **7. Modular Further Extensions** | Add individually with rejection tests (and `compile_sound` proofs if Milestone 4 has been done): pre-nex external set parameters, `Subtype`, `List`, `Quotient`/`Quot`, and set-bounded `Choice` (`policy = .zfc`) | Zero `sorry`s per extension; `ChoicePolicy` accurately separates `ZF` from `ZFC` certificates |

---

## Metamath export (implemented)

The [two exporters](METAMATH.md) translate the checked Layer 3 certificate.
Standalone proofs use fixed logical and set-theoretic schemas. The library
exporter proves the same statement against a pinned `set.mm` and audits the
transitive dependencies. Both support ZF and opt-in ZFC. The three showcase
theorems passed independent verification without Choice. A separate ZFC test
exercises the Choice rule. The compressed Metamath proof for `Nat.zero_add`
takes about 2.4 MB. Producing the input still requires the expanded v0 JSON.

## Optional Future Directions

- **Certified Definitional Extensions / Formula Interning:** Add conservative defined symbols (with explicit domain guards/defaulting and proof-level definition elimination) or formula DAG interning if serialized formula sizes warrant compression.
- A direct Layer 2 exporter could reuse higher-level library results. A constructive `iset.mm` target would also need a suitable source calculus and translation.
