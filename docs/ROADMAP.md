# Staged Implementation Roadmap

The first stage now certifies named Lean declarations through `Nat` and checks each proof independently.

## Execution Order (revised 2027-01-01)

**Completed 1 → 2 → 3 → 6a → 5 → 8 and the bounded slices of 6b–6d and 7.**

Milestone numbers are stable identifiers. [Milestone 8](#milestone-8)
works independently of the set-theory compiler. Milestone 4 remains optional.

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

**Original recommendation after Milestone 5.** Pause language expansion and the global compiler proof for one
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

## Shared certificate results

The builder interns repeated formulas as it constructs sequents. The optional
[shared JSON format](CERTIFICATE_SCHEMA.md#shared-formulas) numbers formulas
in child-before-parent order and preserves every proof step. The expected
statement is a separate expanded formula. Both transports feed the same
calculus. Use [the arithmetic driver](../scripts/arithmetic.lean) for the
larger examples, outside the normal build.

| Named theorem | Expanded nodes | Distinct sequent subformulas | Shared bytes |
| --- | ---: | ---: | ---: |
| `Nat.zero_add` | 9,230,531 | 14,421 | 952,426 |
| `Nat.add_assoc` | 27,141,910 | 20,511 | 1,489,413 |
| `Nat.add_comm` | 42,635,620 | 24,797 | 2,378,109 |
| `Nat.mul_zero` | 15,825,745 | 15,631 | 985,503 |
| `Nat.mul_succ` | 32,880,143 | 20,663 | 1,399,605 |
| `Nat.mul_comm` | 330,960,909 | 73,150 | 7,794,642 |

On the same machine, one Python check of the shared `Nat.zero_add` certificate
against the original statement took 0.14 s and 34,865,152 bytes maximum RSS.
The shared and expanded documents decoded to exactly the same statement,
policy, rules and sequents. The shared file is 195 times smaller. The original 10 million
expanded-node budget is unchanged. The table counts only subformulas of
sequents, whereas the serialized pool also includes rule arguments.

## Current Lean core experiments

The command now separates propositional logic from the set-theory policy.
Minimal, intuitionistic and classical proofs with no set axioms use the
[direct natural deduction checker](../Lean2ZFC/Logic.lean). Classical ZF and
ZFC retain the first-order checker and the two Metamath exporters. The
boundary tests exercise contradiction, explosion, excluded middle and Choice.

The separate [IZF prototype](IZF.md) checks first-order intuitionistic proofs
with or without set axioms. It includes a conditional soundness proof for
Kripke semantics with persistent, world-dependent equality and four
hand-written IZF proofs. An optional
[`izf with brouwer`](IZF.md#izf-with-brouwer) target checks a fifth proof using
weak continuity for numbers. Next, check set encodings of empty and unit
types, then connect a small source language to the checker.
The existing classical compiler and its data encoding remain unchanged.

The arithmetic reader now handles multiplication instances, induction with
fixed parameters and equality transport via `congrArg`. The table records
in-memory ZF checks in Leap, without writing the expanded JSON.

| Source theorem | Steps | Formula nodes | Leap |
| --- | ---: | ---: | ---: |
| `Nat.add_assoc` | 12,722 | 27,141,910 | 12.37 s |
| `Nat.add_comm` | 21,096 | 42,635,620 | 19.39 s |
| `Nat.mul_zero` | 8,352 | 15,825,745 | 7.75 s |
| `Nat.mul_succ` | 11,855 | 32,880,143 | 13.82 s |

All four exceed the original induction example's node budget. The first
`Nat.mul_comm` run was interrupted under memory pressure. With sharing and
specialization of quantified equalities at compound arguments, the new run
finished in 270.81 s for 67,352 checked steps. Python checked all six shared
files against the separately written goals. These runs certify the named
theorems. They do not establish that the general compiler always succeeds.

**Recommendation.** Keep the compact transport and the expanded cost metric.
The time to build `Nat.mul_comm` made reducing repeated conversion and
substitution work a higher priority than adding more arithmetic examples.
The next section has the result.

### Faster construction and checking

Hashing, comparing and renaming used to walk through expanded formulas. Each formula
node now stores its hash, its size and a bound on its free variables, and the builder
renames every shared subformula only once. All six certificates are byte-identical to
the earlier ones. Times are in milliseconds on the same machine, in Leap's interpreter.

| Source theorem | Build | Lean check | Shared encoding |
| --- | ---: | ---: | ---: |
| `Nat.zero_add` | 6,424 → 464 | 547 → 49 | 1,107 → 82 |
| `Nat.add_assoc` | 18,898 → 806 | 1,580 → 84 | 2,893 → 139 |
| `Nat.add_comm` | 28,828 → 1,537 | 2,491 → 142 | 4,672 → 208 |

The complete `#zfc_certify` run for `Nat.mul_comm` went from 270.81 s to 6.98 s.
Generating all six files takes 14 s. The expanded node counts are unchanged, as is
the original budget.

---

## Milestone 8

### Gödel–Gentzen negative translation (implemented)

[Negative.lean](../Lean2ZFC/Negative.lean) implements the translation for
the [propositional calculus](../Lean2ZFC/Logic.lean). The four acceptance
checks below run in the [Lean tests](../Lean2ZFCTests/Negative.lean) and
[Python suite](../tests/test_validator.py).
Given a checked classical derivation of `Γ ⊢ A`, generate a certificate for
`N(Γ) ⊢ N(A)`, translating each assumption as well as the conclusion. Make this
an explicit operation. Keep the original statement alongside the translated
one so callers can distinguish direct proofs from translated proofs.

1. Implement [Gentzen’s recursive translation](https://plato.stanford.edu/entries/logic-intuitionistic/).
   Map each atom `P` to `¬¬P`, preserve `⊤` and `⊥`, and translate both sides
   of `∧` and `→` recursively. Map `A ∨ B` to `¬(¬N(A) ∧ ¬N(B))`.
2. Translate proof terms. Prove stability `¬¬N(A) → N(A)` and preservation of
   derivability in Lean. Target minimal logic first and replay the resulting
   proof under both minimal and intuitionistic rules, without set axioms.
3. Test Peirce’s law `((P → Q) → P) → P`, excluded middle and explosion.
   For explosion the expected translation is `⊥ → ¬¬P`. The
   [countermodel](../Lean2ZFCTests/Minimal.lean) rules out the shortcut
   `¬¬(⊥ → P)` in minimal logic. Include an open derivation to test the
   translation of hypotheses.
4. Have Lean and Python check each closed certificate against the independently
   computed translated statement. Reject a changed goal, an untranslated
   classical rule and any use of explosion in the minimal output.

Extend the translation to quantifiers once the constructive checker supports
first-order logic. Translating mathematical theories also requires justifying
their translated axioms. To recover the original claim `A` in the target
logic, require a separate checked proof of `N(A) → A`.

---

## Bounded family results (6b–7)

Closed `Fin` types go through the full snapshot path. The other named examples
use [the family reader](../Lean2ZFC/Source/Family.lean), which reads the typed
operation and reconstructs its set proof. See [the scope of each operation](SPECIFICATION.md#6-bounded-families).
Lean and Python both checked the following examples.

| Operation | Steps | Expanded nodes | v0 bytes |
| --- | ---: | ---: | ---: |
| `Fin 0 → Bool` extensionality | 1,979 | 376,717 | 7,819,172 |
| `Fin 3` reflexivity | 730 | 59,376 | 1,271,576 |
| `stepFin` projection and graph | 1,505 | 169,896 | 3,593,137 |
| `Fin.cast` projection | 44 | 943 | 26,442 |
| `Vector.ofFn` indexing over Nat | 26 | 7,624 | 161,938 |
| `Vector.replicate` indexing over Bool | 1,348 | 160,019 | 3,362,167 |
| Vector over an external set | 28 | 8,284 | 174,620 |
| Subtype projection | 33 | 1,684 | 41,044 |
| Length of `List.ofFn` | 381 | 25,184 | 551,869 |
| `Quot` soundness | 175 | 35,067 | 742,556 |
| `Quotient` soundness | 178 | 38,729 | 824,363 |

The additional ZFC example constructs a bounded selector in 1,934 steps,
with 280,445 expanded nodes. Both checkers reject it under ZF. The family
tests also cover missing premises, malformed scopes and an incorrect index.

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
| **6b. Indexed Family `Fin`** *(bounded slice done)* | Add `Fin n` ($\{k \in \omega \mid k \in n\}$) with proved set existence and fiber membership rules | Certify `∀ f g : Fin 0 → Bool, f = g` end-to-end in `PureZF` |
| **6c. Dependent Functions & Transport** *(bounded slice done)* | Add `PiData (x : A) B(x)` and `castType` fiber-membership transport | Define `stepFin : (n : Nat) → Fin (n + 1)` (`n ↦ ⟨n, ...⟩`) and certify a concrete theorem (`∀ n : Nat, Fin.val (stepFin n) = n`, plus a `castType` transport theorem) |
| **6d. Fixed-Carrier Vectors** *(bounded slice done)* | Represent length-indexed vectors initially as `Fin n → Bool` / `Fin n → Nat` using existing graph-function infrastructure | Certify dependent vector-indexing theorems and measure certificate step/formula growth |
| **7. Modular Further Extensions** *(bounded slice done)* | Add individually with rejection tests (and `compile_sound` proofs if Milestone 4 has been done): pre-nex external set parameters, `Subtype`, `List`, `Quotient`/`Quot`, and set-bounded `Choice` (`policy = .zfc`) | Zero `sorry`s per extension; `ChoicePolicy` accurately separates `ZF` from `ZFC` certificates |
| **[8. Gödel–Gentzen negative translation](#milestone-8)** *(done)* | Translate classical propositional derivations and their assumptions into minimal logic | Prove preservation in Lean and replay Peirce’s law, excluded middle and explosion in both checkers |

---

## Metamath export (implemented)

The [two exporters](METAMATH.md) translate the checked Layer 3 certificate.
Standalone proofs use fixed logical and set-theoretic schemas. The library
exporter proves the same statement against a pinned `set.mm` and audits the
transitive dependencies. Both support ZF and opt-in ZFC. The three showcase
theorems passed independent verification without Choice. A separate ZFC test
exercises the Choice rule. The compressed Metamath proof for `Nat.zero_add`
takes about 2.4 MB. The exporter accepts the shared format directly.

## Optional Future Directions

- **Certified definitional extensions.** Investigate conservative definitions with explicit domain guards and proof-level elimination to reduce the expanded cost.
- A direct Layer 2 exporter could reuse higher-level library results. A constructive `iset.mm` target would also need a suitable source calculus and translation.
