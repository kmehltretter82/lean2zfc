# First-order intuitionistic proof checking

`Lean2ZFC.IZF` is a prototype for the proof checker of a future standalone
system. It accepts a closed statement and a proof tree. It runs inside Lean 4.
The target language has variables ranging over sets and no type universes.
The implementation and its metatheorems still use Lean's type theory.

## Try a proof

From the repository root, build the checker and replay an example.

```sh
~/.local/bin/leap build --wfail +Lean2ZFC.Cli +Lean2ZFCTests.IZF
mkdir -p artifacts/izf
scripts/lean2zfc izf emit outside artifacts/izf/outside.json artifacts/izf/outside.stmt.json
scripts/lean2zfc izf check artifacts/izf/outside.json artifacts/izf/outside.stmt.json
```

The example proves $∀ A, ∃ B, B ∉ A$. Use Separation to form the set
$B = \{x ∈ A \mid x ∉ x\}$. Suppose $B ∈ A$ and apply the defining
equivalence at $x = B$ in each direction.

1. If $B ∈ B$, the forward implication gives $B ∉ B$. This contradiction
   establishes $B ∉ B$.
2. We now have $B ∈ A$ and $B ∉ B$. The reverse implication gives $B ∈ B$,
   contradicting step 1.

Discharging the assumption gives $B ∉ A$. The construction supplies a
witness without deciding whether an arbitrary set contains itself.

The [hand-written proofs](../Lean2ZFC/IZF/Examples.lean) each have a
separately written goal and a Lean theorem obtained by reducing the checker.

| Name | Conclusion | Set axioms used |
| --- | --- | --- |
| `singleton` | Each set has a singleton. | Pairing |
| `irreflexive` | No set belongs to itself. | Set Induction |
| `collectSingletons` | For each $A$ there is a $B$ containing a singleton of every member of $A$. It may contain other sets. | Pairing, Collection |
| `outside` | Every set omits some set. | Separation |
| `finiteInput` | A numerical function on sequences is pointwise continuous. | WC-N, requires `with brouwer` |

## IZF with Brouwer

The optional extension adds [Brouwer's weak continuity principle for numbers
(WC-N, §3.5)](https://plato.stanford.edu/entries/intuitionism/) to the
object theory. It leaves Lean's axioms and plain IZF unchanged. The stronger
continuous choice principle C-N and the fan theorem are outside this extension.

```lean
import Lean2ZFC
open Lean2ZFC.IZF

def myTheorem : Certificate := Examples.finiteInput
#certify myTheorem using izf with brouwer
#zfc_certify myTheorem using izf with brouwer to "artifacts/izf/f.json" "artifacts/izf/f.stmt.json"
```

Both commands check a named pair of a `Formula` and a `Proof`. The two
paths after `to` are optional. Create the parent directory before exporting.
For a smaller import, use `Lean2ZFC.IZF.Command` for `#certify` and
`Lean2ZFC.IZF.Examples` for the worked examples.

The CLI can generate and replay the same proof.

```sh
mkdir -p artifacts/izf
scripts/lean2zfc izf with brouwer emit finiteInput artifacts/izf/f.json artifacts/izf/f.stmt.json
scripts/lean2zfc izf with brouwer check artifacts/izf/f.json artifacts/izf/f.stmt.json
```

Omitting `with brouwer` from either command rejects this proof. A plain IZF
proof can be checked under the extended rules by selecting the extension
when emitting it. File replay always expects the exact selected theory.

### The schema

Let $R(a,n)$ be any first-order formula, possibly with parameters. Here
$a,b$ range over sequences of natural numbers and $k,n$ over natural numbers.
WC-N takes

$$
\forall a\,\exists n\, R(a,n)
$$

to

$$
\forall a\,\exists k\,\exists n\,\forall b\,
  ((\forall i<k,\ a(i)=b(i)) \to R(b,n)).
$$

The number $k$ can depend on $a$. The same output $n$ must work for every
sequence $b$ with that prefix. No uniqueness or choice function is required.
In `finiteInput`, totality and single-valuedness of the input graph first
give the relation “$n$ is the unique output at $a$”. Applying WC-N then
gives one common output on a neighborhood of each sequence.

[`Brouwer.lean`](../Lean2ZFC/IZF/Brouwer.lean) expands the schema into
membership and equality. It universally quantifies over a set $ω$ guarded
by the condition that it is the least inductive set. A sequence is a total
single-valued graph on $ω$ with values in $ω$, encoded by Kuratowski pairs.
Agreement compares the two graphs at each $i ∈ k$. No primitive type of
infinite sequences or built-in continuity predicate is assumed.

The proof node `.ax (.weakContinuity r)` supplies only the relation. Its
indices start with `n, a, ω` followed by outer parameters. The innermost
conclusion has context `b, n, k, a, ω, …`. The checker reconstructs the
instance, mapping the first three indices to `1, 0, 4` and shifting all
outer parameters by two, including under quantifiers.

The [integration test](../tests/test_validator.py) builds the expected
`finiteInput` formula separately using named variables and checks it against
the exported statement. This tests the binder indices, including the graph
and natural number encodings. Proof replay still runs in Lean.

## Calculus

Import `Lean2ZFC.IZF` for the calculus, checker and soundness theorem.
Its only project dependency outside `Lean2ZFC/IZF/` is the binder renaming
helper in [Basic.lean](../Lean2ZFC/Basic.lean). Examples, JSON and the CLI
are optional imports. Here is a proof with no set axioms.

```lean
import Lean2ZFC.IZF
open Lean2ZFC.IZF

-- ∀ A, ∃ x, x = A. Use A itself.
example : Derives .logic [] (.all (.ex (.eq 0 1))) :=
  check_derives (d := .allI (.exI (.eq 0 1) 0 (.eqRefl 0))) rfl
```

[Formulas](../Lean2ZFC/IZF/Syntax.lean) have primitive membership, equality,
falsity, implication, conjunction, disjunction and both quantifiers.
Negation abbreviates implication to falsity. Equivalence is a conjunction
of implications. Variables are the only terms. Index zero is the innermost
binder. Hypotheses are numbered separately, most recent first.

[Derives](../Lean2ZFC/IZF/Deduction.lean) defines natural deduction with
equality by reflexivity and substitution. The [checker](../Lean2ZFC/IZF/Check.lean)
checks scopes, reconstructs the conclusion of each rule and compares the
root to the supplied closed goal. Universal introduction shifts old hypotheses.
Existential introduction supplies a variable and a proof for that witness.
Existential elimination shifts both the old hypotheses and the required
conclusion so the local witness cannot escape. The `fresh` rule permits an
unused parameter to be discharged, reflecting nonempty first-order domains.

The caller selects one of three theories.

- `.logic` permits pure intuitionistic first-order reasoning with equality.
- `.izf` adds Extensionality, Empty Set, Pairing, Union, Powerset, Infinity,
  full Separation, Collection and Set Induction. Infinity asserts the existence
  of an inductive set. This follows the Collection presentation in
  [Axioms of CZF and IZF](https://plato.stanford.edu/entries/set-theory-constructive/axioms-CZF-IZF.html).
  There is no Choice, classical Regularity or general excluded middle rule.
- `.izfBrouwer` adds the WC-N schema to `.izf`.

[Schema expansions](../Lean2ZFC/IZF/Axioms.lean) insert binders by renaming.
The input to Separation sees $z,A$ followed by outer parameters. Its expansion
in $z ∈ B ↔ (z ∈ A ∧ P(z,A))$ inserts $B$ after $z$. Collection takes
$y,x,A$ followed by parameters and inserts the collecting set after $x$.
This prevents a predicate from referring to the set it defines. Set Induction
takes $x$ followed by parameters and uses the same predicate on members of $x$.

## What acceptance proves

- `check_derives` turns success into a Lean proof of `Derives t [] goal`.
  This syntactic result needs no model assumption.
- [`check_sound`](../Lean2ZFC/IZF/Sound.lean) proves validity given a Kripke
  model of the chosen theory, a world and an assignment. The worlds share a
  domain of representatives. Each world has its own equivalence relation for
  equality. Equality and membership persist, and membership respects equality
  in each argument. The theorem `satCongr` extends this property to all formulas.
  Implication and universal quantification range over all accessible worlds.
  A disjunction or existential must hold at the current world. The hypothesis
  `Models` requires every instance allowed by `Theory.allows` to hold at every
  world and assignment.
  This includes WC-N exactly when the caller selects `.izfBrouwer`.
  Model existence, consistency and completeness remain open. In particular,
  the unconditional guarantee for `izf with brouwer` is the checked derivation.

The distinction between identity and equality matters here. With rigid identity,
separate a singleton by a proposition P. If P holds later, Extensionality then
identifies that subset with the singleton. Rigid identity would identify them
already at the starting world, forcing P there too. In a classical metatheory
this collapses the interpretation to ordinary truth at each world, where WC-N
fails for the test of whether a sequence is constantly zero. Two representatives
can now become equal later. The `noDecidableEquality` test uses a two-world
frame with exactly that behavior to refute decidability of equality in pure logic.

The [tests](../Lean2ZFCTests/IZF.lean) use a two-world model of **pure logic**
with one object. Initially membership is empty. At the second world the object
belongs to itself. Write $P(A)$ for $∃ x, x ∈ A$. At the first world there is
no witness, and the possible later witness rules out a proof of $¬P(A)$.
This gives formal counterexamples to the universal closures of
$P ∨ ¬P$, $¬¬P → P$ and $¬(∀ x, x ∉ A) → P$ in the pure calculus.
The checker accepts $¬¬(P ∨ ¬P)$ and $(P ∨ ¬P) → (¬¬P → P)$.
Thus a decision about $P$ suffices to eliminate double negation for $P$.
The model violates IZF, so these nonderivability results apply only to
`.logic`.

The tests also audit the Lean dependencies of the proofs. The syntactic
theorem and the five example derivations use `propext`. The semantic
soundness theorem additionally uses `Quot.sound`. The audit rejects
`Classical.choice`, `sorryAx` and any other axiom outside that pair.
These dependencies belong to the Lean metatheory.

## Certificate replay

[Json.lean](../Lean2ZFC/IZF/Json.lean) defines `lean2zfc.izf.v1`.
The statement and proof use Lean's derived JSON representations of
`Formula`, `Axiom` and `Proof`. For example, this document proves the
existence of an empty set directly from the Empty Set axiom.

```json
{
  "format": "lean2zfc.izf.v1",
  "logic": "intuitionistic",
  "theory": "izf",
  "statement": {"ex":{"body":{"all":{"body":{"imp":{"p":{"mem":{"i":0,"j":1}},"q":"bot"}}}}}},
  "proof": {"ax":{"a":"empty"}}
}
```

The separate statement file contains just the value of `statement`.
The CLI requires this file and selects the theory from its arguments.
For an audit, obtain the statement independently. A certificate and statement
from the same emitter only demonstrate a round trip.

| Caller | Required `theory` header | Permitted set axioms |
| --- | --- | --- |
| `checkDocument .logic` in Lean | `none` | None |
| `izf check` | `izf` | IZF |
| `izf with brouwer check` | `izf+brouwer` | IZF and WC-N |

The header records permission. Each actual use of WC-N appears as a
`weakContinuity` node inside the proof. Replacing the header with `izf`
still leaves the node, which plain IZF rejects.

Replay compares the parsed JSON against the re-encoded proof, expected header
and expected formula, then checks the proof. This catches unexpected fields
in parsed objects. Parsing, file handling and the user's choice of expected
formula are outside the soundness theorem. The format has no input size or
depth limits yet. Use small local examples.

## Towards a standalone system

To check the dependency boundary in a fresh directory, copy the unchanged
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` there. Preserve the
paths of `Lean2ZFC/Basic.lean`, `Lean2ZFC/Output.lean`, `Lean2ZFC/IZF.lean`, `Lean2ZFC/IZF/` and
`Lean2ZFCTests/IZF.lean`. Those are all the project sources needed for
the following build.

```sh
~/.local/bin/leap build --wfail +Lean2ZFC.IZF +Lean2ZFC.IZF.Cli +Lean2ZFCTests.IZF
```

The next steps concern the source language and independent validation.

1. Build proofs for the empty type and unit type as sets. Prove existence,
   uniqueness and their elimination rules using the current checker.
2. Add a small source language with explicit set parameters. Check that the
   target statement agrees with the source and reject unsupported features.
3. Implement independent replay and compare accepted and corrupted proofs
   across implementations. Review the axiom schemas and binder operations
   before extending the data language.

The Python validator and Metamath exporters do not support either IZF target.
Translation of general Lean declarations to IZF remains open.
