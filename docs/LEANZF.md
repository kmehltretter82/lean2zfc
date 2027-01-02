# LeanZF — a Lean 4 dialect without internal universes

**Research idea · 1 January 2027 · Working name**

How much of everyday Lean mathematics could we keep if every accepted theorem
had to come with an independently checkable proof in ordinary ZF or ZFC?

The idea is to keep Lean's notation, editor support and tactics. Authors could
use Mathlib or AI assistance to find proofs. A separate checker would decide
which results qualify for LeanZF. The first experiment could run inside
`lean2zfc`, with no compiler fork.

## What would change for an author?

Consider this proposed first example in ordinary Lean syntax.

```lean
theorem append_nil (α : Type) (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih
```

LeanZF would read the leading `α` as an arbitrary set A, possibly empty.
A list over A is a pair consisting of a natural number n and a function from
the first n natural numbers to A. In familiar set-theoretic shorthand, the
target statement would be

> ∀ A, ∀ xs ∈ Lists(A), append(xs, nil) = xs.

The outer quantifier ranges over sets. There is no set of all sets in the
formula. Lean can still use universe levels while elaborating the source.
The restriction applies to the mathematical objects admitted by the target.
Collapsing the levels to `Type : Type` would permit
[Girard's paradox](https://leanprover.github.io/functional_programming_in_lean/functor-applicative-monad/universes.html).

## Which types could survive?

| Lean construction | Proposed reading or obligation |
| --- | --- |
| `Fin n` | The ordinal n, including the empty set when n is zero |
| `Vector α n` | A function graph from n to A |
| `{x : α // P x}` | A subset of A obtained by Separation |
| `(x : α) → β x` | Prove that the fibers form a set-indexed family, then construct the set of dependent functions |
| A structure storing an arbitrary `Type` | Require an explicit set of permitted carriers or report the unsupported field |

For instance, a matrix can be a function on pairs of indices. A collection
of **all** groups needs more care. Restricting the carriers to a particular
set changes the claim and must never happen silently.

## How a theorem would earn a certificate

1. Read the elaborated declaration and its dependencies. Specialize helpers
   at their actual arguments and identify any unsupported uses of types.
2. Derive the expected first-order formula from the statement and definitions.
   Preserve every premise. Show the author how each source object is represented.
3. Translate supported proof steps or reconstruct a proof from previously
   certified lemmas. Record which route succeeded. Reconstruction establishes
   the translated theorem and leaves the strength of the original proof open.
4. Replay the certificate against the expected formula with no open hypotheses.
   Try ZF first. Permit Choice only under an explicit ZFC policy. Report missing
   proofs and unsupported features separately from resource limits.

The checker establishes derivability of the target formula. The correspondence
between that formula and the intended mathematics needs its own review. For
the first examples, write the expected statements independently and test that
changing a bound, dropping a premise or swapping operands breaks the match.

## First experiment

Start from the [existing core and bounded families](SPECIFICATION.md#6-bounded-families).
The [family tests](../Lean2ZFCTests/Family.lean) already exercise variable-length
vectors and lists. The next question is whether one reusable account of list
recursion and induction can handle the three identities from the
[hol2lean pilot](https://github.com/kmehltretter82/hol2lean/tree/main/experiments/list-export).

1. Certify append with an empty right operand, associativity of append and
   reversal of an append for every set A.
2. Certify a fourth theorem by reusing the three results. Check that withholding
   a required lemma causes an explicit failure in that replay.
3. Compare the generated statements with the pilot signatures. HOL types are
   inhabited, so the LeanZF tests should also cover the empty carrier separately.
4. Record proof size, replay time, peak memory and the steps that required
   manual help. Use those results to decide whether to extend the fragment
   and add editor diagnostics during elaboration.

[HolLean](https://github.com/hol-light-family/HolLean) offers another design
point by implementing HOL Light in Lean 4. LeanZF would explore how much
dependent typing can be retained with direct set-theoretic certificates.
The [current roadmap](ROADMAP.md) remains unchanged.
