import Lean2ZFC.PureZFC.Derivable

/-!
# The ZF axioms for an arbitrary structure `(M, E)`

`Theory E` states the ZF axioms for `E : M → M → Prop` in ordinary Lean notation, with Separation
and Replacement quantified over all predicates. It is only used to *write* proofs in
`Lean2ZFC/ZF/Lib.lean`: the extractor (`Lean2ZFC/Build/Extract.lean`) replaces each use of an axiom
by the first-order axiom (instance) of `PureZFC`, and `checkZFC` checks the result.
-/

namespace Lean2ZFC.ZF

structure Theory {M : Type} (E : M → M → Prop) : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  emptySet : ∃ x, ∀ z, ¬ E z x
  pairing : ∀ a b, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b
  union : ∀ F, ∃ U, ∀ z, E z U ↔ ∃ y, E y F ∧ E z y
  powerset : ∀ x, ∃ P, ∀ z, E z P ↔ ∀ w, E w z → E w x
  infinity : ∃ w, (∃ e, E e w ∧ ∀ z, ¬ E z e) ∧
    ∀ x, E x w → ∃ s, E s w ∧ ∀ z, E z s ↔ E z x ∨ z = x
  regularity : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z y → ¬ E z x
  separation : ∀ φ : M → Prop, ∀ A, ∃ B, ∀ z, E z B ↔ E z A ∧ φ z
  replacement : ∀ ψ : M → M → Prop, ∀ A,
    (∀ x, E x A → ∃ y, ψ x y ∧ ∀ z, ψ x z → z = y) →
    ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ ψ x y

end Lean2ZFC.ZF
