import Lean2ZFC.IZF.Brouwer

/-! IZF with Collection. Schema arguments never have access to the output set.
The expansions insert a fresh slot for it using capture-avoiding renaming. -/

namespace Lean2ZFC.IZF

inductive Theory where
  | logic
  | izf
  | izfBrouwer
  deriving DecidableEq, Repr

inductive Axiom where
  | extensionality | empty | pairing | union | powerset | infinity
  | separation (predicate : Formula)
  | collection (relation : Formula)
  | setInduction (predicate : Formula)
  | weakContinuity (relation : Formula)
  deriving DecidableEq, Repr

/-- Checking, derivations and the model hypothesis share this policy.
Enumerate the base axioms so a new schema requires an explicit decision. -/
def Theory.allows : Theory → Axiom → Bool
  | .logic, _ => false
  | t, .weakContinuity _ => t == .izfBrouwer
  | _, .extensionality | _, .empty | _, .pairing | _, .union | _, .powerset
  | _, .infinity | _, .separation _ | _, .collection _ | _, .setInduction _ => true

namespace Axiom
open Formula

/-- At the innermost binder the variables are z, B, A, then parameters.
The supplied predicate sees z, A, then parameters. -/
def separationF (p : Formula) : Formula :=
  .all (.ex (.all (iff (.mem 0 1) (.conj (.mem 0 2) (p.ren (liftRen Nat.succ))))))

/-- The relation sees y, x, A, then parameters. The conclusion inserts B
between x and A. Collection requires no uniqueness of y. -/
def collectionF (r : Formula) : Formula :=
  let cover := Formula.all (.imp (.mem 0 1) (.ex r))
  let r' := r.ren (liftRen (liftRen Nat.succ))
  .all (.imp cover (.ex (.all (.imp (.mem 0 2) (.ex (.conj (.mem 0 2) r'))))))

/-- P sees its argument at zero. Under ∀ y, skip the intervening x. -/
def setInductionF (p : Formula) : Formula :=
  let ih := Formula.all (.imp (.mem 0 1) (p.ren (liftRen Nat.succ)))
  .imp (.all (.imp ih p)) (.all p)

/-- An inductive set contains an empty set and a successor for every member. -/
def infinityF : Formula := .ex (Brouwer.inductiveSet 0)

def formula : Axiom → Formula
  | .extensionality => .all (.all (.imp (.all (iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
  | .empty => .ex (.all (neg (.mem 0 1)))
  | .pairing => .all (.all (.ex (.all (iff (.mem 0 1) (.disj (.eq 0 3) (.eq 0 2))))))
  | .union => .all (.ex (.all (iff (.mem 0 1) (.ex (.conj (.mem 0 3) (.mem 1 0))))))
  | .powerset => .all (.ex (.all (iff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))
  | .infinity => infinityF
  | .separation p => separationF p
  | .collection r => collectionF r
  | .setInduction p => setInductionF p
  | .weakContinuity r => Brouwer.weakContinuity r

end Axiom
end Lean2ZFC.IZF
