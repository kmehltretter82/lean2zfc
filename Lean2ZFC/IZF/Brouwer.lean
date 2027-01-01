import Lean2ZFC.IZF.Syntax

/-! Weak continuity for numbers (WC-N), expressed solely in first-order
membership and equality. All arguments of type Nat are variable indices. -/

namespace Lean2ZFC.IZF.Brouwer
open Formula

/-- An inductive set contains zero and is closed under von Neumann successor. -/
def inductiveSet (w : Nat) : Formula :=
  let base := Formula.ex (.conj (.mem 0 (w+1)) (.all (neg (.mem 0 1))))
  let succ := Formula.ex (.conj (.mem 0 (w+2))
    (.all (iff (.mem 0 1) (.disj (.mem 0 2) (.eq 0 2)))))
  .conj base (.all (.imp (.mem 0 (w+1)) succ))

/-- ω is the least inductive set. A larger inductive set would change WC-N. -/
def omega (w : Nat) : Formula :=
  .conj (inductiveSet w) (.all (.imp (inductiveSet 0)
    (.all (.imp (.mem 0 (w+2)) (.mem 0 1)))))

/-- p = {{x}, {x,y}}. Inside the innermost binder the variables are u,z,… -/
def orderedPair (p x y : Nat) : Formula :=
  let singleton := Formula.all (iff (.mem 0 1) (.eq 0 (x+2)))
  let pair := Formula.all (iff (.mem 0 1) (.disj (.eq 0 (x+2)) (.eq 0 (y+2))))
  .all (iff (.mem 0 (p+1)) (.disj singleton pair))

/-- The graph f contains the ordered pair (x,y). -/
def value (f x y : Nat) : Formula :=
  .ex (.conj (.mem 0 (f+1)) (orderedPair 0 (x+1) (y+1)))

/-- A sequence is a total, single-valued graph from w to w. -/
def sequence (f w : Nat) : Formula :=
  -- Under y,x,p every graph member p must be a pair of numbers.
  let pairs := Formula.all (.imp (.mem 0 (f+1)) (.ex (.conj (.mem 0 (w+2))
    (.ex (.conj (.mem 0 (w+3)) (orderedPair 2 1 0))))))
  -- Under z,y,x the value z at x must equal the chosen y.
  let unique := Formula.all (.imp (value (f+3) 2 0) (.eq 0 1))
  let total := Formula.all (.imp (.mem 0 (w+1)) (.ex (.conj (.mem 0 (w+2))
    (.conj (value (f+2) 1 0) unique))))
  .conj pairs total

/-- Matching values at every i ∈ k, i.e. at positions strictly below k. -/
def agree (a b k : Nat) : Formula :=
  .all (.imp (.mem 0 (k+1)) (.all (iff (value (a+2) 1 0) (value (b+2) 1 0))))

/-- R sees n,a,ω,parameters. In the conclusion the context is b,n,k,a,ω,
parameters. Replace a by b, retain n and skip k and the original a.
Renaming descends under binders without capturing relation parameters. -/
def weakContinuity (r : Formula) : Formula :=
  let total := Formula.all (.imp (sequence 0 1) (.ex (.conj (.mem 0 2) r)))
  let atB := r.ren (fun | 0 => 1 | 1 => 0 | i+2 => i+4)
  let localAnswer := Formula.all (.imp (sequence 0 4) (.imp (agree 3 0 2) atB))
  let continuous := Formula.all (.imp (sequence 0 1)
    (.ex (.conj (.mem 0 2) (.ex (.conj (.mem 0 3) localAnswer)))))
  .all (.imp (omega 0) (.imp total continuous))

end Lean2ZFC.IZF.Brouwer
