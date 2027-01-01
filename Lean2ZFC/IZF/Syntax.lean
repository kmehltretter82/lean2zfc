import Lean2ZFC.Basic

/-! First-order intuitionistic syntax over membership and equality.
Terms are variables. Index zero denotes the innermost binder. -/

namespace Lean2ZFC.IZF

inductive Formula where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | bot
  | imp (p q : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | all (body : Formula)
  | ex (body : Formula)
  deriving DecidableEq, Repr

namespace Formula

def neg (p : Formula) : Formula := .imp p .bot

def iff (p q : Formula) : Formula := .conj (.imp p q) (.imp q p)

def wfAt : Nat → Formula → Bool
  | d, .mem i j | d, .eq i j => i < d && j < d
  | _, .bot => true
  | d, .imp p q | d, .conj p q | d, .disj p q => wfAt d p && wfAt d q
  | d, .all p | d, .ex p => wfAt (d+1) p

def ren : (Nat → Nat) → Formula → Formula
  | f, .mem i j => .mem (f i) (f j)
  | f, .eq i j => .eq (f i) (f j)
  | _, .bot => .bot
  | f, .imp p q => .imp (ren f p) (ren f q)
  | f, .conj p q => .conj (ren f p) (ren f q)
  | f, .disj p q => .disj (ren f p) (ren f q)
  | f, .all p => .all (ren (liftRen f) p)
  | f, .ex p => .ex (ren (liftRen f) p)

/-- Introduce a fresh variable at index zero. -/
def shift (p : Formula) := p.ren Nat.succ

/-- Open a quantifier with an existing variable, lowering the outer indices. -/
def inst (body : Formula) (i : Nat) :=
  body.ren (fun | 0 => i | n+1 => n)

end Formula
end Lean2ZFC.IZF
