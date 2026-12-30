import Lean2ZFC.Basic

/-!
# `PureZFC` formulas (spec §1.1)

Single-sorted classical first-order logic over `{∈, =}` with De Bruijn variables.
Atoms mention variables only (no function symbols, no constants).
-/

namespace Lean2ZFC.PureZFC

inductive Formula where
  | mem (i j : Nat)          -- x_i ∈ x_j
  | eq (i j : Nat)           -- x_i = x_j
  | bot                      -- ⊥
  | imp (φ ψ : Formula)      -- φ → ψ
  | all (φ : Formula)        -- ∀ x, φ   (binds index 0)
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Apply an index renaming `f` to all *free* variables (binders are respected via `liftRen`). -/
def ren : (Nat → Nat) → Formula → Formula
  | f, .mem i j => .mem (f i) (f j)
  | f, .eq i j => .eq (f i) (f j)
  | _, .bot => .bot
  | f, .imp φ ψ => .imp (ren f φ) (ren f ψ)
  | f, .all φ => .all (ren (liftRen f) φ)

/-- `shift c k φ`: add `k` to every free index `≥ c`. The spec's `shift 0 1` is the weakening
used by `allIntro`. -/
def shift (c k : Nat) (φ : Formula) : Formula :=
  φ.ren (fun i => if i < c then i else i + k)

/-- `inst φ v`: replace the outermost bound variable (index 0) of the body `φ` by the free variable
`v` and lower all other indices by one. -/
def inst (φ : Formula) (v : Nat) : Formula :=
  φ.ren (fun i => if i = 0 then v else i - 1)

/-- `wfAt d φ`: every free index of `φ` is `< d`. -/
def wfAt : Nat → Formula → Bool
  | d, .mem i j => decide (i < d) && decide (j < d)
  | d, .eq i j => decide (i < d) && decide (j < d)
  | _, .bot => true
  | d, .imp φ ψ => wfAt d φ && wfAt d ψ
  | d, .all φ => wfAt (d + 1) φ

/-- Does the free index `k` occur free in `φ`? -/
def occursFree : Nat → Formula → Bool
  | k, .mem i j => i == k || j == k
  | k, .eq i j => i == k || j == k
  | _, .bot => false
  | k, .imp φ ψ => occursFree k φ || occursFree k ψ
  | k, .all φ => occursFree (k + 1) φ

/-! ### Defined connectives (abbreviations into the core grammar) -/

def neg (φ : Formula) : Formula := .imp φ .bot
def conj (φ ψ : Formula) : Formula := neg (.imp φ (neg ψ))
def disj (φ ψ : Formula) : Formula := .imp (neg φ) ψ
def biimp (φ ψ : Formula) : Formula := conj (.imp φ ψ) (.imp ψ φ)
/-- `∃ x, φ` (binds index 0). -/
def ex (φ : Formula) : Formula := neg (.all (neg φ))
/-- `∃! y, φ` where `y` is index 0 of `φ`. -/
def exu (φ : Formula) : Formula :=
  ex (conj φ (.all (.imp (shift 1 1 φ) (.eq 0 1))))

end Formula

end Lean2ZFC.PureZFC
