import Lean2ZFC.Basic

/-!
# `PureZFC` formulas (spec §1.1)

Single-sorted classical first-order logic over `{∈, =}` with De Bruijn variables.
Atoms mention variables only (no function symbols, no constants).

Every node stores its hash, its size and a bound on its free variables. These are *computed
fields*: the logical type still has the five constructors below and nothing else, and the stored
values are determined by them. They let the builder and the checker compare, measure and skip
shared formulas without walking through them.
-/

namespace Lean2ZFC.PureZFC

inductive Formula where
  | mem (i j : Nat)          -- x_i ∈ x_j
  | eq (i j : Nat)           -- x_i = x_j
  | bot                      -- ⊥
  | imp (φ ψ : Formula)      -- φ → ψ
  | all (φ : Formula)        -- ∀ x, φ   (binds index 0)
with
  /-- The same values as `deriving Hashable`. -/
  @[computed_field] hashCode : Formula → UInt64
    | .mem i j => mixHash (mixHash 0 (hash i)) (hash j)
    | .eq i j => mixHash (mixHash 1 (hash i)) (hash j)
    | .bot => 2
    | .imp φ ψ => mixHash (mixHash 3 φ.hashCode) ψ.hashCode
    | .all φ => mixHash 4 φ.hashCode
  /-- Number of core grammar nodes, counting repeated subformulas every time. -/
  @[computed_field] size : Formula → Nat
    | .mem _ _ => 1
    | .eq _ _ => 1
    | .bot => 1
    | .imp φ ψ => φ.size + ψ.size + 1
    | .all φ => φ.size + 1
  /-- The least `d` with `wfAt d φ`: one more than the largest free index, 0 if there is none. -/
  @[computed_field] bound : Formula → Nat
    | .mem i j => max i j + 1
    | .eq i j => max i j + 1
    | .bot => 0
    | .imp φ ψ => max φ.bound ψ.bound
    | .all φ => φ.bound - 1
  deriving Repr, Inhabited, DecidableEq

instance : Hashable Formula := ⟨Formula.hashCode⟩

namespace Formula

/-- Equality test that stops at shared nodes and at different hashes. The result is a proof of
`φ = ψ` or of `φ ≠ ψ`, so neither shortcut has to be trusted to be used correctly. -/
def decEq (φ ψ : Formula) : Decidable (φ = ψ) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) φ ψ fun _ =>
    if h : φ.hashCode = ψ.hashCode then
      match φ, ψ with
      | .mem i j, .mem k l | .eq i j, .eq k l =>
        if e : i = k ∧ j = l then isTrue (by rw [e.1, e.2]) else isFalse (by simpa using e)
      | .bot, .bot => isTrue rfl
      | .imp a b, .imp c d =>
        match decEq a c with
        | isFalse n => isFalse (by simp [n])
        | isTrue e =>
          match decEq b d with
          | isFalse n => isFalse (by simp [n])
          | isTrue e' => isTrue (by rw [e, e'])
      | .all a, .all b =>
        match decEq a b with
        | isFalse n => isFalse (by simp [n])
        | isTrue e => isTrue (by rw [e])
      | .mem .., .eq .. | .mem .., .bot | .mem .., .imp .. | .mem .., .all ..
      | .eq .., .mem .. | .eq .., .bot | .eq .., .imp .. | .eq .., .all ..
      | .bot, .mem .. | .bot, .eq .. | .bot, .imp .. | .bot, .all ..
      | .imp .., .mem .. | .imp .., .eq .. | .imp .., .bot | .imp .., .all ..
      | .all .., .mem .. | .all .., .eq .. | .all .., .bot | .all .., .imp .. => isFalse nofun
    else isFalse fun e => h (congrArg hashCode e)

/-- Keep structural comparison reducible in the kernel. Compiled code can
use pointer and hash shortcuts since the decision procedures agree. -/
@[csimp] theorem decEq_eq_fast : @instDecidableEqFormula = @decEq :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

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
