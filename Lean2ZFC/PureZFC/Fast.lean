import Lean2ZFC.PureZFC.Syntax

/-!
# Faster versions of `wfAt`, `shift` and `inst`

The definitions in `Syntax.lean` are the ones to read, and the ones all proofs are about. The
versions here stop at subformulas in which nothing can change, which `Formula.bound` tells without
looking inside. Each is proved equal to the original. `@[csimp]` makes the compiler use them.
-/

namespace Lean2ZFC.PureZFC.Formula

theorem wfAt_iff (φ : Formula) : ∀ d, φ.wfAt d = decide (φ.bound ≤ d) := by
  induction φ with
  | mem i j | eq i j =>
    intro d; rw [Bool.eq_iff_iff]; simp [wfAt, bound, Nat.succ_le_iff, Nat.max_lt]
  | bot => intro d; simp [wfAt, bound]
  | imp φ ψ ih1 ih2 =>
    intro d; rw [Bool.eq_iff_iff]; simp [wfAt, bound, ih1, ih2, Nat.max_le]
  | all φ ih => intro d; simp only [wfAt, bound, ih]; rw [Bool.eq_iff_iff]; simp

def wfAtFast (d : Nat) (φ : Formula) : Bool := decide (φ.bound ≤ d)

@[csimp] theorem wfAt_eq_fast : @wfAt = @wfAtFast := by
  funext d φ; exact wfAt_iff φ d

/-- Renaming the free variables `≥ c` of a formula with bound `≤ c` changes nothing. -/
theorem ren_bound (φ : Formula) :
    ∀ {c : Nat} {f : Nat → Nat}, φ.bound ≤ c → (∀ i, i < c → f i = i) → φ.ren f = φ := by
  induction φ with
  | mem i j => intro c f h hf; simp only [bound] at h; simp [ren, hf i (by omega), hf j (by omega)]
  | eq i j => intro c f h hf; simp only [bound] at h; simp [ren, hf i (by omega), hf j (by omega)]
  | bot => intro c f _ _; rfl
  | imp φ ψ ih1 ih2 =>
    intro c f h hf; simp only [bound] at h; simp [ren, ih1 (c := c) (by omega) hf, ih2 (c := c) (by omega) hf]
  | all φ ih =>
    intro c f h hf
    simp only [bound] at h
    simp only [ren]
    refine congrArg _ (ih (c := c + 1) (by omega) ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ n => simp [liftRen, hf n (by omega)]

private theorem ren_ext (φ : Formula) :
    ∀ {f g : Nat → Nat}, (∀ i, f i = g i) → φ.ren f = φ.ren g := fun h => by
  rw [show _ = _ from funext h]

def shiftFast (c k : Nat) (φ : Formula) : Formula :=
  if φ.bound ≤ c then φ else
    match φ with
    | .mem i j => .mem (if i < c then i else i + k) (if j < c then j else j + k)
    | .eq i j => .eq (if i < c then i else i + k) (if j < c then j else j + k)
    | .bot => .bot
    | .imp φ ψ => .imp (shiftFast c k φ) (shiftFast c k ψ)
    | .all φ => .all (shiftFast (c + 1) k φ)

@[csimp] theorem shift_eq_fast : @shift = @shiftFast := by
  funext c k φ
  induction φ generalizing c with
  | mem i j | eq i j | bot =>
    unfold shiftFast
    split
    · exact ren_bound _ ‹_› (fun i hi => by simp [hi])
    · rfl
  | imp φ ψ ih1 ih2 =>
    unfold shiftFast
    split
    · exact ren_bound _ ‹_› (fun i hi => by simp [hi])
    · dsimp only; rw [← ih1, ← ih2]; rfl
  | all φ ih =>
    unfold shiftFast
    split
    · exact ren_bound _ ‹_› (fun i hi => by simp [hi])
    · dsimp only; rw [← ih]
      refine congrArg Formula.all (ren_ext φ fun i => ?_)
      cases i with
      | zero => simp [liftRen]
      | succ n => simp only [liftRen]; split <;> split <;> omega

/-- `inst` under `c` binders. -/
def instFast (c v : Nat) (φ : Formula) : Formula :=
  if φ.bound ≤ c then φ else
    let f := fun i => if i < c then i else if i = c then v + c else i - 1
    match φ with
    | .mem i j => .mem (f i) (f j)
    | .eq i j => .eq (f i) (f j)
    | .bot => .bot
    | .imp φ ψ => .imp (instFast c v φ) (instFast c v ψ)
    | .all φ => .all (instFast (c + 1) v φ)

private theorem instFast_eq (v : Nat) (φ : Formula) : ∀ c,
    instFast c v φ = φ.ren (fun i => if i < c then i else if i = c then v + c else i - 1) := by
  induction φ with
  | mem i j | eq i j | bot =>
    intro c
    unfold instFast
    split
    · exact (ren_bound _ ‹_› (fun i hi => by simp [hi])).symm
    · rfl
  | imp φ ψ ih1 ih2 =>
    intro c
    unfold instFast
    split
    · exact (ren_bound _ ‹_› (fun i hi => by simp [hi])).symm
    · simp only [ih1, ih2, ren]
  | all φ ih =>
    intro c
    unfold instFast
    split
    · exact (ren_bound _ ‹_› (fun i hi => by simp [hi])).symm
    · simp only [ih, ren]
      refine congrArg Formula.all (ren_ext φ fun i => ?_)
      cases i with
      | zero => simp [liftRen]
      | succ n => simp only [liftRen]; split <;> split <;> (try split) <;> (try split) <;> omega

def instTop (φ : Formula) (v : Nat) : Formula := instFast 0 v φ

@[csimp] theorem inst_eq_fast : @inst = @instTop := by
  funext φ v
  rw [instTop, instFast_eq]
  exact ren_ext φ fun i => by simp

end Lean2ZFC.PureZFC.Formula
