import Lean2ZFC.PureZFC.Axioms

namespace Lean2ZFC.PureZFC

universe u

structure Structure (M : Type u) where
  mem : M → M → Prop

namespace Structure

variable {M : Type u}

abbrev Env (M : Type u) := Nat → M

def cons (x : M) (ρ : Env M) : Env M
  | 0 => x
  | i + 1 => ρ i

def tail (ρ : Env M) : Env M := fun i => ρ (i + 1)

def eval (s : Structure M) : Formula → Env M → Prop
  | .mem i j, ρ => s.mem (ρ i) (ρ j)
  | .eq i j, ρ => ρ i = ρ j
  | .bot, _ => False
  | .imp φ ψ, ρ => s.eval φ ρ → s.eval ψ ρ
  | .all φ, ρ => ∀ x, s.eval φ (cons x ρ)

theorem eval_ren (s : Structure M) (φ : Formula) (f : Nat → Nat) (ρ : Env M) :
    s.eval (φ.ren f) ρ ↔ s.eval φ (fun i => ρ (f i)) := by
  induction φ generalizing f ρ with
  | mem i j => rfl
  | eq i j => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [Formula.ren, eval, ihφ, ihψ]
  | all φ ih =>
    simp only [Formula.ren, eval, ih]
    constructor
    · intro h x
      have he : (fun i => cons x ρ (liftRen f i)) = cons x (fun i => ρ (f i)) := by
        funext i
        cases i <;> rfl
      rw [← he]
      exact h x
    · intro h x
      have he : (fun i => cons x ρ (liftRen f i)) = cons x (fun i => ρ (f i)) := by
        funext i
        cases i <;> rfl
      rw [he]
      exact h x

theorem eval_shift_zero (s : Structure M) (φ : Formula) (x : M) (ρ : Env M) :
    s.eval (φ.shift 0 1) (cons x ρ) ↔ s.eval φ ρ := by
  unfold Formula.shift
  rw [eval_ren]
  have he : (fun i => cons x ρ (if i < 0 then i else i + 1)) = ρ := by
    funext i
    simp [cons]
  rw [he]

theorem eval_shift_zero_tail (s : Structure M) (φ : Formula) (ρ : Env M) :
    s.eval (φ.shift 0 1) ρ ↔ s.eval φ (tail ρ) := by
  unfold Formula.shift
  rw [eval_ren]
  have he : (fun i => ρ (if i < 0 then i else i + 1)) = tail ρ := by
    funext i
    simp [tail]
  rw [he]

theorem eval_inst (s : Structure M) (φ : Formula) (v : Nat) (ρ : Env M) :
    s.eval (φ.inst v) ρ ↔ s.eval φ (cons (ρ v) ρ) := by
  unfold Formula.inst
  rw [eval_ren]
  have he : (fun i => ρ (if i = 0 then v else i - 1)) = cons (ρ v) ρ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [cons]
  rw [he]

theorem cons_zero_tail (ρ : Env M) : cons (ρ 0) (tail ρ) = ρ := by
  funext i
  cases i <;> rfl

end Structure

end Lean2ZFC.PureZFC
