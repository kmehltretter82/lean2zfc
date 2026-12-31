/-! The three source declarations for the roadmap. These do not import the compiler. -/

namespace Lean2ZFC.Examples

def myNot (b : Bool) : Bool :=
  match b with
  | false => true
  | true => false

theorem myNot_myNot (b : Bool) : myNot (myNot b) = b := by
  cases b <;> rfl

theorem empty_fn_ext (f g : Empty → Bool) : f = g := by
  funext x
  exact Empty.elim x

theorem zero_add (n : Nat) : 0 + n = n :=
  Nat.rec (motive := fun k => 0 + k = k) rfl (fun _ ih => congrArg Nat.succ ih) n

end Lean2ZFC.Examples
