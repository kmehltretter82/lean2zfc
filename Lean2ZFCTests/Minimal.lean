import Lean2ZFC.Logic

/-! A two-world countermodel to the unrestricted Glivenko claim for minimal logic.
At the root nothing atomic holds. At its successor only falsity holds.
An implication must work at the current world and all its successors. -/

namespace Lean2ZFC.ND.Countermodel

private def Reaches (u v : Bool) := u = true → v = true

private def holds (w : Bool) : Formula → Prop
  | .atom _ => False
  | .bot => w = true
  | .top => True
  | .imp p q => ∀ v, Reaches w v → holds v p → holds v q
  | .conj p q => holds w p ∧ holds w q
  | .disj p q => holds w p ∨ holds w q

private theorem persist {u v : Bool} (r : Reaches u v) (p : Formula) :
    holds u p → holds v p := by
  induction p with
  | atom => exact id
  | bot => exact r
  | top => exact id
  | imp => exact fun h w s => h w (fun e => s (r e))
  | conj _ _ l k => exact fun h => ⟨l h.1, k h.2⟩
  | disj _ _ l k => exact fun h => Or.elim h (fun a => .inl (l a)) (fun b => .inr (k b))

private theorem sound {Γ : List Formula} {p : Formula} (d : Derives .minimal Γ p) :
    ∀ w, (∀ a ∈ Γ, holds w a) → holds w p := by
  induction d with
  | hyp h => exact fun _ ctx => ctx _ h
  | truth => exact fun _ _ => True.intro
  | intro _ ih =>
    exact fun _ ctx v r a => ih v fun b hb => (List.mem_cons.mp hb).elim
      (fun e => e.symm ▸ a) (fun h => persist r b (ctx b h))
  | mp _ _ f x => exact fun w ctx => f w ctx w id (x w ctx)
  | pair _ _ l r => exact fun w ctx => ⟨l w ctx, r w ctx⟩
  | left _ d => exact fun w ctx => (d w ctx).1
  | right _ d => exact fun w ctx => (d w ctx).2
  | inl _ d => exact fun w ctx => .inl (d w ctx)
  | inr _ d => exact fun w ctx => .inr (d w ctx)
  | cases _ _ _ a l r => exact fun w ctx => Or.elim (a w ctx) (l w ctx w id) (r w ctx w id)
  | explosion h => exact (h rfl).elim
  | em h => cases h

def explosion : Formula := .imp .bot (.atom 0)

theorem classicalExplosion : Derives .classical [] explosion :=
  .intro (.explosion (by decide) (.hyp List.mem_cons_self))

theorem noDoubleNegatedExplosion :
    ¬ Derives .minimal [] (.imp (.imp explosion .bot) .bot) := by
  intro d
  have neg : holds false (.imp explosion .bot) :=
    fun _ _ h => False.elim (h true (fun _ => rfl) rfl)
  exact Bool.false_ne_true (sound d false (fun _ h => nomatch h) false id neg)

end Lean2ZFC.ND.Countermodel
