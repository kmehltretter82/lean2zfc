import Lean2ZFC.IZF.Axioms

/-! Natural deduction with free variables as parameters. Under a new binder
every old hypothesis shifts. Existential elimination also shifts the result,
so the local witness cannot escape. -/

namespace Lean2ZFC.IZF

inductive Derives (t : Theory) : List Formula → Formula → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives t Γ p
  | ax {Γ} (a : Axiom) : t.allows a = true → Derives t Γ a.formula
  | absurd {Γ p} : Derives t Γ .bot → Derives t Γ p
  | impI {Γ p q} : Derives t (p :: Γ) q → Derives t Γ (.imp p q)
  | impE {Γ p q} : Derives t Γ (.imp p q) → Derives t Γ p → Derives t Γ q
  | andI {Γ p q} : Derives t Γ p → Derives t Γ q → Derives t Γ (.conj p q)
  | andL {Γ p q} : Derives t Γ (.conj p q) → Derives t Γ p
  | andR {Γ p q} : Derives t Γ (.conj p q) → Derives t Γ q
  | orL {Γ p q} : Derives t Γ p → Derives t Γ (.disj p q)
  | orR {Γ p q} : Derives t Γ q → Derives t Γ (.disj p q)
  | orE {Γ p q r} : Derives t Γ (.disj p q) → Derives t (p :: Γ) r →
      Derives t (q :: Γ) r → Derives t Γ r
  | allI {Γ p} : Derives t (Γ.map Formula.shift) p → Derives t Γ (.all p)
  | allE {Γ p} (i : Nat) : Derives t Γ (.all p) → Derives t Γ (p.inst i)
  | exI {Γ p} (i : Nat) : Derives t Γ (p.inst i) → Derives t Γ (.ex p)
  | exE {Γ p q} : Derives t Γ (.ex p) → Derives t (p :: Γ.map Formula.shift) q.shift →
      Derives t Γ q
  | eqRefl {Γ} (i : Nat) : Derives t Γ (.eq i i)
  | eqSubst {Γ i j} (p : Formula) : Derives t Γ (.eq i j) → Derives t Γ (p.inst i) →
      Derives t Γ (p.inst j)
  /-- Discharge a fresh parameter in first-order logic with nonempty domains. -/
  | fresh {Γ p} : Derives t (Γ.map Formula.shift) p.shift → Derives t Γ p

/-- Extra hypotheses never invalidate a derivation. -/
theorem Derives.widen {t : Theory} {Γ Δ : List Formula} {p : Formula} (d : Derives t Γ p)
    (h : ∀ q ∈ Γ, q ∈ Δ) : Derives t Δ p := by
  induction d generalizing Δ with
  | hyp m => exact .hyp (h _ m)
  | ax a ha => exact .ax a ha
  | absurd _ ih => exact .absurd (ih h)
  | impI _ ih => exact .impI (ih (push h))
  | impE _ _ f x => exact .impE (f h) (x h)
  | andI _ _ a b => exact .andI (a h) (b h)
  | andL _ ih => exact .andL (ih h)
  | andR _ ih => exact .andR (ih h)
  | orL _ ih => exact .orL (ih h)
  | orR _ ih => exact .orR (ih h)
  | orE _ _ _ a l r => exact .orE (a h) (l (push h)) (r (push h))
  | allI _ ih => exact .allI (ih (shift h))
  | allE i _ ih => exact .allE i (ih h)
  | exI i _ ih => exact .exI i (ih h)
  | exE _ _ a b => exact .exE (a h) (b (push (shift h)))
  | eqRefl i => exact .eqRefl i
  | eqSubst p _ _ e d => exact .eqSubst p (e h) (d h)
  | fresh _ ih => exact .fresh (ih (shift h))
where
  push {Γ Δ : List Formula} {p : Formula} (h : ∀ q ∈ Γ, q ∈ Δ) : ∀ q ∈ p :: Γ, q ∈ p :: Δ :=
    fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ .head _) fun m => .tail _ (h _ m)
  shift {Γ Δ : List Formula} (h : ∀ q ∈ Γ, q ∈ Δ) :
      ∀ q ∈ Γ.map Formula.shift, q ∈ Δ.map Formula.shift :=
    fun _ m => (List.mem_map.mp m).elim fun a ha => ha.2 ▸ List.mem_map.mpr ⟨a, h a ha.1, rfl⟩

end Lean2ZFC.IZF
