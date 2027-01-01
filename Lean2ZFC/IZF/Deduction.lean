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

end Lean2ZFC.IZF
