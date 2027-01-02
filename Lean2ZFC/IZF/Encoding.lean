import Lean2ZFC.IZF.Check

/-! The empty type and the unit type as sets. Both are described by their
members, so nothing is added to the language. The empty set is the carrier of
the empty type and also the only element of the unit type.

Each certificate below is closed. Closed proofs stay valid in any context,
which is how the source compiler reuses them. -/

namespace Lean2ZFC.IZF

namespace Formula

/-- ∀ z, z ∉ x. -/
def isEmpty (x : Nat) : Formula := .all (neg (.mem 0 (x+1)))

/-- ∀ z, z ∈ u ↔ z is empty. -/
def isUnit (u : Nat) : Formula := .all (iff (.mem 0 (u+1)) (isEmpty 0))

private theorem liftRen_comp (f g : Nat → Nat) :
    (fun i => liftRen g (liftRen f i)) = liftRen fun i => g (f i) :=
  funext fun | 0 => rfl | _+1 => rfl

private theorem liftRen_id : liftRen (fun i => i) = fun i => i :=
  funext fun | 0 => rfl | _+1 => rfl

theorem ren_ren (p : Formula) (f g : Nat → Nat) : (p.ren f).ren g = p.ren fun i => g (f i) := by
  induction p generalizing f g <;> simp_all [ren, liftRen_comp]

theorem ren_id (p : Formula) : (p.ren fun i => i) = p := by
  induction p <;> simp_all [ren, liftRen_id]

theorem ren_congr {f g : Nat → Nat} (p : Formula) (h : ∀ i, f i = g i) : p.ren f = p.ren g :=
  congrArg (fun k => p.ren k) (funext h)

/-- Insert one variable below the bound one, then fill the hole with it. -/
theorem skip_inst (p : Formula) : (p.ren (liftRen Nat.succ)).inst 0 = p := by
  unfold inst
  rw [ren_ren, ren_congr p (g := fun i => i) (fun | 0 => rfl | _+1 => rfl), ren_id]

/-- Instantiating commutes with inserting an unrelated variable. -/
theorem skip_inst_succ (p : Formula) (i : Nat) :
    (p.ren (liftRen Nat.succ)).inst (i+1) = (p.inst i).shift := by
  unfold inst shift
  rw [ren_ren, ren_ren]
  exact ren_congr p fun | 0 => rfl | _+1 => rfl

end Formula

namespace Encoding
open Formula

/-- From x = y conclude y = x. The template is w = x. -/
def symm (x : Nat) (e : Proof) : Proof := .eqSubst (.eq 0 (x+1)) e (.eqRefl x)

/-- ∃ e, e is empty. -/
def emptyExists : Certificate := (.ex (isEmpty 0), .ax .empty)

/-- ∀ x y, both empty → x = y. By Extensionality, since neither has a member. -/
def emptyUnique : Certificate :=
  (.all (.all (.imp (isEmpty 1) (.imp (isEmpty 0) (.eq 1 0)))),
   -- Under z the hypotheses are the membership, y empty and x empty.
   let no := fun k => Proof.impE (.allE 0 (.hyp k)) (.hyp 0)
   .allI (.allI (.impI (isEmpty 1) (.impI (isEmpty 0)
     (.impE (.allE 0 (.allE 1 (.ax .extensionality)))
       (.allI (.andI (.impI (.mem 0 2) (.absurd (.mem 0 1) (no 2)))
         (.impI (.mem 0 1) (.absurd (.mem 0 2) (no 1))))))))))

/-- ∀ e, e is empty → ∀ x ∈ e, P. In P the variables are x, e, then parameters. -/
def emptyElim (p : Formula) : Certificate :=
  (.all (.imp (isEmpty 0) (.all (.imp (.mem 0 1) p))),
   .allI (.impI (isEmpty 0) (.allI (.impI (.mem 0 1)
     (.absurd p (.impE (.allE 0 (.hyp 1)) (.hyp 0)))))))

/-- ∃ u, u is a unit set. Pair the empty set with itself. -/
def unitExists : Certificate :=
  (.ex (isUnit 0),
   -- Under z, c, e the pairing law is z ∈ c ↔ (z = e ∨ z = e).
   let law := Proof.allE 0 (.hyp 1)
   let transport := Proof.eqSubst (isEmpty 0) (symm 0 (.hyp 0)) (.hyp 3)
   let forward := Proof.impI (.mem 0 1) (.orE (.impE (.andL law) (.hyp 0)) transport transport)
   let same := Proof.impE (.impE (.allE 2 (.allE 0 emptyUnique.2)) (.hyp 0)) (.hyp 2)
   let backward := Proof.impI (isEmpty 0) (.impE (.andR law) (.orL (.eq 0 2) same))
   .exE (.ex (isUnit 0)) emptyExists.2
     (.exE (.ex (isUnit 0)) (.allE 0 (.allE 0 (.ax .pairing)))
       (.exI (isUnit 0) 0 (.allI (.andI forward backward)))))

/-- ∀ u v, both unit sets → u = v. -/
def unitUnique : Certificate :=
  (.all (.all (.imp (isUnit 1) (.imp (isUnit 0) (.eq 1 0)))),
   let across := fun i j => Proof.impE (.andR (.allE 0 (.hyp j)))
     (.impE (.andL (.allE 0 (.hyp i))) (.hyp 0))
   .allI (.allI (.impI (isUnit 1) (.impI (isUnit 0)
     (.impE (.allE 0 (.allE 1 (.ax .extensionality)))
       (.allI (.andI (.impI (.mem 0 2) (across 2 1)) (.impI (.mem 0 1) (across 1 2)))))))))

/-- ∀ e u, e is empty → u is a unit set → e ∈ u. -/
def unitStar : Certificate :=
  (.all (.all (.imp (isEmpty 1) (.imp (isUnit 0) (.mem 1 0)))),
   .allI (.allI (.impI (isEmpty 1) (.impI (isUnit 0)
     (.impE (.andR (.allE 1 (.hyp 0))) (.hyp 1))))))

/-- ∀ e u, e is empty → u is a unit set → ∀ x ∈ u, e = x. -/
def unitEta : Certificate :=
  (.all (.all (.imp (isEmpty 1) (.imp (isUnit 0) (.all (.imp (.mem 0 1) (.eq 2 0)))))),
   .allI (.allI (.impI (isEmpty 1) (.impI (isUnit 0) (.allI (.impI (.mem 0 1)
     (.impE (.impE (.allE 0 (.allE 2 emptyUnique.2)) (.hyp 2))
       (.impE (.andL (.allE 0 (.hyp 1))) (.hyp 0)))))))))

/-- ∀ e u, e is empty → u is a unit set → P(e) → ∀ x ∈ u, P(x).
In P the variables are x, u, e, then parameters. -/
def unitElim (p : Formula) : Certificate :=
  (.all (.all (.imp (isEmpty 1) (.imp (isUnit 0) (.imp (p.inst 1) (.all (.imp (.mem 0 1) p)))))),
   let same := Proof.impE (.allE 0 (.impE (.impE (.allE 1 (.allE 2 unitEta.2)) (.hyp 3)) (.hyp 2)))
     (.hyp 0)
   .allI (.allI (.impI (isEmpty 1) (.impI (isUnit 0) (.impI (p.inst 1) (.allI (.impI (.mem 0 1)
     (.eqSubst (p.ren (liftRen Nat.succ)) same (.hyp 1)))))))))

theorem emptyExists_derivation : Derives .izf [] emptyExists.1 :=
  check_derives (d := emptyExists.2) rfl

theorem emptyUnique_derivation : Derives .izf [] emptyUnique.1 :=
  check_derives (d := emptyUnique.2) rfl

theorem unitExists_derivation : Derives .izf [] unitExists.1 :=
  check_derives (d := unitExists.2) rfl

theorem unitUnique_derivation : Derives .izf [] unitUnique.1 :=
  check_derives (d := unitUnique.2) rfl

theorem unitStar_derivation : Derives .izf [] unitStar.1 :=
  check_derives (d := unitStar.2) rfl

theorem unitEta_derivation : Derives .izf [] unitEta.1 :=
  check_derives (d := unitEta.2) rfl

/-- The elimination rule of the empty type, for every P. It needs no set axiom. -/
theorem emptyElim_derivation (p : Formula) : Derives .logic [] (emptyElim p).1 :=
  .allI (.impI (.allI (.impI (.absurd
    (.impE (.allE (p := neg (.mem 0 2)) 0 (.hyp (.tail _ (.head _)))) (.hyp (.head _)))))))

/-- The elimination rule of the unit type, for every P. -/
theorem unitElim_derivation (p : Formula) : Derives .izf [] (unitElim p).1 := by
  refine .allI (.allI (.impI (.impI (.impI (.allI (.impI ?_))))))
  -- The context is x, u, e. The hypotheses are x ∈ u, P(e), u unit and e empty.
  let Γ := [.mem 0 1, (p.inst 1).shift, isUnit 1, isEmpty 2]
  have member : Derives .izf Γ (.mem 0 1) := .hyp (.head _)
  have star : Derives .izf Γ (p.inst 1).shift := .hyp (.tail _ (.head _))
  have unit : Derives .izf Γ (isUnit 1) := .hyp (.tail _ (.tail _ (.head _)))
  have empty : Derives .izf Γ (isEmpty 2) := .hyp (.tail _ (.tail _ (.tail _ (.head _))))
  have eta : Derives .izf Γ unitEta.1 := unitEta_derivation.widen fun _ h => nomatch h
  have eta : Derives .izf Γ (.imp (isEmpty 2) (.imp (isUnit 1) (.all (.imp (.mem 0 2) (.eq 3 0))))) :=
    .allE 1 (.allE 2 eta)
  have same : Derives .izf Γ (.eq 2 0) :=
    .impE (.allE (p := .imp (.mem 0 2) (.eq 3 0)) 0 (.impE (.impE eta empty) unit)) member
  have result : Derives .izf Γ ((p.ren (liftRen Nat.succ)).inst 0) :=
    .eqSubst _ same ((skip_inst_succ p 1).symm ▸ star)
  rw [skip_inst] at result
  exact result

/-- Two readable instances with an outer parameter a. The empty set is a
subset of every set. A set containing the empty set contains the unit set. -/
def emptySubset : Certificate :=
  let c := emptyElim (.mem 0 2)
  (.all c.1, .allI c.2)

def unitSubset : Certificate :=
  let c := unitElim (.mem 0 3)
  (.all c.1, .allI c.2)

def certificates : List (String × Certificate) :=
  [("emptyExists", emptyExists), ("emptyUnique", emptyUnique), ("emptySubset", emptySubset),
   ("unitExists", unitExists), ("unitUnique", unitUnique), ("unitStar", unitStar),
   ("unitEta", unitEta), ("unitSubset", unitSubset)]

end Encoding
end Lean2ZFC.IZF
