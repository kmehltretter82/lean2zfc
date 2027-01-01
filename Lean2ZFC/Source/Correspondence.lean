import Lean2ZFC.Source.Read
import Lean2ZFC.Compile.Compile

/-!
# Source correspondence and the composed, per-run guarantee

The relation is with the structural reading of the target's *type* in the supplied
snapshot. This module imports neither the proof lowerer nor the examples. The
environment-to-snapshot boundary and the meaning of the structural reading are
review obligations. No claim is made about the provenance of an arbitrary snapshot.
-/

namespace Lean2ZFC.Source
open Lean ZLeanCore PureZFC

deriving instance DecidableEq for ConstDecl

/-- Kernel theorems are closed. Every parameter and premise therefore occurs in
the proposition itself. Exact environment equality includes types and bodies. -/
def Corresponds (s : SourceSnapshot) (name : Name) (E : CoreEnv) (Γ : List CoreTy)
    (Ξ : List CoreProp) (p : CoreProp) (limits : Limits := {}) : Prop :=
  ∃ r, readStatement s limits = .ok r ∧ name = s.target.name ∧
    E = r.env ∧ Γ = [] ∧ Ξ = [] ∧ p = r.conclusion

private def sameDefs : CoreEnv → List ConstDecl → Bool
  | [], [] => true
  | .const c :: es, d :: ds => decide (c = d) && sameDefs es ds
  | _, _ => false

private theorem sameDefs_sound : ∀ (E : CoreEnv) (ds : List ConstDecl),
    sameDefs E ds = true → E = ds.map EnvEntry.const
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | .const _ :: _, [], h => nomatch h
  | .thm _ :: _, [], h => nomatch h
  | .thm _ :: _, _ :: _, h => nomatch h
  | .const _ :: es, _ :: ds, h =>
    let pair := Bool.and_eq_true_iff.mp h
    congr (congrArg (fun a => List.cons (EnvEntry.const a)) (of_decide_eq_true pair.1))
      (sameDefs_sound es ds pair.2)

def checkCorrespondence (s : SourceSnapshot) (name : Name) (E : CoreEnv) (Γ : List CoreTy)
    (Ξ : List CoreProp) (p : CoreProp) (limits : Limits := {}) : Bool :=
  match readStatement s limits with
  | .error _ => false
  | .ok r => sameDefs E r.defs &&
      decide (name = s.target.name ∧ Γ = [] ∧ Ξ = [] ∧ p = r.conclusion)

theorem checkCorrespondence_sound {s : SourceSnapshot} {name : Name} {E : CoreEnv}
    {Γ : List CoreTy} {Ξ : List CoreProp} {p : CoreProp} {limits : Limits}
    (h : checkCorrespondence s name E Γ Ξ p limits = true) :
    Corresponds s name E Γ Ξ p limits := by
  unfold checkCorrespondence at h
  split at h
  case h_2 r heq =>
    exact
      let pair := Bool.and_eq_true_iff.mp h
      let eqs := of_decide_eq_true pair.2
      ⟨r, heq, eqs.1, sameDefs_sound E r.defs pair.1, eqs.2⟩
  exact nomatch h

/-- Accept a candidate only after replaying the source reading, all core checks
and the target checker. A compiler failure produces no certificate. -/
def certifySource (s : SourceSnapshot) (name : Name) (r : Statement) (d : CoreDeriv)
    (limits : Limits := {}) (policy : ChoicePolicy := .zfOnly) : Except String Output :=
  if checkCorrespondence s name r.env [] [] r.conclusion limits then
    certify policy r.env [] [] d r.conclusion
  else .error "source statement or definitions do not match"

private theorem accepted {x : Except String Output} {o : Output} :
    ∀ b : Bool, (if b then x else .error "source statement or definitions do not match") = .ok o →
      b = true ∧ x = .ok o
  | true, h => ⟨rfl, h⟩
  | false, h => nomatch h

/-- The result concerns the canonical reading of the snapshot, independently of
which candidate or derivation the lowerer supplied. -/
theorem certifySource_sound {s : SourceSnapshot} {name : Name} {r : Statement}
    {d : CoreDeriv} {limits : Limits} {o : Output} {policy : ChoicePolicy}
    (h : certifySource s name r d limits policy = .ok o) :
    ∃ src, readStatement s limits = .ok src ∧ name = s.target.name ∧
      r.env = src.env ∧ r.conclusion = src.conclusion ∧
      o.statement = closeAllParams src.env [] [] src.conclusion ∧
      Derivable (theoryOf policy) (closeAllParams src.env [] [] src.conclusion) :=
  let ok := accepted (x := certify policy r.env [] [] d r.conclusion)
    (checkCorrespondence s name r.env [] [] r.conclusion limits) h
  let ⟨src, hr, hn, he, _, _, hp⟩ := checkCorrespondence_sound ok.1
  let checked := certify_sound ok.2
  let eq : closeAllParams r.env [] [] r.conclusion = closeAllParams src.env [] [] src.conclusion :=
    congr (congrArg (fun E => closeAllParams E [] []) he) hp
  ⟨src, hr, hn, he, hp, checked.1.trans eq, eq ▸ checked.2⟩

end Lean2ZFC.Source
