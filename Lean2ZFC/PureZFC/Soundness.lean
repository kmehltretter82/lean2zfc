import Lean2ZFC.PureZFC.Semantics
import Lean2ZFC.PureZFC.Check

namespace Lean2ZFC.PureZFC

universe u

open Formula

inductive Theory where
  | PureZF
  | PureZFC
  deriving DecidableEq, Repr

def theoryOf : ChoicePolicy → Theory
  | .zfOnly => .PureZF
  | .zfc => .PureZFC

def theoryAllows : Theory → ZFAxiom → Bool
  | .PureZF, .choice => false
  | _, _ => true

def Structure.Models {M : Type u} (s : Structure M) (T : Theory) : Prop :=
  ∀ a, theoryAllows T a → ∀ ρ, s.eval a.formula ρ

inductive Derivable (T : Theory) : Sequent → Prop where
  | hyp (d : Nat) (φ : Formula) : Derivable T ⟨d, [φ], φ⟩
  | weaken {d : Nat} {hyps hyps' : List Formula} {φ : Formula}
    (h : Derivable T ⟨d, hyps, φ⟩) (hsub : ∀ ψ ∈ hyps, ψ ∈ hyps') :
    Derivable T ⟨d, hyps', φ⟩
  | mp {d : Nat} {hyps : List Formula} {φ ψ : Formula}
    (h₁ : Derivable T ⟨d, hyps, .imp φ ψ⟩) (h₂ : Derivable T ⟨d, hyps, φ⟩) :
    Derivable T ⟨d, hyps, ψ⟩
  | impIntro {d : Nat} {hyps : List Formula} {φ ψ : Formula}
    (h : Derivable T ⟨d, hyps, ψ⟩) :
    Derivable T ⟨d, hyps.filter (fun η => η != φ), .imp φ ψ⟩
  | exFalso {d : Nat} {hyps : List Formula} {φ : Formula}
    (h : Derivable T ⟨d, hyps, .bot⟩) : Derivable T ⟨d, hyps, φ⟩
  | dne {d : Nat} {hyps : List Formula} {φ : Formula}
    (h : Derivable T ⟨d, hyps, .neg (.neg φ)⟩) : Derivable T ⟨d, hyps, φ⟩
  | allIntro {d : Nat} {hyps : List Formula} {φ : Formula}
    (h : Derivable T ⟨d + 1, hyps.map (Formula.shift 0 1), φ⟩) :
    Derivable T ⟨d, hyps, .all φ⟩
  | allElim {d : Nat} {hyps : List Formula} {φ : Formula} {v : Nat}
    (h : Derivable T ⟨d, hyps, .all φ⟩) (hv : v < d) :
    Derivable T ⟨d, hyps, φ.inst v⟩
  | eqRefl (d i : Nat) : Derivable T ⟨d, [], .eq i i⟩
  | eqSubst {d i j : Nat} (φ : Formula) (hi : i < d) (hj : j < d)
    (hw : φ.wfAt (d + 1)) :
    Derivable T ⟨d, [], .imp (.eq i j) (.imp (φ.inst i) (φ.inst j))⟩
  | liftDepth {d : Nat} {hyps : List Formula} {φ : Formula}
    (h : Derivable T ⟨d, hyps, φ⟩) :
    Derivable T ⟨d + 1, hyps.map (Formula.shift 0 1), φ.shift 0 1⟩
  | dropDepth {d : Nat} {hyps : List Formula} {φ : Formula}
    (h : Derivable T ⟨d + 1, hyps.map (Formula.shift 0 1), φ.shift 0 1⟩) :
    Derivable T ⟨d, hyps, φ⟩
  | ax {d : Nat} (a : ZFAxiom) (ha : theoryAllows T a) (hs : a.sideOK d)
    (hw : a.formula.wfAt d) : Derivable T ⟨d, [], a.formula⟩

namespace Derivable

theorem sound {M : Type u} [Nonempty M] {s : Structure M} {T : Theory} {q : Sequent}
    (d : Derivable T q) (hm : s.Models T) :
    ∀ ρ, (∀ φ ∈ q.hyps, s.eval φ ρ) → s.eval q.concl ρ := by
  induction d with
  | hyp d φ =>
    intro ρ hρ
    exact hρ φ (by simp)
  | weaken h hsub ih =>
    intro ρ hρ
    apply ih
    intro φ hφ
    exact hρ φ (hsub φ hφ)
  | mp h₁ h₂ ih₁ ih₂ =>
    intro ρ hρ
    exact ih₁ ρ hρ (ih₂ ρ hρ)
  | @impIntro d hyps φ ψ h ih =>
    intro ρ hρ hφ
    apply ih ρ
    intro η hη
    by_cases heq : η = φ
    · subst η
      exact hφ
    · apply hρ η
      rw [List.mem_filter]
      exact ⟨hη, by simp [heq]⟩
  | exFalso h ih =>
    intro ρ hρ
    exact False.elim (ih ρ hρ)
  | dne h ih =>
    intro ρ hρ
    exact Classical.not_not.mp (ih ρ hρ)
  | allIntro h ih =>
    intro ρ hρ x
    apply ih (Structure.cons x ρ)
    intro ψ hψ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hψ
    exact (s.eval_shift_zero η x ρ).mpr (hρ η hη)
  | @allElim d hyps φ v h hv ih =>
    intro ρ hρ
    exact (s.eval_inst φ v ρ).mpr (ih ρ hρ (ρ v))
  | eqRefl d i =>
    intro ρ hρ
    rfl
  | @eqSubst d i j φ hi hj hw =>
    intro ρ hρ hej hφ
    have h := (s.eval_inst φ i ρ).mp hφ
    have he : Structure.cons (ρ i) ρ = Structure.cons (ρ j) ρ := by rw [hej]
    rw [he] at h
    exact (s.eval_inst φ j ρ).mpr h
  | @liftDepth d hyps φ h ih =>
    intro ρ hρ
    apply (s.eval_shift_zero_tail φ ρ).mpr
    apply ih (Structure.tail ρ)
    intro η hη
    apply (s.eval_shift_zero_tail η ρ).mp
    apply hρ
    exact List.mem_map.mpr ⟨η, hη, rfl⟩
  | @dropDepth d hyps φ h ih =>
    intro ρ hρ
    let x : M := Classical.choice inferInstance
    have h' := ih (Structure.cons x ρ) (by
      intro ψ hψ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hψ
      exact (s.eval_shift_zero η x ρ).mpr (hρ η hη))
    exact (s.eval_shift_zero φ x ρ).mp h'
  | ax a ha hs hw =>
    intro ρ hρ
    exact hm a ha ρ

end Derivable

theorem need_ok {b : Bool} {e : CheckError} (h : need b e = .ok ()) : b = true := by
  cases b <;> simp [need, Pure.pure, Except.pure] at h ⊢

theorem need_pair_ok {b₁ b₂ : Bool} {e₁ e₂ : CheckError}
    (h : (do need b₁ e₁; need b₂ e₂) = .ok ()) : b₁ = true ∧ b₂ = true := by
  cases h₁ : need b₁ e₁ with
  | error e => simp [h₁, Bind.bind, Except.bind] at h
  | ok =>
    rw [h₁] at h
    exact ⟨need_ok h₁, need_ok h⟩

theorem premise_derivable {policy : ChoicePolicy} {cert : ZFCCert} {k p : Nat} {q : Sequent}
    (h : premise cert k p = .ok q)
    (ih : ∀ r, r < k → ∀ ps, cert[r]? = some ps → Derivable (theoryOf policy) ps.seq) :
    Derivable (theoryOf policy) q := by
  by_cases hpk : p < k
  · cases hcert : cert[p]? with
    | none => simp [premise, hpk, hcert] at h
    | some ps =>
      have heq : ps.seq = q := by simpa [premise, hpk, hcert, Pure.pure, Except.instMonad, Except.pure] using h
      rw [← heq]
      exact ih p hpk ps hcert
  · simp [premise, hpk] at h

theorem theoryAllows_of_not_forbidden {policy : ChoicePolicy} {a : ZFAxiom}
    (h : ¬(a.usesChoice && policy == .zfOnly) = true) :
    theoryAllows (theoryOf policy) a := by
  cases policy <;> cases a <;>
    simp_all [theoryOf, theoryAllows, ZFAxiom.usesChoice]

theorem checkStep_sound {policy : ChoicePolicy} {cert : ZFCCert} {k : Nat} {st : CertStep}
    (h : checkStep policy cert k st = .ok ())
    (ih : ∀ p, p < k → ∀ ps, cert[p]? = some ps → Derivable (theoryOf policy) ps.seq) :
    Derivable (theoryOf policy) st.seq := by
  cases hw : need st.seq.wf (.illFormedSequent k) with
  | error e => simp [checkStep, hw, Bind.bind, Except.bind] at h
  | ok =>
    have hwf := need_ok hw
    cases st with | mk rule seq =>
    cases seq with | mk depth hyps concl =>
    cases rule <;>
      simp only [checkStep, hw, Bind.bind, Except.bind] at h
    case hyp =>
      have hc := need_ok h
      simp at hc
      subst hyps
      exact .hyp _ _
    case weaken p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hqc, hsub⟩
        subst_vars
        exact .weaken hq hsub
    case mp p r =>
      cases hp₁ : premise cert k p with
      | error e => simp [hp₁] at h
      | ok q₁ =>
        simp only [hp₁] at h
        have hq₁ := premise_derivable hp₁ ih
        cases hp₂ : premise cert k r with
        | error e => simp [hp₂] at h
        | ok q₂ =>
          simp only [hp₂] at h
          have hq₂ := premise_derivable hp₂ ih
          cases q₁ with | mk q₁d q₁h q₁c =>
          cases q₂ with | mk q₂d q₂h q₂c =>
          simp only at h
          cases q₁c with
          | imp a b =>
            simp only at h
            have hc := need_ok h
            simp [and_assoc] at hc
            rcases hc with ⟨h₁d, h₂d, h₁h, h₂h, h₂c, hc⟩
            subst_vars
            exact .mp hq₁ hq₂
          | mem i j => simp at h
          | eq i j => simp at h
          | bot => simp at h
          | all φ => simp at h
    case impIntro p φ =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hh, hc⟩
        subst_vars
        exact .impIntro hq
    case exFalso p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hqh, hqc⟩
        subst_vars
        exact .exFalso hq
    case dne p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hqh, hqc⟩
        subst_vars
        exact .dne hq
    case allIntro p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        cases q with | mk qd qh qc =>
        cases concl with
        | all φ =>
          simp only at h
          have hc := need_pair_ok h
          simp [and_assoc] at hc
          rcases hc with ⟨hqd, hqc, hqh⟩
          subst_vars
          exact .allIntro hq
        | mem i j => simp at h
        | eq i j => simp at h
        | bot => simp at h
        | imp a b => simp at h
    case allElim p v =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        cases q with | mk qd qh qc =>
        cases qc with
        | all φ =>
          simp only at h
          have hc := need_ok h
          simp [and_assoc] at hc
          rcases hc with ⟨hqd, hqh, hv, hc⟩
          subst_vars
          exact .allElim hq hv
        | mem i j => simp at h
        | eq i j => simp at h
        | bot => simp at h
        | imp a b => simp at h
    case eqRefl =>
      cases concl with
      | eq i j =>
        simp only at h
        have hc := need_ok h
        simp at hc
        rcases hc with ⟨hh, hij⟩
        subst_vars
        exact .eqRefl _ _
      | mem i j => simp at h
      | bot => simp at h
      | imp a b => simp at h
      | all φ => simp at h
    case eqSubst φ i j =>
      have hc := need_ok h
      simp [and_assoc] at hc
      rcases hc with ⟨hh, hi, hj, hwφ, hc⟩
      subst_vars
      exact .eqSubst φ hi hj hwφ
    case liftDepth p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hh, hc⟩
        subst_vars
        exact .liftDepth hq
    case dropDepth p =>
      cases hp : premise cert k p with
      | error e => simp [hp] at h
      | ok q =>
        simp only [hp] at h
        have hq := premise_derivable hp ih
        have hc := need_ok h
        simp [and_assoc] at hc
        cases q with | mk qd qh qc =>
        simp at hc
        rcases hc with ⟨hqd, hqh, hqc⟩
        subst_vars
        exact .dropDepth hq
    case ax a =>
    cases hh : need hyps.isEmpty (.ruleMismatch k "axiom") with
    | error e => simp [hh] at h
    | ok =>
      rw [hh] at h
      simp only at h
      have hh' := need_ok hh
      by_cases hchoice : (a.usesChoice && policy == .zfOnly) = true
      · simp [hchoice] at h
      · simp [hchoice] at h
        have hc := need_pair_ok h
        have ha := theoryAllows_of_not_forbidden hchoice
        rcases hc with ⟨hs, hc⟩
        simp at hh' hc
        subst hyps
        subst concl
        have hw : a.formula.wfAt depth := by simpa [Sequent.wf] using hwf
        exact .ax a ha hs hw

theorem checkSteps_sound {policy : ChoicePolicy} {cert : ZFCCert} {n : Nat}
    (hn : n ≤ cert.size) (h : checkSteps policy cert n = .ok ()) :
    ∀ k, k < n → ∀ ps, cert[k]? = some ps → Derivable (theoryOf policy) ps.seq := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    cases hprev : checkSteps policy cert n with
    | error e => simp [checkSteps, hprev, Bind.bind, Except.bind] at h
    | ok =>
      have hn' : n < cert.size := by omega
      have hstep : checkStep policy cert n cert[n]! = .ok () := by
        simpa [checkSteps, hprev, Bind.bind, Except.bind, Pure.pure, Except.pure] using h
      have hprev' := ih (by omega) hprev
      intro k hk ps hps
      by_cases hkn : k < n
      · exact hprev' k hkn ps hps
      · have hkeq : k = n := by omega
        subst k
        have hlast := checkStep_sound hstep (fun p hp qs hqs => hprev' p hp qs hqs)
        rw [Array.getElem?_eq_getElem hn'] at hps
        cases hps
        rw [getElem!_pos cert n hn'] at hlast
        exact hlast

theorem checkZFC_sound (policy : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) :
    checkZFC policy cert stmt = true → Derivable (theoryOf policy) ⟨0, [], stmt⟩ := by
  intro h
  cases hd : checkZFCDiag policy cert stmt with
  | error e => simp [checkZFC, hd] at h
  | ok =>
    cases hstmt : need (stmt.wfAt 0) .statementNotClosed with
    | error e => simp [checkZFCDiag, hstmt, Bind.bind, Except.bind] at hd
    | ok =>
      cases hback : cert.back? with
      | none => simp [checkZFCDiag, hstmt, hback, Bind.bind, Except.bind] at hd
      | some last =>
        rw [checkZFCDiag, hstmt, hback] at hd
        cases hsteps : checkSteps policy cert cert.size with
        | error e => simp [hsteps, Bind.bind, Except.bind] at hd
        | ok =>
          rw [hsteps] at hd
          have hroot : last.seq = ⟨0, [], stmt⟩ := by simpa using need_ok hd
          have hindex : cert[cert.size - 1]? = some last := by
            rw [← Array.back?_eq_getElem?]
            exact hback
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hindex
          have hlast := checkSteps_sound (policy := policy) (cert := cert)
            (n := cert.size) (Nat.le_refl _) hsteps (cert.size - 1) (by omega) last hindex
          rw [hroot] at hlast
          exact hlast

end Lean2ZFC.PureZFC
