import Lean2ZFC.PureZFC.Check
import Lean2ZFC.PureZFC.Derivable

/-!
# Guarantee A: soundness of `checkZFC` (spec §1.3)

Every step of an accepted certificate is an entailment of the reference calculus `Entails`, hence
the root statement is derivable in `PureZF` (policy `.zfOnly`) resp. `PureZFC` (policy `.zfc`).
-/

namespace Lean2ZFC.PureZFC

/-- The meaning of a sequent. The `depth` field is only bookkeeping for the checker. -/
def Sequent.Holds (policy : ChoicePolicy) (s : Sequent) : Prop :=
  Entails (theoryOf policy) s.hyps s.concl

theorem need_ok {b : Bool} {e : CheckError} {u : Unit} (h : need b e = .ok u) : b = true := by
  cases b
  · simp [need, throw, throwThe, MonadExceptOf.throw] at h
  · rfl

theorem premise_ok {cert : ZFCCert} {k p : Nat} {q : Sequent}
    (h : premise cert k p = .ok q) : p < k ∧ ∃ st, cert[p]? = some st ∧ st.seq = q := by
  unfold premise at h
  split at h
  · rename_i hp
    refine ⟨hp, ?_⟩
    split at h
    · rename_i st hst
      exact ⟨st, hst, by simpa [pure, Except.pure] using h⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem bind_ok {α β : Type} {x : Except CheckError α} {f : α → Except CheckError β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem subset_mem {l l' : List Formula} (h : subset l l' = true) : ∀ ψ, ψ ∈ l → ψ ∈ l' := by
  simpa only [subset, List.all_eq_true, List.contains_iff_mem] using h

theorem map_shift_pred (l : List Formula) :
    (l.map (Formula.shift 0 1)).map (Formula.ren (fun i => i - 1)) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left (fun φ _ => Formula.shift_ren_pred φ)

theorem checkStep_sound {policy : ChoicePolicy} {cert : ZFCCert} {k : Nat} {st : CertStep}
    (prev : ∀ (p : Nat) (st' : CertStep), p < k → cert[p]? = some st' → st'.seq.Holds policy)
    (h : checkStep policy cert k st = .ok ()) : st.seq.Holds policy := by
  have prem : ∀ {p q}, premise cert k p = .ok q → Entails (theoryOf policy) q.hyps q.concl := by
    intro p q hq
    obtain ⟨hp, st', hst', rfl⟩ := premise_ok hq
    exact prev p st' hp hst'
  obtain ⟨rule, ⟨d, hyps, concl⟩⟩ := st
  unfold Sequent.Holds
  unfold checkStep at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases rule with
  | hyp =>
    have := need_ok h
    simp only [beq_iff_eq] at this
    subst this
    exact .hyp (List.mem_singleton.2 rfl)
  | weaken p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, rfl⟩, hs⟩ := this
    exact (prem hq).weaken (subset_mem hs)
  | mp p r =>
    obtain ⟨q1, hq1, h⟩ := bind_ok h
    obtain ⟨q2, hq2, h⟩ := bind_ok h
    split at h
    · rename_i a b hab
      have := need_ok h
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩, h4⟩ := this
      have e1 := (prem hq1).weaken (subset_mem h1)
      have e2 := (prem hq2).weaken (subset_mem h2)
      rw [hab] at e1
      rw [h3] at e2
      simp only at h4 ⊢
      rw [h4]
      exact .impE e1 e2
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | impIntro p φ =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, rfl⟩, rfl⟩ := this
    refine .impI ((prem hq).weaken (fun ψ hψ => ?_))
    by_cases e : ψ = φ
    · subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hψ, by simp [e]⟩)
  | exFalso p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, rfl⟩, h2⟩ := this
    have e := prem hq
    rw [h2] at e
    exact e.exFalso
  | dne p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, rfl⟩, h2⟩ := this
    have e := prem hq
    rw [h2] at e
    exact .dne e
  | allIntro p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    split at h
    · rename_i φ hφ
      obtain ⟨_, h1, h2⟩ := bind_ok h
      have h1 := need_ok h1
      have h2 := need_ok h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 hφ
      have e := prem hq
      rw [h1.2, h2] at e
      simp only
      rw [hφ]
      exact .allI e
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | allElim p v =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    split at h
    · rename_i φ hφ
      have := need_ok h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨⟨⟨_, rfl⟩, _⟩, rfl⟩ := this
      have e := prem hq
      rw [hφ] at e
      exact .allE v e
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | eqRefl =>
    dsimp only at h
    split at h
    · have := need_ok h
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨_, rfl⟩ := this
      exact .eqRefl _
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | eqSubst φ i j =>
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨_, rfl⟩ := this
    refine .impI (.impI (.eqSubst φ i j (.hyp ?_) (.hyp ?_)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_self ..
  | liftDepth p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, rfl⟩, rfl⟩ := this
    have e := (prem hq).ren (theoryOf_ren policy) (fun i => i + 1)
    simp only
    rw [Formula.shift_eq, show Formula.shift 0 1 = Formula.ren (fun i => i + 1) from
      funext Formula.shift_eq]
    exact e
  | dropDepth p =>
    obtain ⟨q, hq, h⟩ := bind_ok h
    have := need_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, h1⟩, h2⟩ := this
    have e := (prem hq).ren (theoryOf_ren policy) (fun i => i - 1)
    rw [h1, h2, map_shift_pred, Formula.shift_ren_pred] at e
    exact e
  | ax a =>
    obtain ⟨_, _, h⟩ := bind_ok h
    split at h
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hc
      obtain ⟨_, hs, h⟩ := bind_ok h
      have hs := need_ok hs
      have h := need_ok h
      simp only [beq_iff_eq] at h
      subst h
      refine .ax ⟨a, ?_, ?_, rfl⟩
      · intro hu
        cases policy with
        | zfc => rfl
        | zfOnly => simp [hu] at hc
      · cases a <;> simp_all [ZFAxiom.sideOK]

theorem checkFrom_sound {policy : ChoicePolicy} {cert : ZFCCert} :
    ∀ (fuel k : Nat), k + fuel = cert.size →
      (∀ (p : Nat) (st : CertStep), p < k → cert[p]? = some st → st.seq.Holds policy) →
      checkFrom policy cert fuel k = .ok () →
      ∀ (p : Nat) (st : CertStep), cert[p]? = some st → st.seq.Holds policy := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk prev _ p st hst
    refine prev p st ?_ hst
    have := (Array.getElem?_eq_some_iff.1 hst).1
    omega
  | succ fuel ih =>
    intro k hk prev h
    unfold checkFrom at h
    split at h
    · rename_i hn
      have := Array.getElem?_eq_none_iff.1 hn
      omega
    · rename_i st hst
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i u hstep
        have hk' := checkStep_sound prev hstep
        refine ih (k + 1) (by omega) ?_ h
        intro p st' hp hst'
        by_cases e : p = k
        · subst e
          rw [hst] at hst'
          cases hst'
          exact hk'
        · exact prev p st' (by omega) hst'

/-- **Guarantee A.** A certificate accepted under `policy` proves its statement in `PureZF`
(for `.zfOnly`) resp. `PureZFC` (for `.zfc`). -/
theorem checkZFC_sound (policy : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) :
    checkZFC policy cert stmt = true → Derivable (theoryOf policy) stmt := by
  intro h
  unfold checkZFC at h
  split at h
  · rename_i u hd
    unfold checkZFCDiag at hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    split at hd
    · simp [throw, throwThe, MonadExceptOf.throw] at hd
    · rename_i last hlast
      obtain ⟨_, hs, hr⟩ := bind_ok hd
      have hr := need_ok hr
      simp only [beq_iff_eq] at hr
      have := checkFrom_sound cert.size 0 (by omega) (fun p st hp _ => absurd hp (by omega)) hs
        (cert.size - 1) last (by rw [← hlast, Array.back?])
      unfold Sequent.Holds at this
      rw [hr] at this
      exact this
  · cases h

end Lean2ZFC.PureZFC
