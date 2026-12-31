import Lean2ZFC.PureZFC.Axioms

/-!
# Derivability in `PureZF` / `PureZFC` (spec §1.3)

`Entails T Γ φ` is ordinary classical natural deduction for first-order logic with equality over
`{∈, =}`, with de Bruijn variables and *no* depth bookkeeping. It is the reference notion against
which the certificate checker is proved sound (`Lean2ZFC/PureZFC/Sound.lean`).

As a sanity check on this definition we also prove Tarskian soundness (`Entails.sound`): whatever is
derivable holds in every structure satisfying the theory. In particular pure logic is consistent.
-/

namespace Lean2ZFC

universe u

theorem liftRen_comp (f g : Nat → Nat) (i : Nat) :
    liftRen g (liftRen f i) = liftRen (fun j => g (f j)) i := by
  cases i <;> rfl

theorem liftRen_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) (i : Nat) :
    liftRen f i = liftRen g i := by
  cases i with
  | zero => rfl
  | succ n => simp [liftRen, h n]

namespace PureZFC

namespace Formula

/-! ### Renaming algebra -/

theorem ren_congr (φ : Formula) : ∀ {f g : Nat → Nat}, (∀ i, f i = g i) → φ.ren f = φ.ren g := by
  induction φ with
  | mem i j => intro f g h; simp [ren, h]
  | eq i j => intro f g h; simp [ren, h]
  | bot => intro f g h; rfl
  | imp φ ψ ih1 ih2 => intro f g h; simp [ren, ih1 h, ih2 h]
  | all φ ih => intro f g h; simp [ren, ih (liftRen_congr h)]

theorem ren_ren (φ : Formula) :
    ∀ (f g : Nat → Nat), (φ.ren f).ren g = φ.ren (fun i => g (f i)) := by
  induction φ with
  | mem i j => intro f g; rfl
  | eq i j => intro f g; rfl
  | bot => intro f g; rfl
  | imp φ ψ ih1 ih2 => intro f g; simp [ren, ih1, ih2]
  | all φ ih =>
    intro f g
    simp only [ren, ih]
    exact congrArg _ (ren_congr φ (liftRen_comp f g))

/-- Renamings that agree on the free variables give the same formula. -/
theorem ren_agree (φ : Formula) :
    ∀ {f g : Nat → Nat}, (∀ i, φ.occursFree i = true → f i = g i) → φ.ren f = φ.ren g := by
  induction φ with
  | mem i j => intro f g h; simp [ren, h i (by simp [occursFree]), h j (by simp [occursFree])]
  | eq i j => intro f g h; simp [ren, h i (by simp [occursFree]), h j (by simp [occursFree])]
  | bot => intro f g _; rfl
  | imp φ ψ ih1 ih2 =>
    intro f g h
    simp [ren, ih1 (fun i hi => h i (by simp [occursFree, hi])),
      ih2 (fun i hi => h i (by simp [occursFree, hi]))]
  | all φ ih =>
    intro f g h
    simp only [ren]
    refine congrArg _ (ih ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ n => simp [liftRen, h n (by simpa [occursFree] using hi)]

theorem ren_id (φ : Formula) : ∀ {f : Nat → Nat}, (∀ i, f i = i) → φ.ren f = φ := by
  induction φ with
  | mem i j => intro f h; simp [ren, h]
  | eq i j => intro f h; simp [ren, h]
  | bot => intro f h; rfl
  | imp φ ψ ih1 ih2 => intro f h; simp [ren, ih1 h, ih2 h]
  | all φ ih =>
    intro f h
    simp only [ren]
    refine congrArg _ (ih ?_)
    intro i
    cases i <;> simp [liftRen, h]

/-- A formula is fixed by renamings that only move indices outside its scope. -/
theorem ren_wfAt (φ : Formula) :
    ∀ {d : Nat} {f : Nat → Nat}, φ.wfAt d = true → (∀ i, i < d → f i = i) → φ.ren f = φ := by
  induction φ with
  | mem i j => intro d f h hf; simp [wfAt] at h; simp [ren, hf _ h.1, hf _ h.2]
  | eq i j => intro d f h hf; simp [wfAt] at h; simp [ren, hf _ h.1, hf _ h.2]
  | bot => intro d f h hf; rfl
  | imp φ ψ ih1 ih2 => intro d f h hf; simp [wfAt] at h; simp [ren, ih1 h.1 hf, ih2 h.2 hf]
  | all φ ih =>
    intro d f h hf
    simp only [ren]
    refine congrArg _ (ih (d := d + 1) h ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ n => simp [liftRen, hf n (by omega)]

theorem occursFree_ren (φ : Formula) :
    ∀ {f : Nat → Nat} {k : Nat}, (φ.ren f).occursFree k = true →
      ∃ i, φ.occursFree i = true ∧ f i = k := by
  induction φ with
  | mem i j =>
    intro f k h
    simp [ren, occursFree] at h
    rcases h with h | h
    · exact ⟨i, by simp [occursFree], h⟩
    · exact ⟨j, by simp [occursFree], h⟩
  | eq i j =>
    intro f k h
    simp [ren, occursFree] at h
    rcases h with h | h
    · exact ⟨i, by simp [occursFree], h⟩
    · exact ⟨j, by simp [occursFree], h⟩
  | bot => intro f k h; simp [ren, occursFree] at h
  | imp φ ψ ih1 ih2 =>
    intro f k h
    simp [ren, occursFree] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih1 h; exact ⟨i, by simp [occursFree, hi], e⟩
    · obtain ⟨i, hi, e⟩ := ih2 h; exact ⟨i, by simp [occursFree, hi], e⟩
  | all φ ih =>
    intro f k h
    simp only [ren, occursFree] at h
    obtain ⟨i, hi, e⟩ := ih h
    cases i with
    | zero => simp [liftRen] at e
    | succ n => exact ⟨n, by simpa [occursFree] using hi, by simpa [liftRen] using e⟩

theorem shift_eq (φ : Formula) : φ.shift 0 1 = φ.ren (fun i => i + 1) :=
  ren_congr φ (fun i => by simp)

theorem ren_shift (φ : Formula) (f : Nat → Nat) :
    (φ.shift 0 1).ren (liftRen f) = (φ.ren f).shift 0 1 := by
  simp only [shift_eq, ren_ren]
  exact ren_congr φ (fun _ => rfl)

theorem ren_inst (φ : Formula) (v : Nat) (f : Nat → Nat) :
    (φ.inst v).ren f = (φ.ren (liftRen f)).inst (f v) := by
  simp only [inst, ren_ren]
  refine ren_congr φ (fun i => ?_)
  cases i <;> simp [liftRen]

theorem ren_shift1 (φ : Formula) (f : Nat → Nat) :
    (φ.shift 1 1).ren (liftRen (liftRen f)) = (φ.ren (liftRen f)).shift 1 1 := by
  simp only [shift, ren_ren]
  refine ren_congr φ (fun i => ?_)
  cases i <;> simp [liftRen]

/-- Undo a shift by instantiating the unused variable. -/
theorem shift_ren_pred (φ : Formula) : (φ.shift 0 1).ren (fun i => i - 1) = φ := by
  simp only [shift_eq, ren_ren]
  exact ren_id φ (fun i => by simp)

/-! ### Defined connectives commute with renaming -/

@[simp] theorem ren_mem (i j) (f : Nat → Nat) : (mem i j).ren f = mem (f i) (f j) := rfl
@[simp] theorem ren_eq (i j) (f : Nat → Nat) : (eq i j).ren f = eq (f i) (f j) := rfl
@[simp] theorem ren_bot (f : Nat → Nat) : bot.ren f = bot := rfl
@[simp] theorem ren_imp (φ ψ : Formula) (f) : (imp φ ψ).ren f = imp (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_all (φ : Formula) (f) : (all φ).ren f = all (φ.ren (liftRen f)) := rfl
@[simp] theorem ren_neg (φ : Formula) (f) : (neg φ).ren f = neg (φ.ren f) := rfl
@[simp] theorem ren_conj (φ ψ : Formula) (f) : (conj φ ψ).ren f = conj (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_disj (φ ψ : Formula) (f) : (disj φ ψ).ren f = disj (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_biimp (φ ψ : Formula) (f) :
    (biimp φ ψ).ren f = biimp (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_ex (φ : Formula) (f) : (ex φ).ren f = ex (φ.ren (liftRen f)) := rfl
theorem ren_exu (φ : Formula) (f) : (exu φ).ren f = exu (φ.ren (liftRen f)) := by
  simp [exu, ren_shift1, liftRen]

end Formula

/-! ### Theories -/

/-- `ψ` is an instance of an axiom admitted by `policy`. Schema instances may contain parameters
(free variables); an axiom with parameters may be used, and generalized, in any context, i.e. it
stands for its universal closure. -/
def theoryOf (policy : ChoicePolicy) (ψ : Formula) : Prop :=
  ∃ a : ZFAxiom, (a.usesChoice = true → policy = .zfc) ∧
    (match a with
      | .separation φ => φ.occursFree 1 = false
      | .replacement φ => φ.occursFree 3 = false
      | _ => True) ∧
    ψ = a.formula

/-- Zermelo–Fraenkel set theory without Choice. -/
abbrev PureZF : Formula → Prop := theoryOf .zfOnly
/-- Zermelo–Fraenkel set theory with Choice. -/
abbrev PureZFC : Formula → Prop := theoryOf .zfc

/-- Classical natural deduction with equality. -/
inductive Entails (T : Formula → Prop) : List Formula → Formula → Prop
  | ax {Γ φ} : T φ → Entails T Γ φ
  | hyp {Γ φ} : φ ∈ Γ → Entails T Γ φ
  | impI {Γ φ ψ} : Entails T (φ :: Γ) ψ → Entails T Γ (.imp φ ψ)
  | impE {Γ φ ψ} : Entails T Γ (.imp φ ψ) → Entails T Γ φ → Entails T Γ ψ
  | dne {Γ φ} : Entails T Γ (.neg (.neg φ)) → Entails T Γ φ
  | allI {Γ φ} : Entails T (Γ.map (Formula.shift 0 1)) φ → Entails T Γ (.all φ)
  | allE {Γ φ} (v : Nat) : Entails T Γ (.all φ) → Entails T Γ (φ.inst v)
  | eqRefl {Γ} (i : Nat) : Entails T Γ (.eq i i)
  | eqSubst {Γ} (φ : Formula) (i j : Nat) :
      Entails T Γ (.eq i j) → Entails T Γ (φ.inst i) → Entails T Γ (φ.inst j)

/-- `φ` is a theorem of `T`. -/
def Derivable (T : Formula → Prop) (φ : Formula) : Prop := Entails T [] φ

theorem Entails.weaken {T Γ φ} (h : Entails T Γ φ) :
    ∀ {Δ}, (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → Entails T Δ φ := by
  induction h with
  | ax h => intro Δ _; exact .ax h
  | hyp h => intro Δ s; exact .hyp (s _ h)
  | impI _ ih =>
    intro Δ s
    refine .impI (ih ?_)
    intro ψ hψ
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (s _ hψ)
  | impE _ _ ih1 ih2 => intro Δ s; exact .impE (ih1 s) (ih2 s)
  | dne _ ih => intro Δ s; exact .dne (ih s)
  | allI _ ih =>
    intro Δ s
    refine .allI (ih ?_)
    intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    exact List.mem_map.2 ⟨χ, s _ hχ, rfl⟩
  | allE v _ ih => intro Δ s; exact .allE v (ih s)
  | eqRefl i => intro Δ _; exact .eqRefl i
  | eqSubst φ i j _ _ ih1 ih2 => intro Δ s; exact .eqSubst φ i j (ih1 s) (ih2 s)

theorem Entails.exFalso {T Γ φ} (h : Entails T Γ .bot) : Entails T Γ φ :=
  .dne (.impI (h.weaken (fun _ hψ => List.mem_cons_of_mem _ hψ)))

/-- A theory closed under renaming of free variables (parameters). -/
def RenClosed (T : Formula → Prop) : Prop := ∀ φ (f : Nat → Nat), T φ → T (φ.ren f)

theorem Entails.ren {T Γ φ} (hT : RenClosed T) (h : Entails T Γ φ) :
    ∀ f : Nat → Nat, Entails T (Γ.map (Formula.ren f)) (φ.ren f) := by
  induction h with
  | ax h => intro f; exact .ax (hT _ f h)
  | hyp h => intro f; exact .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  | impI _ ih => intro f; exact .impI (by simpa using ih f)
  | impE _ _ ih1 ih2 => intro f; exact .impE (by simpa using ih1 f) (ih2 f)
  | dne _ ih => intro f; exact .dne (by simpa using ih f)
  | @allI Γ φ _ ih =>
    intro f
    refine .allI ?_
    have := ih (liftRen f)
    simpa [List.map_map, Function.comp_def, Formula.ren_shift] using this
  | allE v _ ih =>
    intro f
    rw [Formula.ren_inst]
    exact .allE (f v) (by simpa using ih f)
  | eqRefl i => intro f; exact .eqRefl (f i)
  | eqSubst φ i j _ _ ih1 ih2 =>
    intro f
    rw [Formula.ren_inst]
    refine .eqSubst _ (f i) (f j) (by simpa using ih1 f) ?_
    have := ih2 f
    rwa [Formula.ren_inst] at this

/-! ### `ZF` and `ZFC` are closed under renaming parameters -/

theorem theoryOf_ren (policy : ChoicePolicy) : RenClosed (theoryOf policy) := by
  rintro φ f ⟨a, hc, hs, rfl⟩
  cases a with
  | separation φ =>
    refine ⟨.separation (φ.ren (liftRen (liftRen (liftRen f)))), by simp [ZFAxiom.usesChoice], ?_, ?_⟩
    · simp only
      cases h : (φ.ren (liftRen (liftRen (liftRen f)))).occursFree 1 with
      | false => rfl
      | true =>
        obtain ⟨i, hi, e⟩ := Formula.occursFree_ren φ h
        match i with
        | 0 => simp [liftRen] at e
        | 1 => simp only at hs; rw [hs] at hi; cases hi
        | i + 2 => cases i <;> simp [liftRen] at e
    · simp [ZFAxiom.formula, ZFAxiom.separationF, liftRen]
  | replacement ψ =>
    refine ⟨.replacement (ψ.ren (liftRen (liftRen (liftRen (liftRen f))))),
      by simp [ZFAxiom.usesChoice], ?_, ?_⟩
    · simp only
      cases h : (ψ.ren (liftRen (liftRen (liftRen (liftRen f))))).occursFree 3 with
      | false => rfl
      | true =>
        obtain ⟨i, hi, e⟩ := Formula.occursFree_ren ψ h
        match i with
        | 0 => simp [liftRen] at e
        | 1 => simp [liftRen] at e
        | 2 => simp [liftRen] at e
        | 3 => simp only at hs; rw [hs] at hi; cases hi
        | i + 4 => simp [liftRen] at e
    · simp only [ZFAxiom.formula, ZFAxiom.replacementF, Formula.ren_all, Formula.ren_imp,
        Formula.ren_exu, Formula.ren_ex, Formula.ren_biimp, Formula.ren_conj, Formula.ren_mem,
        Formula.ren_ren]
      congr 1
      congr 1
      · congr 1; congr 1; congr 1
        refine Formula.ren_congr ψ (fun i => ?_)
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | i + 4 => simp [liftRen]
      · congr 1; congr 1; congr 1; congr 1; congr 1
        refine Formula.ren_congr ψ (fun i => ?_)
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | i + 4 => simp [liftRen]
  | ext => exact ⟨.ext, hc, trivial, rfl⟩
  | emptySet => exact ⟨.emptySet, hc, trivial, rfl⟩
  | pairing => exact ⟨.pairing, hc, trivial, rfl⟩
  | union => exact ⟨.union, hc, trivial, rfl⟩
  | powerset => exact ⟨.powerset, hc, trivial, rfl⟩
  | infinity => exact ⟨.infinity, hc, trivial, rfl⟩
  | regularity => exact ⟨.regularity, hc, trivial, rfl⟩
  | choice => exact ⟨.choice, hc, trivial, rfl⟩

/-! ### Tarskian soundness of `Entails` (sanity check) -/

/-- Assign `x` to variable 0 and shift the assignment `v`. -/
def scons {M : Type u} (x : M) (v : Nat → M) : Nat → M
  | 0 => x
  | n + 1 => v n

@[simp] theorem scons_zero {M : Type u} (x : M) (v : Nat → M) : scons x v 0 = x := rfl
@[simp] theorem scons_succ {M : Type u} (x : M) (v : Nat → M) (n : Nat) :
    scons x v (n + 1) = v n := rfl

/-- Satisfaction in the structure `(M, E)` under the assignment `v`. -/
def Sat {M : Type u} (E : M → M → Prop) : (Nat → M) → Formula → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | _, .bot => False
  | v, .imp φ ψ => Sat E v φ → Sat E v ψ
  | v, .all φ => ∀ x : M, Sat E (scons x v) φ

theorem sat_ren {M : Type u} (E : M → M → Prop) (φ : Formula) :
    ∀ (v : Nat → M) (f : Nat → Nat), Sat E v (φ.ren f) ↔ Sat E (fun i => v (f i)) φ := by
  induction φ with
  | mem i j => intro v f; exact Iff.rfl
  | eq i j => intro v f; exact Iff.rfl
  | bot => intro v f; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro v f; simp only [Formula.ren, Sat, ih1, ih2]
  | all φ ih =>
    intro v f
    simp only [Formula.ren, Sat, ih]
    refine forall_congr' (fun x => ?_)
    have : (fun i => scons x v (liftRen f i)) = scons x (fun i => v (f i)) := by
      funext i; cases i <;> rfl
    rw [this]

theorem Entails.sound {T Γ φ} (h : Entails T Γ φ) {M : Type u} (E : M → M → Prop)
    (hT : ∀ ψ, T ψ → ∀ v, Sat E v ψ) :
    ∀ v : Nat → M, (∀ ψ, ψ ∈ Γ → Sat E v ψ) → Sat E v φ := by
  induction h with
  | ax h => intro v _; exact hT _ h v
  | hyp h => intro v hv; exact hv _ h
  | impI _ ih =>
    intro v hv hφ
    refine ih v (fun ψ hψ => ?_)
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact hφ
    · exact hv _ hψ
  | impE _ _ ih1 ih2 => intro v hv; exact ih1 v hv (ih2 v hv)
  | dne _ ih => intro v hv; exact Classical.byContradiction (ih v hv)
  | allI _ ih =>
    intro v hv x
    refine ih _ (fun ψ hψ => ?_)
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    rw [Formula.shift_eq, sat_ren]
    exact hv _ hχ
  | allE w _ ih =>
    intro v hv
    rw [Formula.inst, sat_ren]
    have := ih v hv (v w)
    refine cast (congrArg (fun a => Sat E a _) ?_) this
    funext i; cases i <;> rfl
  | eqRefl i => intro v _; rfl
  | eqSubst φ i j _ _ ih1 ih2 =>
    intro v hv
    have e : v i = v j := ih1 v hv
    have := ih2 v hv
    rw [Formula.inst, sat_ren] at this ⊢
    refine cast (congrArg (fun a => Sat E a _) ?_) this
    funext k
    by_cases hk : k = 0 <;> simp [hk, e]

/-- Pure logic does not prove `⊥`: the reference calculus is consistent. -/
theorem logic_consistent : ¬ Derivable (fun _ => False) .bot := fun h =>
  Entails.sound h (M := Unit) (fun _ _ => False) (fun _ h => h.elim) (fun _ => ())
    (fun _ h => by cases h)

end PureZFC
end Lean2ZFC
