import Lean2ZFC.IZF.Check

/-! Soundness for constant-domain Kripke semantics. Membership persists along
the accessibility relation. Equality is identity on the common domain.
The syntactic guarantee `check_derives` is independent of this interpretation. -/

namespace Lean2ZFC.IZF

universe u w

structure Frame (W : Type w) (M : Type u) where
  next : W → W → Prop
  refl : ∀ s, next s s
  trans : ∀ {s t r}, next s t → next t r → next s r
  mem : W → M → M → Prop
  persist : ∀ {s t x y}, next s t → mem s x y → mem t x y

variable {W : Type w} {M : Type u}

def extend (x : M) (v : Nat → M) : Nat → M
  | 0 => x
  | i+1 => v i

/-- Implication and universal quantification test every accessible world.
A disjunct or existential witness must already be available here. -/
def Sat (F : Frame W M) : W → (Nat → M) → Formula → Prop
  | s, v, .mem i j => F.mem s (v i) (v j)
  | _, v, .eq i j => v i = v j
  | _, _, .bot => False
  | s, v, .imp p q => ∀ r, F.next s r → Sat F r v p → Sat F r v q
  | s, v, .conj p q => Sat F s v p ∧ Sat F s v q
  | s, v, .disj p q => Sat F s v p ∨ Sat F s v q
  | s, v, .all p => ∀ r, F.next s r → ∀ x, Sat F r (extend x v) p
  | s, v, .ex p => ∃ x, Sat F s (extend x v) p

def Models (t : Theory) (F : Frame W M) : Prop :=
  ∀ (a : Axiom), t.allows a = true → ∀ s v, Sat F s v a.formula

def Holds (F : Frame W M) (s : W) (v : Nat → M) (Γ : List Formula) : Prop :=
  ∀ p ∈ Γ, Sat F s v p

variable {F : Frame W M} {s r : W} {v v' : Nat → M} {Γ : List Formula} {p : Formula}

theorem Sat.mono (h : F.next s r) : ∀ {p : Formula} {v}, Sat F s v p → Sat F r v p
  | .mem .., _, a => F.persist h a
  | .eq .., _, a => a
  | .bot, _, a => a
  | .imp .., _, a => fun z k => a z (F.trans h k)
  | .conj a b, _, d => ⟨mono h (p := a) d.1, mono h (p := b) d.2⟩
  | .disj a b, _, d => Or.elim d
      (fun x => Or.inl (mono h (p := a) x)) (fun y => Or.inr (mono h (p := b) y))
  | .all .., _, a => fun z k => a z (F.trans h k)
  | .ex a, _, d => Exists.elim d fun x hx => ⟨x, mono h (p := a) hx⟩

private theorem extendRen {f : Nat → Nat} (h : ∀ i, v (f i) = v' i) (x : M) :
    ∀ i, extend x v (liftRen f i) = extend x v' i
  | 0 => rfl
  | i+1 => h i

private theorem relCongr (R : M → M → Prop) {a b c d : M} (h : a = b) (k : c = d) :
    R a c ↔ R b d := iff_of_eq (congr (congrArg R h) k)

/-- Pointwise agreement suffices, even under a quantifier. -/
theorem satRen (F : Frame W M) :
    ∀ (p : Formula) (s : W) {f : Nat → Nat} {v v' : Nat → M}, (∀ i, v (f i) = v' i) →
      (Sat F s v (p.ren f) ↔ Sat F s v' p)
  | .mem i j, s, _, _, _, h => relCongr (F.mem s) (h i) (h j)
  | .eq i j, _, _, _, _, h => relCongr Eq (h i) (h j)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp a b, _, _, _, _, h => forall_congr' fun z =>
      imp_congr Iff.rfl (imp_congr (satRen F a z h) (satRen F b z h))
  | .conj a b, s, _, _, _, h => and_congr (satRen F a s h) (satRen F b s h)
  | .disj a b, s, _, _, _, h => or_congr (satRen F a s h) (satRen F b s h)
  | .all a, _, _, _, _, h => forall_congr' fun z =>
      imp_congr Iff.rfl (forall_congr' fun x => satRen F a z (extendRen h x))
  | .ex a, s, _, _, _, h => exists_congr fun x => satRen F a s (extendRen h x)

theorem satInst (p : Formula) (i : Nat) :
    Sat F s v (p.inst i) ↔ Sat F s (extend (v i) v) p :=
  satRen F p s (f := fun | 0 => i | j+1 => j) (fun | 0 => rfl | _+1 => rfl)

theorem satShift (p : Formula) (x : M) :
    Sat F s (extend x v) p.shift ↔ Sat F s v p :=
  satRen F p s (f := Nat.succ) (fun _ => rfl)

private theorem Holds.mono (hs : Holds F s v Γ) (h : F.next s r) : Holds F r v Γ :=
  fun _ hp => Sat.mono h (hs _ hp)

private theorem Holds.push (hs : Holds F s v Γ) (hp : Sat F s v p) : Holds F s v (p :: Γ) :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hp) (hs _)

private theorem Holds.shift (hs : Holds F s v Γ) (x : M) :
    Holds F s (extend x v) (Γ.map Formula.shift) :=
  fun _ h => (List.mem_map.mp h).elim fun a ha =>
    ha.2 ▸ (satShift a x).mpr (hs a ha.1)

variable {t : Theory}

private theorem substitute (body : Formula) {i j : Nat}
    (e : v i = v j) (h : Sat F s v (body.inst i)) : Sat F s v (body.inst j) :=
  (satInst body j).mpr (e ▸ (satInst body i).mp h)

/-- Every derivation preserves satisfaction under all assignments. -/
theorem Derives.sound (model : Models t F) :
    ∀ {Γ p}, Derives t Γ p → ∀ s v, Holds F s v Γ → Sat F s v p
  | _, _, .hyp h, _, _, hs => hs _ h
  | _, _, .ax a ht, s, v, _ => model a ht s v
  | _, _, .absurd a, s, v, hs => False.elim (sound model a s v hs)
  | _, _, .impI a, _, v, hs => fun r k h => sound model a r v ((hs.mono k).push h)
  | _, _, .impE f x, s, v, hs => sound model f s v hs s (F.refl s) (sound model x s v hs)
  | _, _, .andI a b, s, v, hs => ⟨sound model a s v hs, sound model b s v hs⟩
  | _, _, .andL a, s, v, hs => And.left (sound model a s v hs)
  | _, _, .andR a, s, v, hs => And.right (sound model a s v hs)
  | _, _, .orL a, s, v, hs => Or.inl (sound model a s v hs)
  | _, _, .orR a, s, v, hs => Or.inr (sound model a s v hs)
  | _, _, .orE a l r, s, v, hs => Or.elim (sound model a s v hs)
      (fun h => sound model l s v (hs.push h)) (fun h => sound model r s v (hs.push h))
  | _, _, .allI a, _, v, hs => fun r k x =>
      sound model a r (extend x v) ((hs.mono k).shift x)
  | _, _, .allE i a, s, v, hs => (satInst _ i).mpr (sound model a s v hs s (F.refl s) (v i))
  | _, .ex body, .exI i a, s, v, hs => ⟨v i, (satInst body i).mp (sound model a s v hs)⟩
  | _, q, .exE a b, s, v, hs => Exists.elim (sound model a s v hs) fun x hx =>
      (satShift q x).mp (sound model b s _ ((hs.shift x).push hx))
  | _, _, .eqRefl _, _, _, _ => rfl
  | _, _, .eqSubst body a b, s, v, hs =>
      substitute body (sound model a s v hs) (sound model b s v hs)
  | _, q, .fresh a, s, v, hs => (satShift q (v 0)).mp (sound model a s _ (hs.shift (v 0)))

/-- The expected formula is supplied independently of the certificate. -/
theorem check_sound {d : Proof} (ok : (check t p d).isOk)
    (model : Models t F) (s : W) (v : Nat → M) : Sat F s v p :=
  Derives.sound model (check_derives ok) s v (fun _ h => nomatch h)

end Lean2ZFC.IZF
