import Lean2ZFC.IZF.Check

/-! Soundness for Kripke semantics with a common domain of representatives.
Membership and equality persist, and membership respects equality at each world.
The syntactic guarantee `check_derives` is independent of this interpretation. -/

namespace Lean2ZFC.IZF

universe u w

structure Frame (W : Type w) (M : Type u) where
  next : W → W → Prop
  refl : ∀ s, next s s
  trans : ∀ {s t r}, next s t → next t r → next s r
  mem : W → M → M → Prop
  persist : ∀ {s t x y}, next s t → mem s x y → mem t x y
  /-- Distinct representatives can become equal at a later world. -/
  eq : W → M → M → Prop
  equiv : ∀ s, Equivalence (eq s)
  persistEq : ∀ {s t x y}, next s t → eq s x y → eq t x y
  memCongr : ∀ {s x x' y y'}, eq s x x' → eq s y y' → (mem s x y ↔ mem s x' y')

variable {W : Type w} {M : Type u}

def extend (x : M) (v : Nat → M) : Nat → M
  | 0 => x
  | i+1 => v i

/-- Implication and universal quantification test every accessible world.
A disjunct or existential witness must already be available here. -/
def Sat (F : Frame W M) : W → (Nat → M) → Formula → Prop
  | s, v, .mem i j => F.mem s (v i) (v j)
  | s, v, .eq i j => F.eq s (v i) (v j)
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
  | .eq .., _, a => F.persistEq h a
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
  | .eq i j, s, _, _, _, h => relCongr (F.eq s) (h i) (h j)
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

private theorem extendEq (h : ∀ i, F.eq s (v i) (v' i)) (x : M) :
    ∀ i, F.eq s (extend x v i) (extend x v' i)
  | 0 => (F.equiv s).refl x
  | i+1 => h i

/-- Substitutivity also holds inside implications and under binders, since
equalities already established here continue to hold at every future world. -/
theorem satCongr (F : Frame W M) :
    ∀ (p : Formula) (s : W) {v v'}, (∀ i, F.eq s (v i) (v' i)) →
      (Sat F s v p ↔ Sat F s v' p)
  | .mem i j, _, _, _, h => F.memCongr (h i) (h j)
  | .eq i j, s, _, _, h =>
    let e := F.equiv s
    ⟨fun a => e.trans (e.symm (h i)) (e.trans a (h j)),
     fun a => e.trans (h i) (e.trans a (e.symm (h j)))⟩
  | .bot, _, _, _, _ => Iff.rfl
  | .imp a b, _, _, _, h => forall_congr' fun z =>
      forall_congr' fun hz =>
        imp_congr (satCongr F a z (fun i => F.persistEq hz (h i)))
          (satCongr F b z (fun i => F.persistEq hz (h i)))
  | .conj a b, s, _, _, h => and_congr (satCongr F a s h) (satCongr F b s h)
  | .disj a b, s, _, _, h => or_congr (satCongr F a s h) (satCongr F b s h)
  | .all a, _, _, _, h => forall_congr' fun z =>
      forall_congr' fun hz => forall_congr' fun x =>
        satCongr F a z (extendEq (F := F) (fun i => F.persistEq hz (h i)) x)
  | .ex a, s, _, _, h => exists_congr fun x => satCongr F a s (extendEq (F := F) h x)

variable {t : Theory}

private theorem substitute (body : Formula) {i j : Nat}
    (e : F.eq s (v i) (v j)) (h : Sat F s v (body.inst i)) : Sat F s v (body.inst j) :=
  (satInst body j).mpr ((satCongr F body s (v := extend (v i) v) (v' := extend (v j) v)
    (fun | 0 => e | k+1 => (F.equiv s).refl (v k))).mp ((satInst body i).mp h))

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
  | _, _, .eqRefl i, s, v, _ => (F.equiv s).refl (v i)
  | _, _, .eqSubst body a b, s, v, hs =>
      substitute body (sound model a s v hs) (sound model b s v hs)
  | _, q, .fresh a, s, v, hs => (satShift q (v 0)).mp (sound model a s _ (hs.shift (v 0)))

/-- The expected formula is supplied independently of the certificate. -/
theorem check_sound {d : Proof} (ok : (check t p d).isOk)
    (model : Models t F) (s : W) (v : Nat → M) : Sat F s v p :=
  Derives.sound model (check_derives ok) s v (fun _ h => nomatch h)

end Lean2ZFC.IZF
