import Lean2ZFC.ZF.Lib

/-! Bounded families of sets. Members of Fin n are represented by their
underlying ordinal. Function graphs use the same pairs as simple functions. -/
set_option linter.unusedSectionVars false

namespace Lean2ZFC.ZF

variable {M : Type} (E : M → M → Prop)

/-- Dependent functions with a common bounding set B. -/
def PiData (R : M → M → Prop) (A B f : M) : Prop :=
  IsFun E A B f ∧ ∀ x y, E x A → App E f x y → R x y

def StepFiber (x y : M) : Prop := ∃ s, Succ E s x ∧ E y s

/-- Finite sequences use a pair of the length and the graph of indexing. -/
def Sequence (N A p : M) : Prop := ∃ n f, E n N ∧ IsFun E n A f ∧ OPair E p n f

def ClassOf (R : M → M → Prop) (A x C : M) : Prop :=
  ∀ y, E y C ↔ E y A ∧ R x y

/-- Intersection of all predicates invariant under R on A. This generates
the equivalence relation for raw Quot even when R is not an equivalence. -/
def Closure (R : M → M → Prop) (A x y : M) : Prop :=
  ∀ S, (∀ a b, E a A → E b A → R a b → (E a S ↔ E b S)) → (E x S ↔ E y S)

def Tagged (X T : M) : Prop := ∀ p, E p T ↔ ∃ y, E y X ∧ OPair E p X y

def DisjointChoice : Prop :=
  ∀ F, ((∀ X, E X F → ∃ y, E y X) ∧
    ∀ X Y, E X F → E Y F → (X = Y → False) → (∃ z, E z X ∧ E z Y) → False) →
    ∃ C, ∀ X, E X F → ∃ y, (E y X ∧ E y C) ∧ ∀ z, (E z X ∧ E z C) → z = y

namespace Lib
variable {E : M → M → Prop} (Z : Theory E)
include Z

theorem fin_mem (N n x : M) (hN : Omega E N) (hn : E n N) (hx : E x n) : E x N :=
  nat_ind Z (fun k => ∀ y, E y k → E y N) N n hN hn
    (fun _ he y hy => (he y hy).elim)
    (fun _ hk ih _ hs y hy => ((hs y).1 hy).elim (ih y) (fun eq => eq ▸ hk)) x hx

theorem fin_ex (N n : M) (hN : Omega E N) (hn : E n N) :
    ∃ F, ∀ x, E x F ↔ E x N ∧ E x n :=
  ⟨n, fun x => ⟨fun h => ⟨fin_mem Z N n x hN hn h, h⟩, fun h => h.2⟩⟩

theorem castType (n m x : M) (e : n = m) (h : E x n) : E x m ∧ x = x :=
  ⟨mem_cast' Z m n x e.symm h, rfl⟩

theorem pi_ex (R : M → M → Prop) (A B : M) :
    ∃ F, ∀ f, E f F ↔ PiData E R A B f :=
  (funSp_ex Z A B).elim fun U hU =>
    (Z.separation (fun f => ∀ x y, E x A → App E f x y → R x y) U).elim fun F hF =>
      ⟨F, fun f => ⟨fun h => ⟨(hU f).1 ((hF f).1 h).1, ((hF f).1 h).2⟩,
        fun h => (hF f).2 ⟨(hU f).2 h.1, h.2⟩⟩⟩

theorem pi_apply (R : M → M → Prop) (A B f x : M) (h : PiData E R A B f) (hx : E x A) :
    ∃ y, E y B ∧ R x y ∧ Is E f x y :=
  (h.1.2 x hx).elim fun y hy => ⟨y, hy.1, h.2 x y hx hy.2.1, hy.2⟩

/-- Build a graph from a single-valued, total relation and a pointwise
proof that every output belongs to the required fiber. -/
theorem pi_lambda (R T : M → M → Prop) (A B : M)
    (ht : ∀ x, E x A → Val E (fun y => T x y) B)
    (hr : ∀ x y, E x A → T x y → R x y) :
    ∃ g, PiData E R A B g ∧ ∀ x, E x A → ∃ y, T x y ∧ Is E g x y :=
  (lam_graph Z T A B ht).elim fun g h =>
    ⟨g, ⟨⟨h.1, fun x hx => (h.2 x hx).elim fun y hy => ⟨y, hy.2⟩⟩,
      fun x y hx app => (h.2 x hx).elim fun z hz =>
        hr x y hx (is_uniq Z g x y z hz.2.2 app ▸ hz.1)⟩,
      fun x hx => (h.2 x hx).elim fun y hy => ⟨y, hy.1, hy.2.2⟩⟩

theorem step_graph (N : M) :
    ∃ g, PiData E (StepFiber E) N N g ∧ ∀ n, E n N → Is E g n n :=
  (lam_graph Z (fun x y => y = x) N N (fun x hx => var_val Z x N hx)).elim fun g hg =>
    let point : ∀ n, E n N → Is E g n n := fun n hn =>
      (hg.2 n hn).elim fun y hy => is_cast Z g n y n hy.1 hy.2.2
    ⟨g, ⟨⟨hg.1, fun n hn => ⟨n, hn, point n hn⟩⟩,
      fun x y hx h => (succ_ex Z x).elim fun s hs =>
        ⟨s, hs, (hs y).2 (Or.inr ((point x hx).2 y h))⟩⟩, point⟩

theorem step_val (N n : M) (hn : E n N) :
    ∃ g, PiData E (StepFiber E) N N g ∧ (∀ x, E x N → Is E g x x) ∧ Is E g n n :=
  (step_graph Z N).elim fun g h => ⟨g, h.1, h.2, h.2 n hn⟩

theorem vector_get (n A f i : M) (hf : IsFun E n A f) (hi : E i n) :
    ∃ y, E y A ∧ Is E f i y := hf.2 i hi

theorem vector_const (n A a i : M) (ha : E a A) (hi : E i n) :
    ∃ f, IsFun E n A f ∧ (∀ x, E x n → Is E f x a) ∧ Is E f i a :=
  (lam_graph Z (fun _ y => y = a) n A (fun _ _ => var_val Z a A ha)).elim fun f h =>
    let point : ∀ x, E x n → Is E f x a := fun x hx =>
      (h.2 x hx).elim fun y hy => is_cast Z f x y a hy.1 hy.2.2
    ⟨f, ⟨h.1, fun x hx => ⟨a, ha, point x hx⟩⟩, point, point i hi⟩

/-! Subtypes are separated subsets. A proof field contributes no data. -/

theorem subtype_ex (P : M → Prop) (A : M) : ∃ S, ∀ x, E x S ↔ E x A ∧ P x :=
  Z.separation P A

theorem subtype_val (P : M → Prop) (A x : M) (hx : E x A) (hp : P x) :
    ∃ S, (∀ y, E y S ↔ E y A ∧ P y) ∧ E x S ∧ x = x :=
  (subtype_ex Z P A).elim fun S h => ⟨S, h, (h x).2 ⟨hx, hp⟩, rfl⟩

/-- All finite graphs are subsets of ω × A, so their tagged union is a set. -/
theorem list_ex (N A : M) (hN : Omega E N) : ∃ L, ∀ p, E p L ↔ Sequence E N A p :=
  (prod_ex Z N A).elim fun X hX =>
  (Z.powerset X).elim fun P hP =>
  (prod_ex Z N P).elim fun B hB =>
  (Z.separation (Sequence E N A) B).elim fun L hL =>
    ⟨L, fun p => ⟨fun h => ((hL p).1 h).2, fun hs =>
      (hL p).2 ⟨hs.elim fun n hn => hn.elim fun f h =>
        (hB p).2 ⟨n, f, h.1, (hP f).2
          (fun w hw => (h.2.1.1 w hw).elim fun x hxy => hxy.elim fun y k =>
            (h.2.1.2 x k.1).elim fun z hz =>
              (hX w).2 ⟨x, y, fin_mem Z N n x hN h.1 k.1,
                mem_cast Z z y A (hz.2.2 y ⟨w, k.2, hw⟩) hz.1, k.2⟩),
          h.2.2⟩, hs⟩⟩⟩

theorem list_ofFn (N A n f : M) (hn : E n N) (hf : IsFun E n A f) :
    ∃ p, Sequence E N A p ∧ OPair E p n f ∧ ∀ m g, OPair E p m g → m = n :=
  (opair_ex Z n f).elim fun p h =>
    ⟨p, ⟨n, f, hn, hf, h⟩, h, fun m g h' => opair_fst Z n f m g p h h'⟩

/-- The quotient carrier consists of images of representatives under the class map. -/
theorem quotient_ex (R : M → M → Prop) (A : M) :
    ∃ Q, ∀ C, E C Q ↔ ∃ x, E x A ∧ ClassOf E R A x C :=
  Z.replacement (ClassOf E R A) A fun x _ =>
    (Z.separation (R x) A).elim fun C h =>
      ⟨C, h, fun D hd => ext_uniq Z (fun y => E y A ∧ R x y) C D h hd⟩

theorem quotient_sound (R : M → M → Prop) (A x y C D : M)
    (hs : ∀ a b, R a b → R b a) (ht : ∀ a b c, R a b → R b c → R a c)
    (hx : ClassOf E R A x C) (hy : ClassOf E R A y D) (h : R x y) : C = D :=
  Z.ext C D fun z => ⟨fun hz => (hy z).2 ⟨((hx z).1 hz).1, ht y x z (hs x y h) ((hx z).1 hz).2⟩,
    fun hz => (hx z).2 ⟨((hy z).1 hz).1, ht x y z h ((hy z).1 hz).2⟩⟩

/-- A transversal supplied by Choice induces a selector graph bounded by the union. -/
theorem choice_graph (F C : M)
    (hc : ∀ X, E X F → ∃ y, (E y X ∧ E y C) ∧ ∀ z, (E z X ∧ E z C) → z = y) :
    ∃ g, Dom E F g ∧ ∀ X, E X F → ∃ y, E y X ∧ Is E g X y :=
  (Z.union F).elim fun U hU =>
    (lam_graph Z (fun x y => E y x ∧ E y C) F U (fun x hx =>
      (hc x hx).elim fun y h => ⟨y, h.1, (hU y).2 ⟨x, hx, h.1.1⟩, h.2⟩)).elim fun g hg =>
        ⟨g, hg.1, fun x hx => (hg.2 x hx).elim fun y h => ⟨y, h.1.1, h.2.2⟩⟩

theorem quot_sound (R : M → M → Prop) (A x y : M) (hx : E x A) (hy : E y A) (h : R x y) :
    ∃ C, ClassOf E (Closure E R A) A x C ∧ ClassOf E (Closure E R A) A y C :=
  (Z.separation (Closure E R A x) A).elim fun C hc =>
    let e : Closure E R A x y := fun _ hs => hs x y hx hy h
    ⟨C, hc, fun z => ⟨fun hz => ⟨((hc z).1 hz).1, fun S hs =>
        (e S hs).symm.trans (((hc z).1 hz).2 S hs)⟩,
      fun hz => (hc z).2 ⟨hz.1, fun S hs => (e S hs).trans (hz.2 S hs)⟩⟩⟩

theorem tagged_ex (X : M) : ∃ T, Tagged E X T :=
  Z.replacement (fun y p => OPair E p X y) X fun y _ =>
    (opair_ex Z X y).elim fun p h => ⟨p, h, fun q hq => opair_uniq Z X y p q h hq⟩

theorem tagged_family (F : M) : ∃ G, ∀ T, E T G ↔ ∃ X, E X F ∧ Tagged E X T :=
  Z.replacement (Tagged E) F fun X _ => (tagged_ex Z X).elim fun T h =>
    ⟨T, h, fun U k => ext_uniq Z (fun p => ∃ y, E y X ∧ OPair E p X y) T U h k⟩

theorem tagged_ne (F G : M) (hg : ∀ T, E T G ↔ ∃ X, E X F ∧ Tagged E X T)
    (hne : ∀ X, E X F → ∃ y, E y X) : ∀ T, E T G → ∃ p, E p T :=
  fun T ht => ((hg T).1 ht).elim fun X h => (hne X h.1).elim fun y hy =>
    (opair_ex Z X y).elim fun p hp => ⟨p, (h.2 p).2 ⟨y, hy, hp⟩⟩

theorem tagged_disjoint (F G : M) (hg : ∀ T, E T G ↔ ∃ X, E X F ∧ Tagged E X T) :
    ∀ T U, E T G → E U G → (T = U → False) → (∃ p, E p T ∧ E p U) → False :=
  fun T U ht hu ne shared => ((hg T).1 ht).elim fun X a =>
    ((hg U).1 hu).elim fun Y b => shared.elim fun p hp =>
      ((a.2 p).1 hp.1).elim fun y h => ((b.2 p).1 hp.2).elim fun z k =>
        ne (ext_uniq Z (fun w => ∃ u, E u X ∧ OPair E w X u) U T
          (show Tagged E X U from (opair_fst Z X y Y z p h.2 k.2) ▸ b.2) a.2)

theorem select_val (G C X U : M)
    (hC : ∀ T, E T G → ∃ p, (E p T ∧ E p C) ∧ ∀ q, (E q T ∧ E q C) → q = p)
    (ht : ∃ T, E T G ∧ Tagged E X T) (hu : ∀ y, E y X → E y U) :
    Val E (fun y => E y X ∧ App E C X y) U :=
  ht.elim fun T h => (hC T h.1).elim fun p k =>
    ((h.2 p).1 k.1.1).elim fun y a =>
      ⟨y, ⟨a.1, p, a.2, k.1.2⟩, hu y a.1, fun z hz => hz.2.elim fun q hq =>
        opair_snd Z X y z p a.2 (k.2 q ⟨(h.2 q).2 ⟨z, hz.1, hq.1⟩, hq.2⟩ ▸ hq.1)⟩

theorem bounded_choice (F : M) (choice : DisjointChoice E) (hne : ∀ X, E X F → ∃ y, E y X) :
    ∃ g, Dom E F g ∧ ∀ X, E X F → ∃ y, E y X ∧ Is E g X y :=
  (tagged_family Z F).elim fun G hg =>
  (choice G ⟨tagged_ne Z F G hg hne, tagged_disjoint Z F G hg⟩).elim fun C hc =>
  (Z.union F).elim fun U hu =>
  (lam_graph Z (fun x y => E y x ∧ App E C x y) F U (fun x hx =>
    select_val Z G C x U hc ((tagged_ex Z x).elim fun T ht =>
      ⟨T, (hg T).2 ⟨x, hx, ht⟩, ht⟩) (fun y hy => (hu y).2 ⟨x, hx, hy⟩))).elim fun g h =>
    ⟨g, h.1, fun x hx => (h.2 x hx).elim fun y k => ⟨y, k.1.1, k.2.2⟩⟩

end Lib
end Lean2ZFC.ZF
