import Lean2ZFC.ZF.Families

/-! Lists over an arbitrary set A, possibly empty. As in `Sequence`, a list is
a pair of a length n and a graph on n, and the graph at i gives element i.

The first part shows that these pairs behave like an inductive type. The
second part is recursion over lists with any step T. Append and reverse are two
instances of it, and the laws at the end use only induction and recursion. -/
set_option linter.unusedSectionVars false

namespace Lean2ZFC.ZF

variable {M : Type} (E : M → M → Prop)

/-- The list of length zero. Its graph is empty as well. -/
def Nil (p : M) : Prop := ∃ e, Empt E e ∧ OPair E p e e

/-- q is the list x :: p. Element zero is x and element i+1 is element i of p. -/
def Cons (x p q : M) : Prop := ∃ n f m g, OPair E p n f ∧ OPair E q m g ∧ Succ E m n ∧
  Dom E m g ∧ (∀ e, Empt E e → Is E g e x) ∧
  ∀ i j y, App E f i y → Succ E j i → Is E g j y

/-- R contains (nil, z), and with (p, r) also (x :: p, y) whenever T x r y. -/
def ListClosed (A z : M) (T : M → M → M → Prop) (R : M) : Prop :=
  (∀ e, Nil E e → App E R e z) ∧
  ∀ x p r q y, E x A → App E R p r → Cons E x p q → T x r y → App E R q y

/-- y is the value at q of the function with value z at nil and step T. -/
def ListRec (A z : M) (T : M → M → M → Prop) (q y : M) : Prop :=
  ∀ R, ListClosed E A z T R → App E R q y

/-- w = p ++ q, by recursion on p. nil ++ q = q and (x :: p) ++ q = x :: (p ++ q). -/
def Append (A p q w : M) : Prop := ListRec E A q (Cons E) p w

/-- The step of reverse, y = r ++ [x]. -/
def Snoc (A x r y : M) : Prop := ∃ e s, Nil E e ∧ Cons E x e s ∧ Append E A r s y

/-- w is the reverse of p. reverse nil = nil and reverse (x :: p) = reverse p ++ [x]. -/
def Reverse (A p w : M) : Prop := ∃ e, Nil E e ∧ ListRec E A e (Snoc E A) p w

/-! The laws as closed statements. An equation between two terms says that
both have a common value w. -/

/-- xs ++ [] = xs -/
def AppendNil : Prop := ∀ N A xs, Omega E N → Sequence E N A xs →
  ∃ w, (∃ e, Nil E e ∧ Append E A xs e w) ∧ w = xs

/-- xs ++ (ys ++ zs) = (xs ++ ys) ++ zs -/
def AppendAssoc : Prop := ∀ N A xs ys zs, Omega E N → Sequence E N A xs → Sequence E N A ys →
  Sequence E N A zs → ∃ w, (∃ u, Append E A ys zs u ∧ Append E A xs u w) ∧
    ∃ v, Append E A xs ys v ∧ Append E A v zs w

/-- (xs ++ ys).reverse = ys.reverse ++ xs.reverse -/
def ReverseAppend : Prop := ∀ N A xs ys, Omega E N → Sequence E N A xs → Sequence E N A ys →
  ∃ w, (∃ u, Append E A xs ys u ∧ Reverse E A u w) ∧
    ∃ a b, Reverse E A ys a ∧ Reverse E A xs b ∧ Append E A a b w

namespace Lib
variable {E : M → M → Prop} (Z : Theory E)
include Z

/-! ### Numbers below a successor -/

theorem list_trans (N n i j : M) (hN : Omega E N) (hn : E n N) (hi : E i n) (hj : E j i) :
    E j n :=
  nat_ind Z (fun n => ∀ i, E i n → ∀ j, E j i → E j n) N n hN hn
    (fun _ he i hi => (he i hi).elim)
    (fun _ _ ih _ hs i hi j hj => (hs j).2 (((hs i).1 hi).elim (fun k => Or.inl (ih i k j hj))
      (fun e => Or.inl (e ▸ hj)))) i hi j hj

theorem list_zero_lt (N n m e : M) (hN : Omega E N) (hn : E n N) (hm : Succ E m n)
    (he : Empt E e) : E e m :=
  nat_ind Z (fun n => ∀ m, Succ E m n → E e m) N n hN hn
    (fun z hz _ hm => (hm e).2 (Or.inr (empt_uniq Z z e hz he)))
    (fun _ _ ih s hs _ hm => (hm e).2 (Or.inl (ih s hs))) m hm

theorem list_succ_lt (N n i j m : M) (hN : Omega E N) (hn : E n N) (hi : E i n)
    (hj : Succ E j i) (hm : Succ E m n) : E j m :=
  nat_ind Z (fun n => ∀ i, E i n → ∀ j, Succ E j i → ∀ m, Succ E m n → E j m) N n hN hn
    (fun _ he i hi => (he i hi).elim)
    (fun n _ ih s hs i hi j hj _ hm => (hm j).2 (((hs i).1 hi).elim
      (fun k => Or.inl (ih i k j hj s hs))
      (fun e => Or.inr (succ_uniq Z n s j hs (succ_cast Z n i j e hj))))) i hi j hj m hm

theorem list_cases_lt (N n m j : M) (hN : Omega E N) (hn : E n N) (hm : Succ E m n)
    (hj : E j m) : Empt E j ∨ ∃ i, E i n ∧ Succ E j i := by
  have hjN := fin_mem Z N m j hN (succ_mem Z N n m hN hn hm) hj
  have split : Empt E j ∨ ∃ i, Succ E j i :=
    nat_ind Z (fun j => Empt E j ∨ ∃ i, Succ E j i) N j hN hjN (fun _ he => Or.inl he)
      (fun i _ _ _ hs => Or.inr ⟨i, hs⟩)
  refine split.elim Or.inl fun h => Or.inr ?_
  obtain ⟨i, hi⟩ := h
  have hij : E i j := (hi i).2 (Or.inr rfl)
  exact ⟨i, ((hm j).1 hj).elim (fun k => list_trans Z N n j i hN hn k hij)
    (fun e => e ▸ hij), hi⟩

/-! ### Constructors -/

theorem nil_ex : ∃ p, Nil E p := by
  obtain ⟨e, he⟩ := empt_ex Z
  obtain ⟨p, hp⟩ := opair_ex Z e e
  exact ⟨p, e, he, hp⟩

theorem nil_uniq (p q : M) (h : Nil E p) (k : Nil E q) : q = p := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨d, hd, hq⟩ := k
  have c : d = e := empt_uniq Z e d he hd
  subst c
  exact opair_uniq Z d d p q hp hq

theorem nil_list (N A p : M) (hN : Omega E N) (h : Nil E p) : Sequence E N A p := by
  obtain ⟨e, he, hp⟩ := h
  exact ⟨e, e, zero_mem Z N e hN he, ⟨fun w hw => (he w hw).elim, fun x hx => (he x hx).elim⟩, hp⟩

/-- Shift the graph by one place and put x in front. -/
theorem cons_graph (N A n f m x : M) (hN : Omega E N) (hn : E n N) (hf : IsFun E n A f)
    (hm : Succ E m n) (hx : E x A) : ∃ g, IsFun E m A g ∧ (∀ e, Empt E e → Is E g e x) ∧
      ∀ i j y, App E f i y → Succ E j i → Is E g j y := by
  obtain ⟨g, hg, h⟩ := lam_graph Z
    (fun j y => (Empt E j → y = x) ∧ ∀ i, Succ E j i → App E f i y) m A fun j hj => by
      refine (list_cases_lt Z N n m j hN hn hm hj).elim (fun he => ?_) (fun hi => ?_)
      · exact ⟨x, ⟨fun _ => rfl, fun i hi => (succ_ne Z i j hi he).elim⟩, hx, fun z hz => hz.1 he⟩
      · obtain ⟨i, hi, hji⟩ := hi
        obtain ⟨y, hy, hfy⟩ := hf.2 i hi
        refine ⟨y, ⟨fun he => (succ_ne Z i j hji he).elim, fun k hk => ?_⟩, hy,
          fun z hz => hfy.2 z (hz.2 i hji)⟩
        have c : k = i := succ_inj Z i k j hji hk
        subst c
        exact hfy.1
  refine ⟨g, ⟨hg, fun j hj => ?_⟩, fun e he => ?_, fun i j y hy hji => ?_⟩
  · obtain ⟨y, _, hy, k⟩ := h j hj
    exact ⟨y, hy, k⟩
  · obtain ⟨y, hy, _, k⟩ := h e (list_zero_lt Z N n m e hN hn hm he)
    exact is_cast Z g e y x (hy.1 he) k
  · have hi := dom_mem Z n f i y hf.1 hy
    obtain ⟨z, hz, _, k⟩ := h j (list_succ_lt Z N n i j m hN hn hi hji hm)
    obtain ⟨v, _, hv⟩ := hf.2 i hi
    exact is_cast Z g j z y ((hv.2 z (hz.2 i hji)).trans (hv.2 y hy).symm) k

theorem cons_ex (N A x p : M) (hN : Omega E N) (hx : E x A) (hp : Sequence E N A p) :
    ∃ q, Cons E x p q ∧ Sequence E N A q := by
  obtain ⟨n, f, hn, hf, hp⟩ := hp
  obtain ⟨m, hm⟩ := succ_ex Z n
  obtain ⟨g, hg, h0, hS⟩ := cons_graph Z N A n f m x hN hn hf hm hx
  obtain ⟨q, hq⟩ := opair_ex Z m g
  exact ⟨q, ⟨n, f, m, g, hp, hq, hm, hg.1, h0, hS⟩, m, g, succ_mem Z N n m hN hn hm, hg, hq⟩

/-- Two graphs on n+1 with the same first element and the same shifted rest are equal. -/
theorem cons_graph_uniq (N A n f m x g g' : M) (hN : Omega E N) (hn : E n N)
    (hf : IsFun E n A f) (hm : Succ E m n) (hg : Dom E m g) (hg' : Dom E m g')
    (h0 : ∀ e, Empt E e → Is E g e x) (h0' : ∀ e, Empt E e → Is E g' e x)
    (hS : ∀ i j y, App E f i y → Succ E j i → Is E g j y)
    (hS' : ∀ i j y, App E f i y → Succ E j i → Is E g' j y) : g' = g :=
  graph_ext Z m g g' hg hg' fun j hj => by
    refine (list_cases_lt Z N n m j hN hn hm hj).elim (fun he => ⟨x, h0 j he, h0' j he⟩)
      (fun hi => ?_)
    obtain ⟨i, hi, hji⟩ := hi
    obtain ⟨y, _, hy⟩ := hf.2 i hi
    exact ⟨y, hS i j y hy.1 hji, hS' i j y hy.1 hji⟩

theorem cons_uniq (N A x p q q' : M) (hN : Omega E N) (hp : Sequence E N A p)
    (h : Cons E x p q) (h' : Cons E x p q') : q' = q := by
  obtain ⟨n, f, hn, hf, hp⟩ := hp
  obtain ⟨n₁, f₁, m, g, hp₁, hq, hm, hg, h0, hS⟩ := h
  obtain ⟨n₂, f₂, m', g', hp₂, hq', hm', hg', h0', hS'⟩ := h'
  have c : n₁ = n := opair_fst Z n f n₁ f₁ p hp hp₁
  subst c
  have c : f₁ = f := opair_snd Z n₁ f f₁ p hp hp₁
  subst c
  have c : n₂ = n₁ := opair_fst Z n₁ f₁ n₂ f₂ p hp hp₂
  subst c
  have c : f₂ = f₁ := opair_snd Z n₂ f₁ f₂ p hp hp₂
  subst c
  have c : m' = m := succ_uniq Z n₂ m m' hm hm'
  subst c
  have c : g' = g := cons_graph_uniq Z N A n₂ f₂ m' x g g' hN hn hf hm hg hg' h0 h0' hS hS'
  subst c
  exact opair_uniq Z m' g' q q' hq hq'

theorem cons_list (N A x p q : M) (hN : Omega E N) (hx : E x A) (hp : Sequence E N A p)
    (h : Cons E x p q) : Sequence E N A q := by
  obtain ⟨r, hr, k⟩ := cons_ex Z N A x p hN hx hp
  have c : q = r := cons_uniq Z N A x p r q hN hp hr h
  subst c
  exact k

theorem cons_ne_nil (x p q : M) (h : Cons E x p q) (k : Nil E q) : False := by
  obtain ⟨n, f, m, g, _, hq, hm, _⟩ := h
  obtain ⟨e, he, hq'⟩ := k
  have c : m = e := opair_fst Z e e m g q hq' hq
  subst c
  exact succ_ne Z n m hm he

theorem cons_inj (N A x x' p p' q : M) (hp : Sequence E N A p) (hp' : Sequence E N A p')
    (h : Cons E x p q) (h' : Cons E x' p' q) : x' = x ∧ p' = p := by
  obtain ⟨n, f, hn, hf, hp⟩ := hp
  obtain ⟨n', f', hn', hf', hp'⟩ := hp'
  obtain ⟨n₁, f₁, m, g, hp₁, hq, hm, hg, h0, hS⟩ := h
  obtain ⟨n₂, f₂, m', g', hp₂, hq', hm', hg', h0', hS'⟩ := h'
  have c : n₁ = n := opair_fst Z n f n₁ f₁ p hp hp₁
  subst c
  have c : f₁ = f := opair_snd Z n₁ f f₁ p hp hp₁
  subst c
  have c : n₂ = n' := opair_fst Z n' f' n₂ f₂ p' hp' hp₂
  subst c
  have c : f₂ = f' := opair_snd Z n₂ f' f₂ p' hp' hp₂
  subst c
  have c : m' = m := opair_fst Z m g m' g' q hq hq'
  subst c
  have c : g' = g := opair_snd Z m' g g' q hq hq'
  subst c
  have c : n₂ = n₁ := succ_inj Z n₁ n₂ m' hm hm'
  subst c
  obtain ⟨e, he⟩ := empt_ex Z
  refine ⟨(h0 e he).2 x' (h0' e he).1, ?_⟩
  have c : f₂ = f₁ := graph_ext Z n₂ f₁ f₂ hf.1 hf'.1 fun i hi => by
    obtain ⟨y, _, hy⟩ := hf.2 i hi
    obtain ⟨y', _, hy'⟩ := hf'.2 i hi
    obtain ⟨j, hj⟩ := succ_ex Z i
    have c : y' = y := (hS i j y hy.1 hj).2 y' (hS' i j y' hy'.1 hj).1
    exact ⟨y, hy, is_cast Z f₂ i y' y c hy'⟩
  subst c
  exact opair_uniq Z n₂ f₂ p p' hp₁ hp₂

/-- A list of length n+1 has a first element and a rest of length n. -/
theorem cons_split (N A n m g q : M) (hN : Omega E N) (hn : E n N) (hm : Succ E m n)
    (hg : IsFun E m A g) (hq : OPair E q m g) :
    ∃ x p f, E x A ∧ IsFun E n A f ∧ OPair E p n f ∧ Cons E x p q := by
  obtain ⟨e, he⟩ := empt_ex Z
  obtain ⟨x, hx, hgx⟩ := hg.2 e (list_zero_lt Z N n m e hN hn hm he)
  obtain ⟨f, hf, h⟩ := lam_graph Z (fun i y => ∀ j, Succ E j i → App E g j y) n A fun i hi => by
    obtain ⟨j, hj⟩ := succ_ex Z i
    obtain ⟨y, hy, hgy⟩ := hg.2 j (list_succ_lt Z N n i j m hN hn hi hj hm)
    refine ⟨y, fun k hk => ?_, hy, fun z hz => hgy.2 z (hz j hj)⟩
    have c : k = j := succ_uniq Z i j k hj hk
    subst c
    exact hgy.1
  obtain ⟨p, hp⟩ := opair_ex Z n f
  refine ⟨x, p, f, hx, ⟨hf, fun i hi => ?_⟩, hp, n, f, m, g, hp, hq, hm, hg.1, fun d hd => ?_,
    fun i j y hy hj => ?_⟩
  · obtain ⟨y, _, hy, k⟩ := h i hi
    exact ⟨y, hy, k⟩
  · have c : d = e := empt_uniq Z e d he hd
    subst c
    exact hgx
  · have hi := dom_mem Z n f i y hf hy
    obtain ⟨z, hz, _, k⟩ := h i hi
    have c : y = z := k.2 y hy
    subst c
    obtain ⟨v, _, hv⟩ := hg.2 j (list_succ_lt Z N n i j m hN hn hi hj hm)
    exact is_cast Z g j v y (hv.2 y (hz j hj)).symm hv

/-! ### Induction and recursion -/

theorem list_ind (P : M → Prop) (N A q : M) (hN : Omega E N) (hq : Sequence E N A q)
    (h0 : ∀ e, Nil E e → P e)
    (hS : ∀ x p q, E x A → Sequence E N A p → P p → Cons E x p q → P q) : P q := by
  obtain ⟨n, f, hn, hf, hq⟩ := hq
  refine nat_ind Z (fun n => ∀ f q, IsFun E n A f → OPair E q n f → P q) N n hN hn
    (fun e he f q hf hq => ?_) (fun n hn ih m hm g q hg hq => ?_) f q hf hq
  · have hfe : Empt E f := fun w hw => by
      obtain ⟨x, _, hx, _⟩ := hf.1 w hw
      exact he x hx
    have c : f = e := empt_uniq Z e f he hfe
    subst c
    exact h0 q ⟨f, he, hq⟩
  · obtain ⟨x, p, f, hx, hf, hp, h⟩ := cons_split Z N A n m g q hN hn hm hg hq
    exact hS x p q hx ⟨n, f, hn, hf, hp⟩ (ih f p hf hp) h

/-- A relation that holds at nil and is kept by the step holds for all values. -/
theorem list_rec_ind (T : M → M → M → Prop) (P : M → M → Prop) (N A C z q y : M)
    (hN : Omega E N) (hz : E z C) (hT : ∀ x r, E x A → E r C → Val E (fun y => T x r y) C)
    (h : ListRec E A z T q y) (h0 : ∀ e, Nil E e → P e z)
    (hS : ∀ x p r q y, E x A → Sequence E N A p → P p r → Cons E x p q → T x r y → P q y) :
    P q y := by
  obtain ⟨L, hL⟩ := list_ex Z N A hN
  obtain ⟨X, hX⟩ := prod_ex Z L C
  obtain ⟨R, _, mk, get⟩ := rel_ex Z (fun a b => P a b) X
  obtain ⟨R', hR'⟩ := Z.separation (fun w => E w X) R
  have put : ∀ a b, Sequence E N A a → E b C → P a b → App E R' a b := fun a b ha hb hab => by
    obtain ⟨w, hw⟩ := opair_ex Z a b
    have hwX := (hX w).2 ⟨a, b, (hL a).2 ha, hb, hw⟩
    exact ⟨w, hw, (hR' w).2 ⟨mk w a b hw hwX hab, hwX⟩⟩
  have read : ∀ a b, App E R' a b → Sequence E N A a ∧ E b C ∧ P a b := fun a b hab => by
    obtain ⟨w, hw, hwR⟩ := hab
    have k := (hR' w).1 hwR
    obtain ⟨a', b', ha, hb, hw'⟩ := (hX w).1 k.2
    have c : a' = a := opair_fst Z a b a' b' w hw hw'
    subst c
    have c : b' = b := opair_snd Z a' b b' w hw hw'
    subst c
    exact ⟨(hL a').1 ha, hb, get w a' b' hw k.1⟩
  refine (read q y (h R' ⟨fun e he => put e z (nil_list Z N A e hN he) hz (h0 e he), ?_⟩)).2.2
  intro x p r q y hx hpr hq hy
  have k := read p r hpr
  obtain ⟨v, _, hv, uv⟩ := hT x r hx k.2.1
  exact put q y (cons_list Z N A x p q hN hx k.1 hq) (mem_cast Z v y C (uv y hy) hv)
    (hS x p r q y hx k.1 k.2.2 hq hy)

theorem list_rec_nil (T : M → M → M → Prop) (A z e : M) (he : Nil E e) :
    ListRec E A z T e z := fun _ hR => hR.1 e he

theorem list_rec_cons (T : M → M → M → Prop) (A z x p r q y : M) (hx : E x A)
    (h : ListRec E A z T p r) (hq : Cons E x p q) (hy : T x r y) : ListRec E A z T q y :=
  fun R hR => hR.2 x p r q y hx (h R hR) hq hy

theorem list_rec_nil_inv (T : M → M → M → Prop) (N A C z e y : M) (hN : Omega E N)
    (hz : E z C) (hT : ∀ x r, E x A → E r C → Val E (fun y => T x r y) C)
    (he : Nil E e) (h : ListRec E A z T e y) : y = z :=
  list_rec_ind Z T (fun a b => Nil E a → b = z) N A C z e y hN hz hT h (fun _ _ _ => rfl)
    (fun x p _ q _ _ _ _ hq _ k => (cons_ne_nil Z x p q hq k).elim) he

theorem list_rec_cons_inv (T : M → M → M → Prop) (N A C z x p q y : M) (hN : Omega E N)
    (hz : E z C) (hT : ∀ x r, E x A → E r C → Val E (fun y => T x r y) C)
    (hp : Sequence E N A p) (hq : Cons E x p q) (h : ListRec E A z T q y) :
    ∃ r, ListRec E A z T p r ∧ T x r y := by
  refine (list_rec_ind Z T (fun a b => ListRec E A z T a b ∧
      (Cons E x p a → ∃ r, ListRec E A z T p r ∧ T x r b)) N A C z q y hN hz hT h
    (fun e he => ⟨list_rec_nil Z T A z e he, fun k => (cons_ne_nil Z x p e k he).elim⟩)
    (fun x' p' r q' y' hx' hp' ih hq' hy' =>
      ⟨list_rec_cons Z T A z x' p' r q' y' hx' ih.1 hq' hy', fun k => ?_⟩)).2 hq
  have c := cons_inj Z N A x x' p p' q' hp hp' k hq'
  obtain ⟨c, d⟩ := c
  subst c
  subst d
  exact ⟨r, ih.1, hy'⟩

/-- Recursion defines exactly one value in C for each list. -/
theorem list_rec_val (T : M → M → M → Prop) (N A C z q : M) (hN : Omega E N) (hz : E z C)
    (hT : ∀ x r, E x A → E r C → Val E (fun y => T x r y) C) (hq : Sequence E N A q) :
    Val E (fun y => ListRec E A z T q y) C :=
  list_ind Z (fun q => Val E (fun y => ListRec E A z T q y) C) N A q hN hq
    (fun e he => ⟨z, list_rec_nil Z T A z e he, hz,
      fun y h => list_rec_nil_inv Z T N A C z e y hN hz hT he h⟩)
    (fun x p q hx hp ih hq => by
      obtain ⟨r, hr, hrC, ur⟩ := ih
      obtain ⟨y, hy, hyC, uy⟩ := hT x r hx hrC
      refine ⟨y, list_rec_cons Z T A z x p r q y hx hr hq hy, hyC, fun y' h => ?_⟩
      obtain ⟨r', hr', hy'⟩ := list_rec_cons_inv Z T N A C z x p q y' hN hz hT hp hq h
      have c : r' = r := ur r' hr'
      subst c
      exact uy y' hy')

/-! ### Append -/

theorem cons_val (N A L x r : M) (hN : Omega E N) (hL : ∀ p, E p L ↔ Sequence E N A p)
    (hx : E x A) (hr : E r L) : Val E (fun y => Cons E x r y) L := by
  obtain ⟨q, hq, k⟩ := cons_ex Z N A x r hN hx ((hL r).1 hr)
  exact ⟨q, hq, (hL q).2 k, fun q' hq' => cons_uniq Z N A x r q q' hN ((hL r).1 hr) hq hq'⟩

theorem append_val (N A p q : M) (hN : Omega E N) (hp : Sequence E N A p)
    (hq : Sequence E N A q) :
    ∃ w, Append E A p q w ∧ Sequence E N A w ∧ ∀ w', Append E A p q w' → w' = w := by
  obtain ⟨L, hL⟩ := list_ex Z N A hN
  obtain ⟨w, hw, k, u⟩ := list_rec_val Z (fun x r y => Cons E x r y) N A L q p hN ((hL q).2 hq)
    (fun x r hx hr => cons_val Z N A L x r hN hL hx hr) hp
  exact ⟨w, hw, (hL w).1 k, u⟩

theorem append_uniq (N A p q w w' : M) (hN : Omega E N) (hp : Sequence E N A p)
    (hq : Sequence E N A q) (h : Append E A p q w) (h' : Append E A p q w') : w' = w := by
  obtain ⟨v, _, _, u⟩ := append_val Z N A p q hN hp hq
  exact (u w' h').trans (u w h).symm

theorem append_list (N A p q w : M) (hN : Omega E N) (hp : Sequence E N A p)
    (hq : Sequence E N A q) (h : Append E A p q w) : Sequence E N A w := by
  obtain ⟨v, _, hv, u⟩ := append_val Z N A p q hN hp hq
  have c : w = v := u w h
  subst c
  exact hv

theorem append_nil_left (A e q : M) (he : Nil E e) : Append E A e q q :=
  list_rec_nil Z (fun x r y => Cons E x r y) A q e he

theorem append_cons (A x p q r p' r' : M) (hx : E x A) (h : Append E A p q r)
    (hp : Cons E x p p') (hr : Cons E x r r') : Append E A p' q r' :=
  list_rec_cons Z (fun x r y => Cons E x r y) A q x p r p' r' hx h hp hr

theorem append_cons_inv (N A x p q p' w : M) (hN : Omega E N) (hp : Sequence E N A p)
    (hq : Sequence E N A q) (hc : Cons E x p p') (h : Append E A p' q w) :
    ∃ r, Append E A p q r ∧ Cons E x r w := by
  obtain ⟨L, hL⟩ := list_ex Z N A hN
  exact list_rec_cons_inv Z (fun x r y => Cons E x r y) N A L q x p p' w hN ((hL q).2 hq)
    (fun x r hx hr => cons_val Z N A L x r hN hL hx hr) hp hc h

theorem append_nil_right (N A p e : M) (hN : Omega E N) (hp : Sequence E N A p)
    (he : Nil E e) : Append E A p e p :=
  list_ind Z (fun p => Append E A p e p) N A p hN hp
    (fun d hd => by
      have c : d = e := nil_uniq Z e d he hd
      subst c
      exact append_nil_left Z A d d hd)
    (fun x p q hx _ ih hq => append_cons Z A x p e p q q hx ih hq hq)

theorem append_assoc_val (N A xs ys zs u v w : M) (hN : Omega E N) (hx : Sequence E N A xs)
    (hy : Sequence E N A ys) (hz : Sequence E N A zs) (hu : Append E A ys zs u)
    (hw : Append E A xs u w) (hv : Append E A xs ys v) : Append E A v zs w := by
  have hul := append_list Z N A ys zs u hN hy hz hu
  refine list_ind Z (fun xs => ∀ v w, Append E A xs u w → Append E A xs ys v → Append E A v zs w)
    N A xs hN hx (fun e he v w hw hv => ?_) (fun x p q hx hp ih hq v w hw hv => ?_) v w hw hv
  · have he' := nil_list Z N A e hN he
    have c : w = u := append_uniq Z N A e u u w hN he' hul (append_nil_left Z A e u he) hw
    subst c
    have c : v = ys := append_uniq Z N A e ys ys v hN he' hy (append_nil_left Z A e ys he) hv
    subst c
    exact hu
  · obtain ⟨w', hw', hcw⟩ := append_cons_inv Z N A x p u q w hN hp hul hq hw
    obtain ⟨v', hv', hcv⟩ := append_cons_inv Z N A x p ys q v hN hp hy hq hv
    exact append_cons Z A x v' zs w' v w hx (ih v' w' hw' hv') hcv hcw

/-! ### Reverse -/

theorem snoc_val (N A L x r : M) (hN : Omega E N) (hL : ∀ p, E p L ↔ Sequence E N A p)
    (hx : E x A) (hr : E r L) : Val E (fun y => Snoc E A x r y) L := by
  obtain ⟨e, he⟩ := nil_ex Z
  have hel := nil_list Z N A e hN he
  obtain ⟨s, hs, hsl⟩ := cons_ex Z N A x e hN hx hel
  obtain ⟨w, hw, hwl, u⟩ := append_val Z N A r s hN ((hL r).1 hr) hsl
  refine ⟨w, ⟨e, s, he, hs, hw⟩, (hL w).2 hwl, fun w' h => ?_⟩
  obtain ⟨e', s', he', hs', hw'⟩ := h
  have c : e' = e := nil_uniq Z e e' he he'
  subst c
  have c : s' = s := cons_uniq Z N A x e' s s' hN hel hs hs'
  subst c
  exact u w' hw'

theorem reverse_val (N A p : M) (hN : Omega E N) (hp : Sequence E N A p) :
    ∃ w, Reverse E A p w ∧ Sequence E N A w ∧ ∀ w', Reverse E A p w' → w' = w := by
  obtain ⟨e, he⟩ := nil_ex Z
  obtain ⟨L, hL⟩ := list_ex Z N A hN
  obtain ⟨w, hw, k, u⟩ := list_rec_val Z (fun x r y => Snoc E A x r y) N A L e p hN
    ((hL e).2 (nil_list Z N A e hN he)) (fun x r hx hr => snoc_val Z N A L x r hN hL hx hr) hp
  refine ⟨w, ⟨e, he, hw⟩, (hL w).1 k, fun w' h => ?_⟩
  obtain ⟨d, hd, h⟩ := h
  have c : d = e := nil_uniq Z e d he hd
  subst c
  exact u w' h

theorem reverse_uniq (N A p w w' : M) (hN : Omega E N) (hp : Sequence E N A p)
    (h : Reverse E A p w) (h' : Reverse E A p w') : w' = w := by
  obtain ⟨v, _, _, u⟩ := reverse_val Z N A p hN hp
  exact (u w' h').trans (u w h).symm

theorem reverse_list (N A p w : M) (hN : Omega E N) (hp : Sequence E N A p)
    (h : Reverse E A p w) : Sequence E N A w := by
  obtain ⟨v, _, hv, u⟩ := reverse_val Z N A p hN hp
  have c : w = v := u w h
  subst c
  exact hv

theorem reverse_nil (A e : M) (he : Nil E e) : Reverse E A e e :=
  ⟨e, he, list_rec_nil Z (fun x r y => Snoc E A x r y) A e e he⟩

theorem reverse_cons (A x p r q y : M) (hx : E x A) (h : Reverse E A p r) (hq : Cons E x p q)
    (hy : Snoc E A x r y) : Reverse E A q y := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, list_rec_cons Z (fun x r y => Snoc E A x r y) A e x p r q y hx h hq hy⟩

theorem reverse_cons_inv (N A x p q w : M) (hN : Omega E N) (hp : Sequence E N A p)
    (hq : Cons E x p q) (h : Reverse E A q w) :
    ∃ r, Reverse E A p r ∧ Snoc E A x r w := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨L, hL⟩ := list_ex Z N A hN
  obtain ⟨r, hr, k⟩ := list_rec_cons_inv Z (fun x r y => Snoc E A x r y) N A L e x p q w hN
    ((hL e).2 (nil_list Z N A e hN he)) (fun x r hx hr => snoc_val Z N A L x r hN hL hx hr) hp hq h
  exact ⟨r, ⟨e, he, hr⟩, k⟩

theorem reverse_append_val (N A xs ys a b u w : M) (hN : Omega E N) (hx : Sequence E N A xs)
    (hy : Sequence E N A ys) (ha : Reverse E A ys a) (hb : Reverse E A xs b)
    (hu : Append E A xs ys u) (hw : Append E A a b w) : Reverse E A u w := by
  have hal := reverse_list Z N A ys a hN hy ha
  refine list_ind Z (fun xs => ∀ b u w, Reverse E A xs b → Append E A xs ys u →
      Append E A a b w → Reverse E A u w) N A xs hN hx
    (fun e he b u w hb hu hw => ?_) (fun x p q hx hp ih hq b u w hb hu hw => ?_) b u w hb hu hw
  · have hel := nil_list Z N A e hN he
    have c : b = e := reverse_uniq Z N A e e b hN hel (reverse_nil Z A e he) hb
    subst c
    have c : u = ys := append_uniq Z N A b ys ys u hN hel hy (append_nil_left Z A b ys he) hu
    subst c
    have c : w = a := append_uniq Z N A a b a w hN hal hel (append_nil_right Z N A a b hN hal he) hw
    subst c
    exact ha
  · obtain ⟨r, hr, hs⟩ := reverse_cons_inv Z N A x p q b hN hp hq hb
    obtain ⟨u', hu', hcu⟩ := append_cons_inv Z N A x p ys q u hN hp hy hq hu
    have hrl := reverse_list Z N A p r hN hp hr
    obtain ⟨t, ht, _, _⟩ := append_val Z N A a r hN hal hrl
    obtain ⟨e, s, he, hcs, hrs⟩ := hs
    have hsl := cons_list Z N A x e s hN hx (nil_list Z N A e hN he) hcs
    exact reverse_cons Z A x u' t u w hx (ih r u' t hr hu' ht) hcu
      ⟨e, s, he, hcs, append_assoc_val Z N A a r s b t w hN hal hrl hsl hrs hw ht⟩

/-! ### The laws -/

/-- Read an equation from right to left. -/
theorem value_swap (P Q : M → Prop) (h : ∃ w, P w ∧ Q w) : ∃ w, Q w ∧ P w := by
  obtain ⟨w, p, q⟩ := h
  exact ⟨w, q, p⟩

theorem law_append_nil (N A xs : M) (hN : Omega E N) (hx : Sequence E N A xs) :
    ∃ w, (∃ e, Nil E e ∧ Append E A xs e w) ∧ w = xs := by
  obtain ⟨e, he⟩ := nil_ex Z
  exact ⟨xs, ⟨e, he, append_nil_right Z N A xs e hN hx he⟩, rfl⟩

theorem law_append_assoc (N A xs ys zs : M) (hN : Omega E N) (hx : Sequence E N A xs)
    (hy : Sequence E N A ys) (hz : Sequence E N A zs) :
    ∃ w, (∃ u, Append E A ys zs u ∧ Append E A xs u w) ∧
      ∃ v, Append E A xs ys v ∧ Append E A v zs w := by
  obtain ⟨u, hu, hul, _⟩ := append_val Z N A ys zs hN hy hz
  obtain ⟨w, hw, _, _⟩ := append_val Z N A xs u hN hx hul
  obtain ⟨v, hv, _, _⟩ := append_val Z N A xs ys hN hx hy
  exact ⟨w, ⟨u, hu, hw⟩, v, hv, append_assoc_val Z N A xs ys zs u v w hN hx hy hz hu hw hv⟩

theorem law_reverse_append (N A xs ys : M) (hN : Omega E N) (hx : Sequence E N A xs)
    (hy : Sequence E N A ys) :
    ∃ w, (∃ u, Append E A xs ys u ∧ Reverse E A u w) ∧
      ∃ a b, Reverse E A ys a ∧ Reverse E A xs b ∧ Append E A a b w := by
  obtain ⟨u, hu, _, _⟩ := append_val Z N A xs ys hN hx hy
  obtain ⟨a, ha, hal, _⟩ := reverse_val Z N A ys hN hy
  obtain ⟨b, hb, hbl, _⟩ := reverse_val Z N A xs hN hx
  obtain ⟨w, hw, _, _⟩ := append_val Z N A a b hN hal hbl
  exact ⟨w, ⟨u, hu, reverse_append_val Z N A xs ys a b u w hN hx hy ha hb hu hw⟩, a, b, ha, hb, hw⟩

/-- ((xs ++ ys) ++ (zs ++ [])).reverse = (zs.reverse ++ ys.reverse) ++ xs.reverse, from the
three laws above as premises. The rest uses only that append and reverse have one value. -/
theorem law_regroup (N A xs ys zs : M) (hN : Omega E N) (hx : Sequence E N A xs)
    (hy : Sequence E N A ys) (hz : Sequence E N A zs) (nil : AppendNil E)
    (assoc : AppendAssoc E) (rev : ReverseAppend E) :
    ∃ w, (∃ u, (∃ s t, Append E A xs ys s ∧ (∃ e, Nil E e ∧ Append E A zs e t) ∧
        Append E A s t u) ∧ Reverse E A u w) ∧
      ∃ v c, (∃ a b, Reverse E A zs a ∧ Reverse E A ys b ∧ Append E A a b v) ∧
        Reverse E A xs c ∧ Append E A v c w := by
  obtain ⟨t, ht, k⟩ := nil N A zs hN hz
  subst k
  obtain ⟨w₁, ⟨s, hs, hsw⟩, b, c, hb, hc, hbc⟩ := rev N A xs ys hN hx hy
  have hsl := append_list Z N A xs ys s hN hx hy hs
  have hbl := reverse_list Z N A ys b hN hy hb
  have hcl := reverse_list Z N A xs c hN hx hc
  obtain ⟨w, ⟨u, hu, huw⟩, a, d, ha, hd, had⟩ := rev N A s t hN hsl hz
  have hal := reverse_list Z N A t a hN hz ha
  have k : d = w₁ := reverse_uniq Z N A s w₁ d hN hsl hsw hd
  subst k
  have hdl := append_list Z N A b c d hN hbl hcl hbc
  obtain ⟨w₂, ⟨d', hd', hw₂⟩, v, hv, hvc⟩ := assoc N A a b c hN hal hbl hcl
  have k : d' = d := append_uniq Z N A b c d d' hN hbl hcl hbc hd'
  subst k
  have k : w₂ = w := append_uniq Z N A a d' w w₂ hN hal hdl had hw₂
  subst k
  exact ⟨w₂, ⟨u, ⟨s, t, hs, ht, hu⟩, huw⟩, v, c, ⟨a, b, ha, hb, hv⟩, hc, hvc⟩

end Lib
end Lean2ZFC.ZF
