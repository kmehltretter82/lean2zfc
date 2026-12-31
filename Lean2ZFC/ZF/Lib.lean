import Lean2ZFC.ZF.Theory

/-!
# Set theory needed by the compiler (v0)

Relational definitions of `∅`, `1`, `2`, Kuratowski pairs and function graphs, and the lemmas the
compiler instantiates. The definitions mirror `Lean2ZFC/PureZFC/Rel.lean`, formula by formula.

The theorems in `ZF.Lib` are *sources for the extractor*: they are turned into certificate scripts,
so their proofs only use first-order reasoning. A predicate argument such as `T : M → Prop` stands
for "`y` is the value of the term `t`"; `Val E T Y` says that this value exists, lies in `Y`, and is
unique. Predicate and variable parameters come before all premises, because the extractor treats
exactly the leading ones as parameters.
-/

set_option linter.unusedSectionVars false

namespace Lean2ZFC.ZF

section Defs
variable {M : Type} (E : M → M → Prop)

/-- `y = ∅` -/
def Empt (y : M) : Prop := ∀ z, ¬ E z y
/-- `y = {∅}` -/
def One (y : M) : Prop := ∀ z, E z y ↔ Empt E z
/-- `Y = {∅, {∅}}` -/
def Two (Y : M) : Prop := ∀ z, E z Y ↔ Empt E z ∨ One E z
/-- `z = {a, b}` -/
def UPair (z a b : M) : Prop := ∀ w, E w z ↔ w = a ∨ w = b
/-- `p = ⟨a, b⟩ = {{a}, {a, b}}` (Kuratowski): the elements of `p` are exactly the subsets of
`{a, b}` that contain `a`. This wording is much shorter as a formula; `opair_iff` below shows that
it is the usual definition. -/
def OPair (p a b : M) : Prop := ∀ z, E z p ↔ E a z ∧ ∀ w, E w z → w = a ∨ w = b
/-- `⟨a, y⟩ ∈ f` -/
def App (f a y : M) : Prop := ∃ p, OPair E p a y ∧ E p f
/-- `g` is a set of pairs whose first components lie in `Y` -/
def Dom (Y g : M) : Prop := ∀ p, E p g → ∃ x z, E x Y ∧ OPair E p x z
/-- `y` is the only set with `⟨a, y⟩ ∈ f`, that is, `f a = y` -/
def Is (f a y : M) : Prop := App E f a y ∧ ∀ z, App E f a z → z = y
/-- `f` is the graph of a function from `A` to `B` -/
def IsFun (A B f : M) : Prop := Dom E A f ∧ ∀ x, E x A → ∃ y, E y B ∧ Is E f x y
/-- `F = B ^ A` -/
def FunSp (A B F : M) : Prop := ∀ f, E f F ↔ IsFun E A B f
/-- `y = u` if `b = ∅` (that is, `false`), and `y = v` otherwise -/
def Ite (b u v y : M) : Prop := (Empt E b → y = u) ∧ (¬ Empt E b → y = v)

/-- `s = n ∪ {n}` -/
def Succ (s n : M) : Prop := ∀ w, E w s ↔ E w n ∨ w = n
/-- `I` contains `∅` and is closed under successor (the same formula as in the axiom of Infinity). -/
def Induct (I : M) : Prop :=
  (∃ e, E e I ∧ Empt E e) ∧ ∀ n, E n I → ∃ s, E s I ∧ Succ E s n
/-- `N = ω`, the least inductive set -/
def Omega (N : M) : Prop := ∀ n, E n N ↔ ∀ I, Induct E I → E n I
/-- `⟨0, z⟩ ∈ R`, and `⟨n, v⟩ ∈ R` implies `⟨n + 1, s n v⟩ ∈ R` -/
def RecClosed (z s R : M) : Prop :=
  (∀ e, Empt E e → App E R e z) ∧
  ∀ n v m g w, App E R n v → Succ E m n → App E s n g → App E g v w → App E R m w
/-- `y` is the value at `n` of the function with `f 0 = z` and `f (n + 1) = s n (f n)`:
`⟨n, y⟩` lies in every relation closed under these two equations. -/
def Rec (z s n y : M) : Prop := ∀ R, RecClosed E z s R → App E R n y

/-- The value described by `T` exists, is an element of `Y`, and is unique. -/
def Val (T : M → Prop) (Y : M) : Prop := ∃ y, T y ∧ E y Y ∧ ∀ z, T z → z = y

/-- The value of `fun x => t`, where `D` describes the domain and `T x` the value of `t` at `x`.
`T` occurs only once: with `∀ p, p ∈ g ↔ …` the formula would double with every nested `fun`. -/
def Lam (D : M → Prop) (T : M → M → Prop) (g : M) : Prop :=
  ∃ Y, D Y ∧ Dom E Y g ∧ ∀ x, E x Y → ∃ z, T x z ∧ Is E g x z

/-- `OPair` is the Kuratowski pair in its usual form. -/
theorem opair_iff (p a b : M) :
    OPair E p a b ↔ ∀ z, E z p ↔ UPair E z a a ∨ UPair E z a b := by
  have key : ∀ z, (E a z ∧ ∀ w, E w z → w = a ∨ w = b) ↔ UPair E z a a ∨ UPair E z a b := by
    intro z
    constructor
    · intro ⟨ha, h⟩
      by_cases hb : E b z
      · exact Or.inr fun w => ⟨h w, fun k => k.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩
      · exact Or.inl fun w =>
          ⟨fun k => (h w k).elim Or.inl (fun e => absurd (e ▸ k) hb),
           fun k => k.elim (fun e => e ▸ ha) (fun e => e ▸ ha)⟩
    · intro h
      rcases h with h | h
      · exact ⟨(h a).2 (Or.inl rfl), fun w k => Or.inl (((h w).1 k).elim id id)⟩
      · exact ⟨(h a).2 (Or.inl rfl), fun w k => (h w).1 k⟩
  exact ⟨fun h z => (h z).trans (key z), fun h z => (h z).trans (key z).symm⟩

end Defs

namespace Lib

variable {M : Type} {E : M → M → Prop} (Z : Theory E)
include Z

/-! ### Sets and pairs -/

theorem ext_uniq (P : M → Prop) (Y Y' : M) (h : ∀ z, E z Y ↔ P z) (h' : ∀ z, E z Y' ↔ P z) :
    Y' = Y :=
  Z.ext _ _ fun z => ⟨fun k => (h z).2 ((h' z).1 k), fun k => (h' z).2 ((h z).1 k)⟩

theorem empt_uniq (y y' : M) (h : Empt E y) (h' : Empt E y') : y' = y :=
  Z.ext _ _ fun z => ⟨fun k => (h' z k).elim, fun k => (h z k).elim⟩

theorem one_uniq (y y' : M) (h : One E y) (h' : One E y') : y' = y :=
  ext_uniq Z (fun z => Empt E z) y y' h h'

theorem two_uniq (y y' : M) (h : Two E y) (h' : Two E y') : y' = y :=
  ext_uniq Z (fun z => Empt E z ∨ One E z) y y' h h'

theorem funSp_uniq (A B F F' : M) (h : FunSp E A B F) (h' : FunSp E A B F') : F' = F :=
  ext_uniq Z (fun f => IsFun E A B f) F F' h h'

theorem upair_uniq (a b z z' : M) (h : UPair E z a b) (h' : UPair E z' a b) : z' = z :=
  ext_uniq Z (fun w => w = a ∨ w = b) z z' h h'

theorem opair_uniq (a b p p' : M) (h : OPair E p a b) (h' : OPair E p' a b) : p' = p :=
  ext_uniq Z (fun z => E a z ∧ ∀ w, E w z → w = a ∨ w = b) p p' h h'

theorem empt_ex : ∃ y, Empt E y := Z.emptySet

theorem one_ex : ∃ y, One E y := by
  obtain ⟨e, he⟩ := empt_ex Z
  obtain ⟨o, ho⟩ := Z.pairing e e
  exact ⟨o, fun z => ⟨fun k => ((ho z).1 k).elim (fun q => q ▸ he) (fun q => q ▸ he),
    fun k => (ho z).2 (Or.inl (empt_uniq Z e z he k))⟩⟩

theorem two_ex : ∃ y, Two E y := by
  obtain ⟨e, he⟩ := empt_ex Z
  obtain ⟨o, ho⟩ := one_ex Z
  obtain ⟨t, ht⟩ := Z.pairing e o
  exact ⟨t, fun z =>
    ⟨fun k => ((ht z).1 k).elim (fun q => Or.inl (q ▸ he)) (fun q => Or.inr (q ▸ ho)),
     fun k => (ht z).2 (k.elim (fun k => Or.inl (empt_uniq Z e z he k))
      (fun k => Or.inr (one_uniq Z o z ho k)))⟩⟩

theorem one_not_empt (o : M) (h : One E o) (h' : Empt E o) : False := by
  obtain ⟨e, he⟩ := empt_ex Z
  exact h' e ((h e).2 he)

theorem opair_ex (a b : M) : ∃ p, OPair E p a b := by
  obtain ⟨s, hs⟩ := Z.pairing a a
  obtain ⟨t, ht⟩ := Z.pairing a b
  obtain ⟨p, hp⟩ := Z.pairing s t
  refine ⟨p, fun z => ⟨fun k => ?_, fun ⟨ha, h⟩ => (hp z).2 ?_⟩⟩
  · refine ((hp z).1 k).elim (fun e => ?_) (fun e => ?_)
    · subst e
      exact ⟨(hs a).2 (Or.inl rfl), fun w k => Or.inl (((hs w).1 k).elim (fun e => e) (fun e => e))⟩
    · subst e
      exact ⟨(ht a).2 (Or.inl rfl), fun w k => (ht w).1 k⟩
  · by_cases hb : E b z
    · exact Or.inr (Z.ext _ _ fun w => ⟨fun k => (ht w).2 (h w k),
        fun k => ((ht w).1 k).elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩)
    · exact Or.inl (Z.ext _ _ fun w =>
        ⟨fun k => (hs w).2 ((h w k).elim Or.inl (fun e => (hb (e ▸ k)).elim)),
         fun k => ((hs w).1 k).elim (fun e => e ▸ ha) (fun e => e ▸ ha)⟩)

theorem opair_fst (a b c d p : M) (h : OPair E p a b) (h' : OPair E p c d) : c = a := by
  obtain ⟨s, hs⟩ := Z.pairing a a
  have k := (h' s).1 ((h s).2
    ⟨(hs a).2 (Or.inl rfl), fun w k => Or.inl (((hs w).1 k).elim (fun e => e) (fun e => e))⟩)
  exact ((hs c).1 k.1).elim (fun e => e) (fun e => e)

theorem opair_snd (a b d p : M) (h : OPair E p a b) (h' : OPair E p a d) : d = b := by
  obtain ⟨t, ht⟩ := Z.pairing a b
  obtain ⟨u, hu⟩ := Z.pairing a d
  have ht' := (h' t).1 ((h t).2 ⟨(ht a).2 (Or.inl rfl), fun w k => (ht w).1 k⟩)
  have hu' := (h u).1 ((h' u).2 ⟨(hu a).2 (Or.inl rfl), fun w k => (hu w).1 k⟩)
  refine (hu'.2 d ((hu d).2 (Or.inr rfl))).elim (fun q => ?_) (fun q => q)
  exact (ht'.2 b ((ht b).2 (Or.inr rfl))).elim (fun r => q.trans r.symm) (fun r => r.symm)

theorem prod_ex (A B : M) : ∃ P, ∀ p, E p P ↔ ∃ x y, E x A ∧ E y B ∧ OPair E p x y := by
  have row : ∀ x, ∃ S, ∀ p, E p S ↔ ∃ y, E y B ∧ OPair E p x y := fun x =>
    Z.replacement (fun y p => OPair E p x y) B fun y _ => by
      obtain ⟨p, hp⟩ := opair_ex Z x y
      exact ⟨p, hp, fun q hq => opair_uniq Z x y p q hp hq⟩
  obtain ⟨R, hR⟩ := Z.replacement (fun x S => ∀ p, E p S ↔ ∃ y, E y B ∧ OPair E p x y) A
    fun x _ => by
      obtain ⟨S, hS⟩ := row x
      exact ⟨S, hS, fun S' hS' => ext_uniq Z (fun p => ∃ y, E y B ∧ OPair E p x y) S S' hS hS'⟩
  obtain ⟨U, hU⟩ := Z.union R
  refine ⟨U, fun p => ⟨fun k => ?_, fun k => ?_⟩⟩
  · obtain ⟨S, hS, hp⟩ := (hU p).1 k
    obtain ⟨x, hx, hxS⟩ := (hR S).1 hS
    obtain ⟨y, hy, hxy⟩ := (hxS p).1 hp
    exact ⟨x, y, hx, hy, hxy⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := k
    obtain ⟨S, hS⟩ := row x
    exact (hU p).2 ⟨S, (hR S).2 ⟨x, hx, hS⟩, (hS p).2 ⟨y, hy, hxy⟩⟩

theorem app_mk (f a y p : M) (hp : OPair E p a y) (h : E p f) : App E f a y := ⟨p, hp, h⟩

theorem pair_app (R p a b : M) (hp : OPair E p a b) (h : App E R a b) : E p R := by
  obtain ⟨q, hq, hqR⟩ := h
  exact opair_uniq Z a b p q hp hq ▸ hqR

theorem dom_mem (Y g a y : M) (h : Dom E Y g) (k : App E g a y) : E a Y := by
  obtain ⟨p, hp, hpg⟩ := k
  obtain ⟨x, z, hx, hxz⟩ := h p hpg
  exact opair_fst Z a y x z p hp hxz ▸ hx

theorem fun_sub (A B P f : M) (hP : ∀ p, E p P ↔ ∃ x y, E x A ∧ E y B ∧ OPair E p x y)
    (h : IsFun E A B f) : ∀ p, E p f → E p P := by
  intro p hp
  obtain ⟨x, y, hx, hxy⟩ := h.1 p hp
  obtain ⟨z, hz, _, uz⟩ := h.2 x hx
  exact (hP p).2 ⟨x, y, hx, uz y ⟨p, hxy, hp⟩ ▸ hz, hxy⟩

theorem funSp_ex (A B : M) : ∃ F, FunSp E A B F := by
  obtain ⟨P, hP⟩ := prod_ex Z A B
  obtain ⟨Q, hQ⟩ := Z.powerset P
  obtain ⟨F, hF⟩ := Z.separation (fun f => IsFun E A B f) Q
  exact ⟨F, fun f => ⟨fun k => ((hF f).1 k).2,
    fun k => (hF f).2 ⟨(hQ f).2 (fun_sub Z A B P f hP k), k⟩⟩⟩

/-! ### Function application -/

/-- `f a` for `f ∈ B ^ A` and `a ∈ A` -/
theorem app_spec (A B F f a : M) (hF : FunSp E A B F) (hf : E f F) (ha : E a A) :
    ∃ y, App E f a y ∧ E y B ∧ ∀ z, App E f a z → z = y := by
  obtain ⟨y, hy, k, uy⟩ := ((hF f).1 hf).2 a ha
  exact ⟨y, k, hy, uy⟩

theorem app_mem (A B F f a y : M) (hF : FunSp E A B F) (hf : E f F) (h : App E f a y) :
    E a A ∧ E y B := by
  have ha := dom_mem Z A f a y ((hF f).1 hf).1 h
  obtain ⟨z, _, hz, uz⟩ := app_spec Z A B F f a hF hf ha
  exact ⟨ha, uz y h ▸ hz⟩

theorem app_fun (A B F f a y z : M) (hF : FunSp E A B F) (hf : E f F) (hy : App E f a y)
    (hz : App E f a z) : z = y := by
  obtain ⟨u, _, _, uu⟩ := app_spec Z A B F f a hF hf (app_mem Z A B F f a y hF hf hy).1
  exact (uu z hz).trans (uu y hy).symm

/-- Relations with the same domain and the same unique values are equal. -/
theorem graph_ext (Y g g' : M) (h : Dom E Y g) (h' : Dom E Y g')
    (e : ∀ x, E x Y → ∃ z, Is E g x z ∧ Is E g' x z) : g' = g := by
  have half : ∀ g g', Dom E Y g → (∀ x, E x Y → ∃ z, Is E g x z ∧ Is E g' x z) →
      ∀ p, E p g → E p g' := by
    intro g g' h e p hp
    obtain ⟨x, y, hx, hxy⟩ := h p hp
    obtain ⟨z, hz, hz'⟩ := e x hx
    exact pair_app Z g' p x y hxy (hz.2 y ⟨p, hxy, hp⟩ ▸ hz'.1)
  refine Z.ext _ _ fun p => ⟨half g' g h' (fun x hx => ?_) p, half g g' h e p⟩
  obtain ⟨z, a, b⟩ := e x hx
  exact ⟨z, b, a⟩

theorem fun_ext (A B F f g : M) (hF : FunSp E A B F) (hf : E f F) (hg : E g F)
    (h : ∀ x, E x A → ∃ y, App E f x y ∧ App E g x y) : g = f :=
  graph_ext Z A f g ((hF f).1 hf).1 ((hF g).1 hg).1 fun x hx => by
    obtain ⟨y, h1, h2⟩ := h x hx
    exact ⟨y, ⟨h1, fun z hz => app_fun Z A B F f x y z hF hf h1 hz⟩,
      ⟨h2, fun z hz => app_fun Z A B F g x y z hF hg h2 hz⟩⟩

/-! ### Transport along equations

Rewriting is done in these lemmas about variables, so that the formulas describing terms do not
take part in it. -/

theorem mem_cast (a a' Y : M) (e : a' = a) (h : E a Y) : E a' Y := e ▸ h
theorem app_cast (f f' a a' y : M) (e : f' = f) (e' : a' = a) (h : App E f' a' y) :
    App E f a y := by
  subst e; subst e'; exact h
theorem app_cast' (f a y z : M) (e : z = y) (h : App E f a z) : App E f a y := e ▸ h
theorem funSp_cast (A A' B B' F : M) (e : A' = A) (e' : B' = B) (h : FunSp E A' B' F) :
    FunSp E A B F := by
  subst e; subst e'; exact h
theorem ite_cast (b b' u u' v v' y : M) (e : b' = b) (e' : u' = u) (e'' : v' = v)
    (h : Ite E b' u' v' y) : Ite E b u v y := by
  subst e; subst e'; subst e''; exact h
theorem mem_cast' (Y A x : M) (e : Y = A) (h : E x A) : E x Y := e ▸ h
theorem dom_cast (Y A g : M) (e : Y = A) (h : Dom E Y g) : Dom E A g := e ▸ h
theorem is_cast (g x z' z : M) (e : z' = z) (h : Is E g x z') : Is E g x z := e ▸ h
theorem trans' (a b c : M) (e : a = c) (e' : b = c) : a = b := e.trans e'.symm

/-! ### Values of terms -/

theorem guard (D : M → Prop) (Y x : M) (hY : D Y) (hu : ∀ Y', D Y' → Y' = Y) :
    (∃ Y', D Y' ∧ E x Y') ↔ E x Y := by
  constructor
  · intro ⟨Y', h, hx⟩
    have e := hu Y' h
    subst e
    exact hx
  · intro h
    exact ⟨Y, hY, h⟩

/-- The type `Fn A B`, from its component types. -/
theorem fn_den (DA DB : M → Prop) (A B F : M) (hA : DA A) (hB : DB B) (hF : FunSp E A B F) :
    ∃ A' B', DA A' ∧ DB B' ∧ FunSp E A' B' F :=
  ⟨A, B, hA, hB, hF⟩

theorem fn_uniq (DA DB : M → Prop) (A B F : M) (uA : ∀ Y, DA Y → Y = A) (uB : ∀ Y, DB Y → Y = B)
    (hF : FunSp E A B F) : ∀ F', (∃ A' B', DA A' ∧ DB B' ∧ FunSp E A' B' F') → F' = F :=
  fun F' ⟨A', B', hA, hB, h⟩ =>
    funSp_uniq Z A B F F' hF (funSp_cast Z A A' B B' F' (uA A' hA) (uB B' hB) h)

theorem var_val (x Y : M) (h : E x Y) : Val E (fun y => y = x) Y :=
  ⟨x, rfl, h, fun _ e => e⟩

theorem empt_val (Y : M) (h : ∀ z, Empt E z → E z Y) : Val E (fun y => Empt E y) Y := by
  obtain ⟨e, he⟩ := empt_ex Z
  exact ⟨e, he, h e he, fun z hz => empt_uniq Z e z he hz⟩

theorem unit_val (Y : M) (h : One E Y) : Val E (fun y => Empt E y) Y :=
  empt_val Z Y fun z hz => (h z).2 hz

theorem false_val (Y : M) (h : Two E Y) : Val E (fun y => Empt E y) Y :=
  empt_val Z Y fun z hz => (h z).2 (Or.inl hz)

theorem true_val (Y : M) (h : Two E Y) : Val E (fun y => One E y) Y := by
  obtain ⟨o, ho⟩ := one_ex Z
  exact ⟨o, ho, (h o).2 (Or.inr ho), fun z hz => one_uniq Z o z ho hz⟩

theorem elim_val (T : M → Prop) (N C : M) (h : Empt E N) (ht : Val E T N) : Val E T C := by
  obtain ⟨y, _, hy, _⟩ := ht
  exact (h y hy).elim

theorem app_val (T U : M → Prop) (A B F : M) (hF : FunSp E A B F) (hT : Val E T F)
    (hU : Val E U A) : Val E (fun y => ∃ f a, T f ∧ U a ∧ App E f a y) B := by
  obtain ⟨f, tf, hf, uf⟩ := hT
  obtain ⟨a, ta, ha, ua⟩ := hU
  obtain ⟨y, hy, hyB, uy⟩ := app_spec Z A B F f a hF hf ha
  exact ⟨y, ⟨f, a, tf, ta, hy⟩, hyB, fun z ⟨f', a', tf', ta', hz⟩ =>
    uy z (app_cast Z f f' a a' z (uf f' tf') (ua a' ta') hz)⟩

theorem ite_spec (C b u v : M) (hu : E u C) (hv : E v C) :
    ∃ y, Ite E b u v y ∧ E y C ∧ ∀ z, Ite E b u v z → z = y := by
  by_cases h : Empt E b
  · exact ⟨u, ⟨fun _ => rfl, fun k => (k h).elim⟩, hu, fun z hz => hz.1 h⟩
  · exact ⟨v, ⟨fun k => (h k).elim, fun _ => rfl⟩, hv, fun z hz => hz.2 h⟩

theorem ite_val (T U S : M → Prop) (N C : M) (hS : Val E S N) (hT : Val E T C) (hU : Val E U C) :
    Val E (fun y => ∃ b u v, S b ∧ T u ∧ U v ∧ Ite E b u v y) C := by
  obtain ⟨b, sb, _, ub⟩ := hS
  obtain ⟨u, tu, hu, uu⟩ := hT
  obtain ⟨v, tv, hv, uv⟩ := hU
  obtain ⟨y, hy, hyC, uy⟩ := ite_spec Z C b u v hu hv
  exact ⟨y, ⟨b, u, v, sb, tu, tv, hy⟩, hyC, fun z ⟨b', u', v', sb', tu', tv', hz⟩ =>
    uy z (ite_cast Z b b' u u' v v' z (ub b' sb') (uu u' tu') (uv v' tv') hz)⟩

/-! The value of `fun x => t`. The lemmas without `T` are proved once and for all; only the few steps
that mention `T` are repeated for every function body. -/

theorem dom_sub (A B X g : M) (hX : ∀ p, E p X ↔ ∃ x y, E x A ∧ E y B ∧ OPair E p x y)
    (h : ∀ p, E p g → E p X) : Dom E A g := fun p hp => by
  obtain ⟨x, y, hx, _, hxy⟩ := (hX p).1 (h p hp)
  exact ⟨x, y, hx, hxy⟩

/-- `f x = y` if `g` contains `⟨x, y⟩` and no other pair `⟨x, z⟩`. -/
theorem is_mk (A B X g x y : M) (hX : ∀ p, E p X ↔ ∃ x y, E x A ∧ E y B ∧ OPair E p x y)
    (hx : E x A) (hy : E y B) (h : ∀ p, OPair E p x y → E p X → E p g)
    (h' : ∀ p z, OPair E p x z → E p g → z = y) : Is E g x y := by
  obtain ⟨p, hp⟩ := opair_ex Z x y
  exact ⟨⟨p, hp, h p hp ((hX p).2 ⟨x, y, hx, hy, hp⟩)⟩, fun z ⟨q, hq, hqg⟩ => h' q z hq hqg⟩

theorem pred_cast (T : M → M → Prop) (x y x' y' p : M) (h : T x y) (hp : OPair E p x y)
    (hp' : OPair E p x' y') : T x' y' := by
  have h1 := opair_fst Z x' y' x y p hp' hp
  subst h1
  have h2 := opair_snd Z x y' y p hp' hp
  subst h2
  exact h

/-- The set `{⟨x, y⟩ ∈ X | T x y}`. -/
theorem rel_ex (T : M → M → Prop) (X : M) : ∃ g, (∀ p, E p g → E p X) ∧
    (∀ p x y, OPair E p x y → E p X → T x y → E p g) ∧ (∀ p x y, OPair E p x y → E p g → T x y) := by
  obtain ⟨g, hg⟩ := Z.separation (fun p => ∀ x y, OPair E p x y → T x y) X
  exact ⟨g, fun p hp => ((hg p).1 hp).1,
    fun p x y hp hX h => (hg p).2 ⟨hX, fun x' y' hp' => pred_cast Z T x y x' y' p h hp hp'⟩,
    fun p x y hp h => ((hg p).1 h).2 x y hp⟩

/-- The graph of the function described by `T`. -/
theorem lam_graph (T : M → M → Prop) (A B : M) (hT : ∀ x, E x A → Val E (fun y => T x y) B) :
    ∃ g, Dom E A g ∧ ∀ x, E x A → ∃ y, T x y ∧ E y B ∧ Is E g x y := by
  obtain ⟨X, hX⟩ := prod_ex Z A B
  obtain ⟨g, hs, h1, h2⟩ := rel_ex Z T X
  refine ⟨g, dom_sub Z A B X g hX hs, fun x hx => ?_⟩
  obtain ⟨y, ty, hy, uy⟩ := hT x hx
  exact ⟨y, ty, hy, is_mk Z A B X g x y hX hx hy (fun p hp hpX => h1 p x y hp hpX ty)
    (fun p z hp hpg => uy z (h2 p x z hp hpg))⟩

theorem graph_mem (A B F g : M) (hF : FunSp E A B F) (hG : Dom E A g)
    (h : ∀ x, E x A → ∃ z, E z B ∧ Is E g x z) : E g F := (hF g).2 ⟨hG, h⟩

theorem is_uniq (g x y z : M) (h : Is E g x z) (h' : App E g x y) : y = z := h.2 y h'

/-- Two functions described by the same `T` are equal. -/
theorem lam_uniq (T : M → M → Prop) (A B g g' : M) (hT : ∀ x, E x A → Val E (fun y => T x y) B)
    (hG : Dom E A g) (h : ∀ x, E x A → ∃ y, T x y ∧ Is E g x y)
    (hG' : Dom E A g') (h' : ∀ x, E x A → ∃ y, T x y ∧ Is E g' x y) : g' = g :=
  graph_ext Z A g g' hG hG' fun x hx => by
    obtain ⟨w, _, _, uw⟩ := hT x hx
    have half : ∀ g, (∀ x, E x A → ∃ y, T x y ∧ Is E g x y) → Is E g x w := fun g h => by
      obtain ⟨y, ty, hy⟩ := h x hx
      exact is_cast Z g x y w (uw y ty) hy
    exact ⟨w, half g h, half g' h'⟩

theorem lam_val (D : M → Prop) (T : M → M → Prop) (A B F : M) (hF : FunSp E A B F) (dA : D A)
    (uD : ∀ Y, D Y → Y = A) (hT : ∀ x, E x A → Val E (fun y => T x y) B) :
    Val E (fun g => Lam E D T g) F := by
  obtain ⟨g, hG, h⟩ := lam_graph Z T A B hT
  have h1 : ∀ x, E x A → ∃ y, T x y ∧ Is E g x y := fun x hx => by
    obtain ⟨y, ty, _, hy⟩ := h x hx
    exact ⟨y, ty, hy⟩
  refine ⟨g, ⟨A, dA, hG, h1⟩, graph_mem Z A B F g hF hG fun x hx => ?_, fun g' ⟨Y, dY, hG', h'⟩ => ?_⟩
  · obtain ⟨y, _, hy, hy'⟩ := h x hx
    exact ⟨y, hy, hy'⟩
  · have e := uD Y dY
    exact lam_uniq Z T A B g g' hT hG h1 (dom_cast Z Y A g' e hG')
      fun x hx => h' x (mem_cast' Z Y A x e hx)

/-! ### Conversions -/

theorem val_uniq (T : M → Prop) (Y y : M) (h : Val E T Y) (hy : T y) : ∀ z, T z → z = y := by
  intro z hz
  obtain ⟨w, _, _, uw⟩ := h
  exact (uw z hz).trans (uw y hy).symm

theorem eq_leaf (U : M → Prop) (a w : M) (h : U a) : w = a → U w :=
  fun e => e ▸ h

theorem beta_fwd (D : M → Prop) (T : M → M → Prop) (U : M → Prop) (a y : M)
    (ua : ∀ z, U z → z = a) (h : ∃ f a, Lam E D T f ∧ U a ∧ App E f a y) : T a y := by
  obtain ⟨f, a', ⟨Y, _, hG, hv⟩, ha', h⟩ := h
  have h := app_cast Z f f a a' y rfl (ua a' ha') h
  obtain ⟨z, tz, hz⟩ := hv a (dom_mem Z Y f a y hG h)
  exact (is_uniq Z f a y z hz h) ▸ tz

theorem beta_bwd (D : M → Prop) (T : M → M → Prop) (U : M → Prop) (A B F a y : M)
    (hL : Val E (fun g => Lam E D T g) F) (uD : ∀ Y, D Y → Y = A) (ha : E a A) (ta : U a)
    (hT : ∀ x, E x A → Val E (fun y => T x y) B) (h : T a y) :
    ∃ f a, Lam E D T f ∧ U a ∧ App E f a y := by
  obtain ⟨f, hf, _, _⟩ := hL
  have k : App E f a y := by
    obtain ⟨Y, dY, _, hv⟩ := hf
    obtain ⟨z, tz, hz⟩ := hv a (mem_cast' Z Y A a (uD Y dY) ha)
    obtain ⟨w, _, _, uw⟩ := hT a ha
    exact app_cast' Z f a y z (trans' Z z y w (uw z tz) (uw y h)) hz.1
  exact ⟨f, a, hf, ta, k⟩

theorem iota_false (T U : M → Prop) (C y : M) (hU : Val E U C) :
    (∃ b u v, Empt E b ∧ T u ∧ U v ∧ Ite E b u v y) ↔ T y := by
  constructor
  · intro ⟨b, u, v, hb, hu, _, h⟩
    exact h.1 hb ▸ hu
  · intro h
    obtain ⟨b, hb⟩ := empt_ex Z
    obtain ⟨v, hv, _, _⟩ := hU
    exact ⟨b, y, v, hb, h, hv, fun _ => rfl, fun k => (k hb).elim⟩

theorem iota_true (T U : M → Prop) (C y : M) (hT : Val E T C) :
    (∃ b u v, One E b ∧ T u ∧ U v ∧ Ite E b u v y) ↔ U y := by
  constructor
  · intro ⟨b, u, v, hb, _, hv, h⟩
    exact h.2 (one_not_empt Z b hb) ▸ hv
  · intro h
    obtain ⟨b, hb⟩ := one_ex Z
    obtain ⟨u, hu, _, _⟩ := hT
    exact ⟨b, u, y, hb, hu, h, fun k => (one_not_empt Z b hb k).elim, fun _ => rfl⟩

theorem funext_val (G T S : M → Prop) (A B F : M) (hF : FunSp E A B F) (hG : ∀ x, G x ↔ E x A)
    (hT : Val E T F) (hS : Val E S F)
    (h : ∀ x, G x → ∃ y, (∃ f a, T f ∧ a = x ∧ App E f a y) ∧ (∃ f a, S f ∧ a = x ∧ App E f a y)) :
    ∃ f, T f ∧ S f := by
  obtain ⟨f, tf, hf, uf⟩ := hT
  obtain ⟨g, sg, hg, ug⟩ := hS
  have e : g = f := fun_ext Z A B F f g hF hf hg fun x hx => by
    obtain ⟨y, ⟨f', a, tf', ha, h1⟩, ⟨g', b, sg', hb, h2⟩⟩ := h x ((hG x).2 hx)
    exact ⟨y, app_cast Z f f' x a y (uf f' tf') ha h1, app_cast Z g g' x b y (ug g' sg') hb h2⟩
  exact ⟨f, tf, e ▸ sg⟩

theorem two_ind (P : M → Prop) (N t : M) (hN : Two E N) (ht : E t N) (h0 : ∀ x, Empt E x → P x)
    (h1 : ∀ x, One E x → P x) : P t :=
  ((hN t).1 ht).elim (h0 t) (h1 t)

theorem two_ne (h : ∃ y, Empt E y ∧ One E y) : False := by
  obtain ⟨y, h0, h1⟩ := h
  exact one_not_empt Z y h1 h0

/-! ### Natural numbers -/

theorem omega_uniq (N N' : M) (h : Omega E N) (h' : Omega E N') : N' = N :=
  ext_uniq Z (fun n => ∀ I, Induct E I → E n I) N N' h h'

theorem omega_ex : ∃ N, Omega E N := by
  obtain ⟨W, hW⟩ := Z.infinity
  obtain ⟨N, hN⟩ := Z.separation (fun n => ∀ I, Induct E I → E n I) W
  exact ⟨N, fun n => ⟨fun k => ((hN n).1 k).2, fun k => (hN n).2 ⟨k W hW, k⟩⟩⟩

theorem succ_uniq (n s s' : M) (h : Succ E s n) (h' : Succ E s' n) : s' = s :=
  ext_uniq Z (fun w => E w n ∨ w = n) s s' h h'

theorem succ_ex (n : M) : ∃ s, Succ E s n := by
  obtain ⟨o, ho⟩ := Z.pairing n n
  obtain ⟨p, hp⟩ := Z.pairing n o
  obtain ⟨s, hs⟩ := Z.union p
  refine ⟨s, fun w => ⟨fun k => ?_, fun k => ?_⟩⟩
  · obtain ⟨y, hy, hw⟩ := (hs w).1 k
    refine ((hp y).1 hy).elim (fun e => ?_) (fun e => ?_)
    · subst e; exact Or.inl hw
    · subst e; exact Or.inr (((ho w).1 hw).elim (fun e => e) (fun e => e))
  · exact (hs w).2 (k.elim (fun k => ⟨n, (hp n).2 (Or.inl rfl), k⟩)
      (fun k => ⟨o, (hp o).2 (Or.inr rfl), (ho w).2 (Or.inl k)⟩))

theorem zero_mem (N e : M) (hN : Omega E N) (he : Empt E e) : E e N :=
  (hN e).2 fun I hI => by
    obtain ⟨e', h, he'⟩ := hI.1
    have q : e = e' := empt_uniq Z e' e he' he
    subst q
    exact h

theorem succ_mem (N n s : M) (hN : Omega E N) (hn : E n N) (hs : Succ E s n) : E s N :=
  (hN s).2 fun I hI => by
    obtain ⟨s', h, hs'⟩ := hI.2 n ((hN n).1 hn I hI)
    have q : s = s' := succ_uniq Z n s' s hs' hs
    subst q
    exact h

theorem nat_ind (P : M → Prop) (N t : M) (hN : Omega E N) (ht : E t N)
    (h0 : ∀ e, Empt E e → P e) (hS : ∀ n, E n N → P n → ∀ s, Succ E s n → P s) : P t := by
  obtain ⟨S, h⟩ := Z.separation P N
  have hI : Induct E S := by
    refine ⟨?_, fun n hn => ?_⟩
    · obtain ⟨e, he⟩ := empt_ex Z
      exact ⟨e, (h e).2 ⟨zero_mem Z N e hN he, h0 e he⟩, he⟩
    · obtain ⟨s, hs⟩ := succ_ex Z n
      have hn := (h n).1 hn
      exact ⟨s, (h s).2 ⟨succ_mem Z N n s hN hn.1 hs, hS n hn.1 hn.2 s hs⟩, hs⟩
  exact ((h t).1 ((hN t).1 ht S hI)).2

theorem succ_ne (n s : M) (h : Succ E s n) (h' : Empt E s) : False := h' n ((h n).2 (Or.inr rfl))

theorem succ_inj (n m s : M) (h : Succ E s n) (h' : Succ E s m) : m = n := by
  refine ((h m).1 ((h' m).2 (Or.inr rfl))).elim (fun hmn => ?_) (fun e => e)
  refine ((h' n).1 ((h n).2 (Or.inr rfl))).elim (fun hnm => ?_) (fun e => e.symm)
  obtain ⟨p, hp⟩ := Z.pairing n m
  obtain ⟨y, hy, hd⟩ := Z.regularity p ⟨n, (hp n).2 (Or.inl rfl)⟩
  refine ((hp y).1 hy).elim (fun e => ?_) (fun e => ?_)
  · subst e
    exact (hd m hmn ((hp m).2 (Or.inr rfl))).elim
  · subst e
    exact (hd n hnm ((hp n).2 (Or.inl rfl))).elim

/-! ### Primitive recursion

`N = ω`, `F = C ^ C`, `G = F ^ N`, `z ∈ C`, `s ∈ G`. -/

theorem step_fun (N C F G s n v g w : M) (hF : FunSp E C C F) (hG : FunSp E N F G) (hs : E s G)
    (hg : App E s n g) (hw : App E g v w) : E w C :=
  (app_mem Z C C F g v w hF (app_mem Z N F G s n g hG hs hg).2 hw).2

theorem rec_zero (z s e : M) (he : Empt E e) : Rec E z s e z := fun _ hR => hR.1 e he

theorem rec_succ (z s n v m g w : M) (h : Rec E z s n v) (hm : Succ E m n) (hg : App E s n g)
    (hw : App E g v w) : Rec E z s m w := fun R hR => hR.2 n v m g w (h R hR) hm hg hw

/-- A predicate on `N × C` that is closed under the recursion equations holds of all values. -/
theorem rec_ind (P : M → M → Prop) (N C F G z s n y : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hz : E z C) (hs : E s G) (h : Rec E z s n y)
    (h0 : ∀ e, Empt E e → P e z)
    (hS : ∀ n v m g w, E n N → P n v → Succ E m n → App E s n g → App E g v w → P m w) :
    E y C ∧ P n y := by
  obtain ⟨X, hX⟩ := prod_ex Z N C
  obtain ⟨R, hR⟩ := Z.separation (fun p => ∀ a b, OPair E p a b → P a b) X
  have mk : ∀ a b, E a N → E b C → P a b → App E R a b := by
    intro a b ha hb hab
    obtain ⟨p, hp⟩ := opair_ex Z a b
    refine ⟨p, hp, (hR p).2 ⟨(hX p).2 ⟨a, b, ha, hb, hp⟩, fun a' b' hp' => ?_⟩⟩
    have e : a' = a := opair_fst Z a b a' b' p hp hp'
    subst e
    have e : b' = b := opair_snd Z a' b b' p hp hp'
    subst e
    exact hab
  have get : ∀ a b, App E R a b → E a N ∧ E b C ∧ P a b := by
    intro a b ⟨p, hp, hpR⟩
    have k := (hR p).1 hpR
    obtain ⟨a', b', ha, hb, hp'⟩ := (hX p).1 k.1
    have e : a' = a := opair_fst Z a b a' b' p hp hp'
    subst e
    have e : b' = b := opair_snd Z a' b b' p hp hp'
    subst e
    exact ⟨ha, hb, k.2 a' b' hp⟩
  have hc : RecClosed E z s R := by
    refine ⟨fun e he => mk e z (zero_mem Z N e hN he) hz (h0 e he), ?_⟩
    intro n v m g w hnv hm hg hw
    have k := get n v hnv
    exact mk m w (succ_mem Z N n m hN k.1 hm) (step_fun Z N C F G s n v g w hF hG hs hg hw)
      (hS n v m g w k.1 k.2.2 hm hg hw)
  exact (get n y (h R hc)).2

theorem rec_zero_uniq (N C F G z s e y : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hz : E z C) (hs : E s G) (he : Empt E e) (h : Rec E z s e y) : y = z :=
  (rec_ind Z (fun a b => Empt E a → b = z) N C F G z s e y hN hF hG hz hs h (fun _ _ _ => rfl)
    (fun n _ m _ _ _ _ hm _ _ k => (succ_ne Z n m hm k).elim)).2 he

theorem rec_succ_inv (N C F G z s n m y : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hz : E z C) (hs : E s G) (hm : Succ E m n) (h : Rec E z s m y) :
    ∃ v g, Rec E z s n v ∧ App E s n g ∧ App E g v y :=
  ((rec_ind Z (fun a b => Rec E z s a b ∧
      (Succ E a n → ∃ v g, Rec E z s n v ∧ App E s n g ∧ App E g v b)) N C F G z s m y hN hF hG hz hs h
    (fun e he => ⟨rec_zero Z z s e he, fun k => (succ_ne Z n e k he).elim⟩)
    (fun k v m' g w _ hv hm' hg hw => ⟨rec_succ Z z s k v m' g w hv.1 hm' hg hw, fun q => by
      have e : k = n := succ_inj Z n k m' q hm'
      subst e
      exact ⟨v, g, hv.1, hg, hw⟩⟩)).2).2 hm

theorem rec_ex (N C F G z s n : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hz : E z C) (hs : E s G) (hn : E n N) :
    ∃ y, Rec E z s n y ∧ E y C ∧ ∀ y', Rec E z s n y' → y' = y :=
  nat_ind Z (fun n => ∃ y, Rec E z s n y ∧ E y C ∧ ∀ y', Rec E z s n y' → y' = y) N n hN hn
    (fun e he => ⟨z, rec_zero Z z s e he, hz,
      fun y' h => rec_zero_uniq Z N C F G z s e y' hN hF hG hz hs he h⟩)
    (fun n hn ⟨v, hv, hvC, uv⟩ m hm => by
      obtain ⟨g, hg, hgF, _⟩ := app_spec Z N F G s n hG hs hn
      obtain ⟨w, hw, hwC, _⟩ := app_spec Z C C F g v hF hgF hvC
      refine ⟨w, rec_succ Z z s n v m g w hv hm hg hw, hwC, fun y' h => ?_⟩
      obtain ⟨v', g', hv', hg', hw'⟩ := rec_succ_inv Z N C F G z s n m y' hN hF hG hz hs hm h
      have e := uv v' hv'
      subst e
      have e : g = g' := app_fun Z N F G s n g' g hG hs hg' hg
      subst e
      exact app_fun Z C C F g v' w y' hF hgF hw hw')

/-! ### Values and conversions for `Nat` -/

theorem zero_val (Y : M) (h : Omega E Y) : Val E (fun y => Empt E y) Y :=
  empt_val Z Y fun z hz => zero_mem Z Y z h hz

theorem succ_spec (N n : M) (hN : Omega E N) (hn : E n N) :
    ∃ s, Succ E s n ∧ E s N ∧ ∀ s', Succ E s' n → s' = s := by
  obtain ⟨s, hs⟩ := succ_ex Z n
  exact ⟨s, hs, succ_mem Z N n s hN hn hs, fun s' hs' => succ_uniq Z n s s' hs hs'⟩

theorem succ_cast (n n' s : M) (e : n' = n) (h : Succ E s n') : Succ E s n := e ▸ h

theorem succ_val (T : M → Prop) (N : M) (hN : Omega E N) (hT : Val E T N) :
    Val E (fun y => ∃ n, T n ∧ Succ E y n) N := by
  obtain ⟨n, tn, hn, un⟩ := hT
  obtain ⟨s, hs, hsN, us⟩ := succ_spec Z N n hN hn
  exact ⟨s, ⟨n, tn, hs⟩, hsN, fun s' ⟨n', tn', hs'⟩ => us s' (succ_cast Z n n' s' (un n' tn') hs')⟩

theorem rec_cast (z z' s s' n n' y : M) (e : z' = z) (e' : s' = s) (e'' : n' = n)
    (h : Rec E z' s' n' y) : Rec E z s n y := by
  subst e; subst e'; subst e''; exact h

theorem rec_val (T S U : M → Prop) (N C F G : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hT : Val E T C) (hS : Val E S G) (hU : Val E U N) :
    Val E (fun y => ∃ z s n, T z ∧ S s ∧ U n ∧ Rec E z s n y) C := by
  obtain ⟨z, tz, hz, uz⟩ := hT
  obtain ⟨s, ts, hs, us⟩ := hS
  obtain ⟨n, tn, hn, un⟩ := hU
  obtain ⟨y, hy, hyC, uy⟩ := rec_ex Z N C F G z s n hN hF hG hz hs hn
  exact ⟨y, ⟨z, s, n, tz, ts, tn, hy⟩, hyC, fun y' ⟨z', s', n', tz', ts', tn', hy'⟩ =>
    uy y' (rec_cast Z z z' s s' n n' y' (uz z' tz') (us s' ts') (un n' tn') hy')⟩

theorem iota_zero (T S : M → Prop) (N C F G y : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hT : Val E T C) (hS : Val E S G) :
    (∃ z s n, T z ∧ S s ∧ Empt E n ∧ Rec E z s n y) ↔ T y := by
  obtain ⟨s, ts, hs, us⟩ := hS
  constructor
  · intro ⟨z, s', n, tz, ts', hn, h⟩
    obtain ⟨z', _, hz', uz⟩ := hT
    exact rec_zero_uniq Z N C F G z s n y hN hF hG (mem_cast Z z' z C (uz z tz) hz') hs hn
      (rec_cast Z z z s s' n n y rfl (us s' ts') rfl h) ▸ tz
  · intro ty
    obtain ⟨n, hn⟩ := empt_ex Z
    exact ⟨y, s, n, ty, ts, hn, rec_zero Z y s n hn⟩

theorem iota_succ (T S U : M → Prop) (N C F G y : M) (hN : Omega E N) (hF : FunSp E C C F)
    (hG : FunSp E N F G) (hT : Val E T C) (hS : Val E S G) (hU : Val E U N) :
    (∃ z s m, T z ∧ S s ∧ (∃ n, U n ∧ Succ E m n) ∧ Rec E z s m y) ↔
    (∃ g v, (∃ s n, S s ∧ U n ∧ App E s n g) ∧ (∃ z s n, T z ∧ S s ∧ U n ∧ Rec E z s n v) ∧
      App E g v y) := by
  obtain ⟨s, ts, hs, us⟩ := hS
  constructor
  · intro ⟨z, s', m, tz, ts', ⟨n, tn, hm⟩, h⟩
    obtain ⟨z', _, hz', uz⟩ := hT
    obtain ⟨v, g, hv, hg, hy⟩ := rec_succ_inv Z N C F G z s n m y hN hF hG
      (mem_cast Z z' z C (uz z tz) hz') hs hm (rec_cast Z z z s s' m m y rfl (us s' ts') rfl h)
    exact ⟨g, v, ⟨s, n, ts, tn, hg⟩, ⟨z, s, n, tz, ts, tn, hv⟩, hy⟩
  · intro ⟨g, v, ⟨s1, n1, ts1, tn1, hg⟩, ⟨z, s2, n2, tz, ts2, tn2, hv⟩, hy⟩
    obtain ⟨n, tn, _, un⟩ := hU
    obtain ⟨m, hm⟩ := succ_ex Z n
    exact ⟨z, s, m, tz, ts, ⟨n, tn, hm⟩, rec_succ Z z s n v m g y
      (rec_cast Z z z s s2 n n2 v rfl (us s2 ts2) (un n2 tn2) hv) hm
      (app_cast Z s s1 n n1 g (us s1 ts1) (un n1 tn1) hg) hy⟩

end Lib

end Lean2ZFC.ZF
