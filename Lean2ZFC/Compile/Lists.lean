import Lean2ZFC.Build.Library
import Lean2ZFC.PureZFC.Rel
import Lean2ZFC.PureZFC.Sound

/-! Equations between lists over an arbitrary set. The expected formula is
computed from the two terms alone. Proofs come from the extracted laws in
`ZF/Lists.lean`, and a law may require others, which the caller must supply. -/
namespace Lean2ZFC.Lists
open PureZFC Formula Build

/-! ## Relations as formulas

**Part of the trusted reading of certified statements**, like `PureZFC/Rel.lean`.
Each `sat_` theorem says which Lean definition in `ZF/Lists.lean` a formula means. -/

def isNil (p : Nat) : Formula := exs 1 [isEmpty 0, isOPair (p+1) 0 0]

/-- The four witnesses n, f, m, g have indices 3 to 0. -/
def isCons (x p q : Nat) : Formula :=
  exs 4 [isOPair (p+4) 3 2, isOPair (q+4) 1 0, isSucc 1 3, isDom 1 0,
    .all (.imp (isEmpty 0) (isIs 1 0 (x+5))),
    alls 3 (.imp (isApp 5 2 0) (.imp (isSucc 1 2) (isIs 3 1 0)))]

/-- `step` is read below the binders x, p, r, q, y with indices 4 to 0. -/
def isListClosed (A z R : Nat) (step : Formula) : Formula :=
  exs 0 [.all (.imp (isNil 0) (isApp (R+1) 0 (z+1))),
    alls 5 (.imp (.mem 4 (A+5)) (.imp (isApp (R+5) 3 2)
      (.imp (isCons 4 3 1) (.imp step (isApp (R+5) 1 0)))))]

/-- `step` is read below one more binder, the relation R. -/
def isListRec (A z q y : Nat) (step : Formula) : Formula :=
  .all (.imp (isListClosed (A+1) (z+1) 0 step) (isApp 0 (q+1) (y+1)))

def isAppend (A p q w : Nat) : Formula := isListRec A q p w (isCons 4 2 0)

def isSnoc (A x r y : Nat) : Formula :=
  exs 2 [isNil 1, isCons (x+2) 1 0, isAppend (A+2) (r+2) 0 (y+2)]

def isReverse (A p w : Nat) : Formula :=
  exs 1 [isNil 0, isListRec (A+1) 0 (p+1) (w+1) (isSnoc (A+7) 4 2 0)]

def isList (N A p : Nat) : Formula :=
  exs 2 [.mem 1 (N+2), isFun 1 (A+2) 0, isOPair (p+2) 1 0]

section Meaning
variable {M : Type} (E : M → M → Prop) (v : Nat → M)

theorem sat_isNil (p : Nat) : Sat E v (isNil p) ↔ ZF.Nil E (v p) := by
  simp only [scons_zero, scons_succ, isNil, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_isEmpty,
    sat_isOPair, ZF.Nil]

theorem sat_isCons (x p q : Nat) : Sat E v (isCons x p q) ↔ ZF.Cons E (v x) (v p) (v q) := by
  simp only [scons_zero, scons_succ, isCons, alls, sat_exs_succ, sat_exs_cons, sat_exs_one,
    sat_all, sat_imp, sat_isOPair, sat_isSucc, sat_isDom, sat_isEmpty, sat_isIs, sat_isApp, ZF.Cons]

theorem sat_isListRec (A z q y : Nat) (step : Formula) (T : M → M → M → Prop)
    (h : ∀ R x p r q' y', Sat E (scons y' (scons q' (scons r (scons p (scons x (scons R v)))))) step ↔
      T x r y') : Sat E v (isListRec A z q y step) ↔ ZF.ListRec E (v A) (v z) T (v q) (v y) := by
  simp only [scons_zero, scons_succ, isListRec, isListClosed, alls, sat_exs_cons, sat_exs_one,
    sat_all, sat_imp, sat_mem, sat_isNil, sat_isCons, sat_isApp, h, ZF.ListRec, ZF.ListClosed]

theorem sat_isAppend (A p q w : Nat) :
    Sat E v (isAppend A p q w) ↔ ZF.Append E (v A) (v p) (v q) (v w) :=
  sat_isListRec E v A q p w _ (ZF.Cons E) fun _ _ _ _ _ _ => sat_isCons E _ 4 2 0

theorem sat_isSnoc (A x r y : Nat) :
    Sat E v (isSnoc A x r y) ↔ ZF.Snoc E (v A) (v x) (v r) (v y) := by
  simp only [scons_zero, scons_succ, isSnoc, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_isNil,
    sat_isCons, sat_isAppend, ZF.Snoc]

theorem sat_isReverse (A p w : Nat) :
    Sat E v (isReverse A p w) ↔ ZF.Reverse E (v A) (v p) (v w) := by
  have h : ∀ e : M, Sat E (scons e v) (isListRec (A+1) 0 (p+1) (w+1) (isSnoc (A+7) 4 2 0)) ↔
      ZF.ListRec E (v A) e (ZF.Snoc E (v A)) (v p) (v w) := fun e =>
    sat_isListRec E (scons e v) (A+1) 0 (p+1) (w+1) _ _ fun _ _ _ _ _ _ => sat_isSnoc E _ (A+7) 4 2 0
  simp only [scons_zero, isReverse, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_isNil, h, ZF.Reverse]

theorem sat_isList (N A p : Nat) :
    Sat E v (isList N A p) ↔ ZF.Sequence E (v N) (v A) (v p) := by
  simp only [scons_zero, scons_succ, isList, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_mem,
    sat_isFun, sat_isOPair, ZF.Sequence]

end Meaning

/-! ## Terms and goals -/

/-- List variables are numbered in the order of the statement, from zero. -/
inductive ListTerm where
  | var (i : Nat)
  | nil
  | append (s t : ListTerm)
  | reverse (s : ListTerm)
  deriving DecidableEq, Repr

/-- What the statement says about the element set. -/
inductive Carrier where
  | any
  | nonempty
  | empty
  deriving DecidableEq, Repr

structure Goal where
  carrier : Carrier := .any
  vars : Nat
  lhs : ListTerm
  rhs : ListTerm
  deriving DecidableEq, Repr

def ListTerm.scoped (n : Nat) : ListTerm → Bool
  | .var i => i < n
  | .nil => true
  | .append s t => s.scoped n && t.scoped n
  | .reverse s => s.scoped n

/-- The formula saying that w is the value of a term. Every compound argument
gets a witness of its own. A variable is used directly. `ρ` locates variables. -/
def ListTerm.value (ρ : Nat → Nat) (A : Nat) : ListTerm → Nat → Formula
  | .var i, w => .eq w (ρ i)
  | .nil, w => isNil w
  | .append (.var i) (.var j), w => isAppend A (ρ i) (ρ j) w
  | .append (.var i) t, w => exs 1 [t.value (ρ · + 1) (A+1) 0, isAppend (A+1) (ρ i + 1) 0 (w+1)]
  | .append s (.var j), w => exs 1 [s.value (ρ · + 1) (A+1) 0, isAppend (A+1) 0 (ρ j + 1) (w+1)]
  | .append s t, w => exs 2 [s.value (ρ · + 2) (A+2) 1, t.value (ρ · + 2) (A+2) 0,
      isAppend (A+2) 1 0 (w+2)]
  | .reverse (.var i), w => isReverse A (ρ i) w
  | .reverse s, w => exs 1 [s.value (ρ · + 1) (A+1) 0, isReverse (A+1) 0 (w+1)]

/-- The same reading in ordinary Lean notation. -/
def ListTerm.Value {M : Type} (E : M → M → Prop) (A : M) (ρ : Nat → M) : ListTerm → M → Prop
  | .var i, w => w = ρ i
  | .nil, w => ZF.Nil E w
  | .append s t, w => ∃ a b, s.Value E A ρ a ∧ t.Value E A ρ b ∧ ZF.Append E A a b w
  | .reverse s, w => ∃ a, s.Value E A ρ a ∧ ZF.Reverse E A a w

theorem sat_value {M : Type} (E : M → M → Prop) (t : ListTerm) (ρ : Nat → Nat) (A w : Nat)
    (v : Nat → M) :
    Sat E v (t.value ρ A w) ↔ t.Value E (v A) (fun i => v (ρ i)) (v w) := by
  fun_induction ListTerm.value ρ A t w generalizing v <;>
    simp_all only [ListTerm.Value, sat_eq, sat_isNil, sat_isAppend, sat_isReverse, sat_exs_succ,
      sat_exs_cons, sat_exs_one, scons_zero, scons_succ, exists_and_left, exists_eq_left]

/-- The outer variables are ω, the element set A and then the lists. -/
def Goal.premises (g : Goal) : List Formula :=
  let n := g.vars+2
  let carrier := match g.carrier with
    | .any => []
    | .nonempty => [exs 1 [.mem 0 (n-1)]]
    | .empty => [isEmpty (n-2)]
  isOmega (n-1) :: carrier ++ (List.range g.vars).map fun i => isList (n-1) (n-2) (n-3-i)

/-- Both sides have a common value. -/
def Goal.equation (g : Goal) : Formula :=
  let n := g.vars+2
  exs 1 [g.lhs.value (n-2 - ·) (n-1) 0, g.rhs.value (n-2 - ·) (n-1) 0]

def Goal.statement (g : Goal) : Formula :=
  alls (g.vars+2) (g.premises.foldr .imp g.equation)

def Goal.scoped (g : Goal) : Bool := g.lhs.scoped g.vars && g.rhs.scoped g.vars

/-! ### What a whole statement says -/

def Carrier.Holds {M : Type} (E : M → M → Prop) (A : M) : Carrier → Prop
  | .any => True
  | .nonempty => ∃ x, E x A
  | .empty => ZF.Empt E A

/-- The goal in ordinary Lean notation, for every set A and all lists over A. -/
def Goal.Holds {M : Type} (E : M → M → Prop) (g : Goal) : Prop :=
  ∀ (N A : M) (ρ : Nat → M), ZF.Omega E N → g.carrier.Holds E A →
    (∀ i, i < g.vars → ZF.Sequence E N A (ρ i)) →
    ∃ w, g.lhs.Value E A ρ w ∧ g.rhs.Value E A ρ w

section Statement
variable {M : Type} (E : M → M → Prop)

theorem value_congr (t : ListTerm) (n : Nat) (A : M) (ρ ρ' : Nat → M) (ht : t.scoped n = true)
    (h : ∀ i, i < n → ρ i = ρ' i) (w : M) : t.Value E A ρ w ↔ t.Value E A ρ' w := by
  induction t generalizing w with
  | var i => simp only [ListTerm.Value, h i (by simpa [ListTerm.scoped] using ht)]
  | nil => exact Iff.rfl
  | append s t hs ht' =>
    simp only [ListTerm.scoped, Bool.and_eq_true] at ht
    simp only [ListTerm.Value, hs ht.1, ht' ht.2]
  | reverse s hs => simp only [ListTerm.Value, hs ht]

theorem sat_alls (φ : Formula) : ∀ (k : Nat) (v : Nat → M), Sat E v (alls k φ) ↔
    ∀ u : Nat → M, Sat E (fun i => if i < k then u i else v (i-k)) φ
  | 0, v => ⟨fun h _ => h, fun h => h v⟩
  | k+1, v => by
    have glue (u : Nat → M) (x : M) (hx : u k = x) :
        (fun i => if i < k then u i else scons x v (i-k)) =
          fun i => if i < k+1 then u i else v (i-(k+1)) := by
      funext i
      by_cases h : i < k
      · simp [h, Nat.lt_succ_of_lt h]
      · by_cases e : i = k
        · simp [e, hx]
        · have h' : ¬ i < k+1 := by omega
          have : i - k = (i - (k+1)) + 1 := by omega
          simp only [h, h', ite_false, this, scons_succ]
    constructor
    · intro h u
      have := (sat_alls φ k _).1 (h (u k)) u
      rwa [glue u _ rfl] at this
    · intro h x
      refine (sat_alls φ k _).2 fun u => ?_
      have := h fun i => if i = k then x else u i
      rw [← glue _ x (by simp)] at this
      have same : (fun i => if i < k then (if i = k then x else u i) else scons x v (i-k)) =
          fun i => if i < k then u i else scons x v (i-k) := by
        funext i
        by_cases h : i < k
        · simp [h, Nat.ne_of_lt h]
        · simp [h]
      rwa [same] at this

theorem sat_imps (c : Formula) (v : Nat → M) : ∀ l : List Formula,
    Sat E v (l.foldr .imp c) ↔ ((∀ p, p ∈ l → Sat E v p) → Sat E v c)
  | [] => by simp
  | p :: l => by simp [sat_imps c v l, sat_imp]

/-- The premises and the equation under an assignment to the outer variables. -/
theorem sat_goal (g : Goal) (hg : g.scoped = true) (v : Nat → M) :
    Sat E v (g.premises.foldr .imp g.equation) ↔
      (ZF.Omega E (v (g.vars+1)) → g.carrier.Holds E (v g.vars) →
        (∀ i, i < g.vars → ZF.Sequence E (v (g.vars+1)) (v g.vars) (v (g.vars-1-i))) →
        ∃ w, g.lhs.Value E (v g.vars) (fun i => v (g.vars-1-i)) w ∧
          g.rhs.Value E (v g.vars) (fun i => v (g.vars-1-i)) w) := by
  simp only [Goal.scoped, Bool.and_eq_true] at hg
  have eqn : Sat E v g.equation ↔ ∃ w, g.lhs.Value E (v g.vars) (fun i => v (g.vars-1-i)) w ∧
      g.rhs.Value E (v g.vars) (fun i => v (g.vars-1-i)) w := by
    have side (t : ListTerm) (ht : t.scoped g.vars = true) (x : M) :
        t.Value E (v g.vars) (fun i => scons x v (g.vars+2-2-i)) x ↔
          t.Value E (v g.vars) (fun i => v (g.vars-1-i)) x :=
      value_congr E t g.vars _ _ _ ht (fun i hi => by
        have : g.vars+2-2-i = (g.vars-1-i)+1 := by omega
        rw [this, scons_succ]) x
    have pred : g.vars+2-1 = g.vars+1 := rfl
    simp only [Goal.equation, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_value, pred, scons_succ,
      scons_zero, side _ hg.1, side _ hg.2]
  have lists : (∀ i, i < g.vars → Sat E v (isList (g.vars+1) g.vars (g.vars+2-3-i))) ↔
      ∀ i, i < g.vars → ZF.Sequence E (v (g.vars+1)) (v g.vars) (v (g.vars-1-i)) :=
    forall_congr' fun i => by
      have : g.vars+2-3-i = g.vars-1-i := by omega
      rw [sat_isList, this]
  have pred : g.vars+2-1 = g.vars+1 := rfl
  have pred2 : g.vars+2-2 = g.vars := rfl
  rw [sat_imps, eqn, ← lists]
  cases hc : g.carrier <;>
    simp [Goal.premises, hc, Carrier.Holds, sat_isOmega, sat_isEmpty, sat_exs_succ, sat_exs_one,
      sat_mem, pred, pred2]

/-- The statement is true in a structure exactly when the goal holds there. -/
theorem statement_sat (g : Goal) (hg : g.scoped = true) (v : Nat → M) :
    Sat E v g.statement ↔ g.Holds E := by
  rw [Goal.statement, sat_alls]
  constructor
  · intro h N A ρ
    have := (sat_goal E g hg _).1 (h fun j => if j = g.vars+1 then N else if j = g.vars then A
      else ρ (g.vars-1-j))
    have names : ∀ i, i < g.vars → (fun j => if j < g.vars+2 then (if j = g.vars+1 then N else
        if j = g.vars then A else ρ (g.vars-1-j)) else v (j-(g.vars+2))) (g.vars-1-i) = ρ i := by
      intro i hi
      have h1 : g.vars-1-i < g.vars+2 := by omega
      have h2 : ¬ g.vars-1-i = g.vars+1 := by omega
      have h3 : ¬ g.vars-1-i = g.vars := by omega
      have h4 : g.vars-1-(g.vars-1-i) = i := by omega
      simp only [h1, h2, h3, h4, ite_true, ite_false]
    have hN : g.vars+1 < g.vars+2 := by omega
    have hA : g.vars < g.vars+2 := by omega
    have hne : ¬ g.vars = g.vars+1 := by omega
    simp only [hN, hA, hne, ite_true, ite_false] at this
    simp only [Goal.scoped, Bool.and_eq_true] at hg
    intro hω hc hl
    obtain ⟨w, l, r⟩ := this hω hc fun i hi => by
      have e := names i hi
      simp only at e
      rw [e]
      exact hl i hi
    exact ⟨w, (value_congr E _ _ _ _ _ hg.1 names w).1 l, (value_congr E _ _ _ _ _ hg.2 names w).1 r⟩
  · exact fun h u => (sat_goal E g hg _).2 (h _ _ _)

end Statement

/-! ## Laws and proofs -/

inductive Law where
  | appendNil | appendAssoc | reverseAppend | regroup
  deriving DecidableEq, Repr

namespace Law

def all : List Law := [.appendNil, .appendAssoc, .reverseAppend, .regroup]
def base : List Law := [.appendNil, .appendAssoc, .reverseAppend]

def name : Law → String
  | .appendNil => "append_nil"
  | .appendAssoc => "append_assoc"
  | .reverseAppend => "reverse_append"
  | .regroup => "regroup"

def goal : Law → Goal
  | .appendNil => ⟨.any, 1, .append (.var 0) .nil, .var 0⟩
  | .appendAssoc => ⟨.any, 3, .append (.var 0) (.append (.var 1) (.var 2)),
      .append (.append (.var 0) (.var 1)) (.var 2)⟩
  | .reverseAppend => ⟨.any, 2, .reverse (.append (.var 0) (.var 1)),
      .append (.reverse (.var 1)) (.reverse (.var 0))⟩
  | .regroup => ⟨.any, 3,
      .reverse (.append (.append (.var 0) (.var 1)) (.append (.var 2) .nil)),
      .append (.append (.reverse (.var 2)) (.reverse (.var 1))) (.reverse (.var 0))⟩

/-- Laws that the proof uses as lemmas. The first three use induction. -/
def requires : Law → List Law
  | .regroup => base
  | _ => []

end Law

/-- Instantiate the variables of a pattern by variables. -/
private def matchTerm (σ : List (Nat × Nat)) : ListTerm → ListTerm → Option (List (Nat × Nat))
  | .var i, .var j => match List.lookup i σ with
    | some k => if k = j then some σ else none
    | none => some ((i, j) :: σ)
  | .nil, .nil => some σ
  | .append s t, .append s' t' => do matchTerm (← matchTerm σ s s') t t'
  | .reverse s, .reverse s' => matchTerm σ s s'
  | _, _ => none

/-- Reasons for not producing a certificate. They are kept apart, since only
`missing` says something about proofs, and no kind says that a goal is false. -/
inductive Failure where
  | unsupported (what : String)
  | missing (what : String)
  | limit (what : String)
  | internal (what : String)
  deriving DecidableEq, Repr

instance : ToString Failure := ⟨fun
  | .unsupported s => s!"unsupported feature: {s}"
  | .missing s => s!"missing proof: {s}"
  | .limit s => s!"resource limit: {s}"
  | .internal s => s!"internal error: {s}"⟩

def maxVars : Nat := 16

structure Match where
  law : Law
  args : List Nat
  flipped : Bool

private def matchLaw (g : Goal) (law : Law) (flipped : Bool) : Option Match := do
  let (l, r) := if flipped then (g.rhs, g.lhs) else (g.lhs, g.rhs)
  let σ ← matchTerm (← matchTerm [] law.goal.lhs l) law.goal.rhs r
  return ⟨law, ← (List.range law.goal.vars).mapM (List.lookup · σ), flipped⟩

/-- Find a law whose equation has the goal as an instance, in either direction. -/
def findLaw (g : Goal) : Option Match :=
  (Law.all.findSome? (matchLaw g · false)).orElse fun _ => Law.all.findSome? (matchLaw g · true)

/-- Prove a law from the library. Required laws are proved on their own and
passed as premises. Any other premise stays open, and the replay then fails. -/
private def proveLaw (law : Law) (names : List Nat) : M Thm := do
  let mut d ← use s!"law_{law.name}" [] names []
  -- One premise for ω, one for each list and one for each required law. The
  -- count matters, since an existential conclusion is an implication as well.
  for _ in [:1 + law.goal.vars + law.requires.length] do
    let .imp a _ := d.concl | throw s!"law {law.name} has too few premises"
    d ← mp d (← match law.requires.find? (·.goal.statement == a) with
      | some lemma => Pf.run lookup {} (.call s!"law_{lemma.name}" [] []) []
      | none => hyp a)
  return d

/-- Under all quantifiers the variable with level i has the name i. -/
private def proveBody (g : Goal) (m : Match) : M Thm := do
  let named (φ : Formula) := φ.ren fun i => g.vars+1-i
  let mut d ← proveLaw m.law (0 :: 1 :: m.args.map (· + 2))
  if m.flipped then
    -- Slot zero is the common value and the names follow it.
    let side (t : ListTerm) := t.value (· + 3) 2 0
    d ← use "value_swap" [(1, side g.rhs), (1, side g.lhs)] [] [d]
  unless d.concl == named g.equation do throw "law proves a different equation"
  g.premises.reverse.foldlM (fun t a => impI (named a) t) d

private def close (body : M Thm) : Nat → M Thm
  | 0 => body
  | n+1 => allI fun _ => close body n

structure Accepted (g : Goal) (c : ZFCCert) : Prop where
  closed : g.scoped = true
  checked : checkZFC .zfOnly c g.statement = true

/-- Build a certificate and replay it against the statement of the goal. -/
def certify (g : Goal) (available : List Law := Law.base) :
    Except Failure (Match × {c : ZFCCert // Accepted g c}) := do
  if g.vars > maxVars then throw (.limit s!"more than {maxVars} list variables")
  if hs : g.scoped = true then
    let some m := findLaw g | throw (.missing "no law for this equation")
    if let some l := m.law.requires.find? (!available.contains ·) then
      throw (.missing s!"{m.law.name} requires the lemma {l.name}")
    let (_, c) ← (runClosed (close (proveBody g m) (g.vars+2))).mapError .internal
    if h : checkZFC .zfOnly c g.statement = true then return (m, ⟨c, hs, h⟩)
    throw (.internal "the certificate failed its replay")
  else throw (.internal "unbound list variable")

theorem Accepted.derivable {g : Goal} {c : ZFCCert} (h : Accepted g c) :
    Derivable (theoryOf .zfOnly) g.statement := checkZFC_sound .zfOnly c g.statement h.checked

/-- An accepted goal holds in every structure that satisfies the ZF axioms. -/
theorem Accepted.sound {g : Goal} {c : ZFCCert} (h : Accepted g c) {M : Type} (E : M → M → Prop)
    (ax : ∀ ψ, theoryOf .zfOnly ψ → ∀ v, Sat E v ψ) (v : Nat → M) : g.Holds E :=
  (statement_sat E g h.closed v).1
    (Entails.sound h.derivable E ax v fun _ h => absurd h List.not_mem_nil)

end Lean2ZFC.Lists
