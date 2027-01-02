import Lean2ZFC.IZF.Encoding
import Lean2ZFC.IZF.Sound

/-! A small typed source language over Empty, Unit and set parameters.

A goal declares its parameters first. Each is an arbitrary set, possibly empty,
or a predicate on a type. The body quantifies over elements only. There is no
syntax for a set of all sets, for quantifying over sets inside a formula, for
functions or for choice.

`infer` checks a source proof and builds the set proof in one pass. Nothing
relies on that pass being right. `certify` runs the IZF checker against the
translated goal, which depends on the goal alone. -/

namespace Lean2ZFC.IZF.Source
open Formula

/-- Parameters are numbered in the order of declaration, from zero. -/
inductive Ty where
  | empty
  | unit
  | param (i : Nat)
  deriving DecidableEq, Repr

/-- Elements are numbered from the innermost binder, from zero. -/
inductive Term where
  | var (i : Nat)
  | star
  deriving DecidableEq, Repr

inductive Stmt where
  | bot
  | eq (a b : Term)
  | holds (i : Nat) (a : Term)
  | imp (p q : Stmt)
  | conj (p q : Stmt)
  | disj (p q : Stmt)
  | all (A : Ty) (body : Stmt)
  | ex (A : Ty) (body : Stmt)
  deriving DecidableEq, Repr

inductive Param where
  | set
  | pred (A : Ty)
  deriving DecidableEq, Repr

structure Goal where
  params : List Param
  body : Stmt
  deriving DecidableEq, Repr

def Stmt.neg (p : Stmt) : Stmt := .imp p .bot

/-! ## Typing -/

def Ty.check (ps : List Param) : Ty → Except String Unit
  | .empty | .unit => pure ()
  | .param i => match ps[i]? with
    | some .set => pure ()
    | some (.pred _) => throw s!"parameter {i} is a predicate, expected a set"
    | none => throw s!"unknown parameter {i}"

def Term.type (Γ : List Ty) : Term → Except String Ty
  | .star => pure .unit
  | .var i => match Γ[i]? with
    | some A => pure A
    | none => throw s!"unknown element {i}"

def Term.check (Γ : List Ty) (a : Term) (A : Ty) : Except String Unit := do
  unless (← a.type Γ) = A do throw "element has the wrong type"

def Stmt.check (ps : List Param) : List Ty → Stmt → Except String Unit
  | _, .bot => pure ()
  | Γ, .eq a b => do b.check Γ (← a.type Γ)
  | Γ, .holds i a => match ps[i]? with
    | some (.pred A) => a.check Γ A
    | some .set => throw s!"parameter {i} is a set, expected a predicate"
    | none => throw s!"unknown parameter {i}"
  | Γ, .imp p q | Γ, .conj p q | Γ, .disj p q => do p.check ps Γ; q.check ps Γ
  | Γ, .all A p | Γ, .ex A p => do A.check ps; p.check ps (A :: Γ)

/-- A predicate may only mention parameters declared before it. -/
def Goal.check (g : Goal) : Except String Unit := do
  for (p, i) in g.params.zipIdx do
    if let .pred A := p then A.check (g.params.take i)
  g.body.check g.params []

/-! ## Translation

The closed target begins `∀ e, e is empty → ∀ u, u is a unit set → ∀ parameters`.
Under k parameters and n elements, e has index n+k+1 and u has index n+k. Both
sets exist and are unique by `Encoding`, so the two guards assume nothing. -/

def Ty.index (k n : Nat) : Ty → Nat
  | .empty => n+k+1
  | .unit => n+k
  | .param i => n+(k-1-i)

def Term.index (k n : Nat) : Term → Nat
  | .var i => i
  | .star => n+k+1

def Stmt.formula (k : Nat) : Nat → Stmt → Formula
  | _, .bot => .bot
  | n, .eq a b => .eq (a.index k n) (b.index k n)
  | n, .holds i a => .mem (a.index k n) (Ty.index k n (.param i))
  | n, .imp p q => .imp (p.formula k n) (q.formula k n)
  | n, .conj p q => .conj (p.formula k n) (q.formula k n)
  | n, .disj p q => .disj (p.formula k n) (q.formula k n)
  | n, .all A p => .all (.imp (.mem 0 (A.index k (n+1))) (p.formula k (n+1)))
  | n, .ex A p => .ex (.conj (.mem 0 (A.index k (n+1))) (p.formula k (n+1)))

private def repeated {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => f (repeated f k x)

def Goal.formula (g : Goal) : Formula :=
  let k := g.params.length
  .all (.imp (isEmpty 0) (.all (.imp (isUnit 0) (repeated .all k (g.body.formula k 0)))))

/-! ## Agreement

Read the source directly in a Kripke model, with a set for each type and
parameter. The translated body holds exactly when that reading holds. -/

section Agreement
universe u w
variable {W : Type w} {M : Type u}

structure Interp (M : Type u) where
  empty : M
  unit : M
  param : Nat → M

def Ty.val (m : Interp M) : Ty → M
  | .empty => m.empty
  | .unit => m.unit
  | .param i => m.param i

def Term.val (m : Interp M) (v : Nat → M) : Term → M
  | .var i => v i
  | .star => m.empty

def Stmt.Sat (F : Frame W M) (m : Interp M) : W → (Nat → M) → Stmt → Prop
  | _, _, .bot => False
  | s, v, .eq a b => F.eq s (a.val m v) (b.val m v)
  | s, v, .holds i a => F.mem s (a.val m v) (m.param i)
  | s, v, .imp p q => ∀ r, F.next s r → Sat F m r v p → Sat F m r v q
  | s, v, .conj p q => Sat F m s v p ∧ Sat F m s v q
  | s, v, .disj p q => Sat F m s v p ∨ Sat F m s v q
  | s, v, .all A p => ∀ r, F.next s r → ∀ x, F.mem r x (A.val m) → Sat F m r (extend x v) p
  | s, v, .ex A p => ∃ x, F.mem s x (A.val m) ∧ Sat F m s (extend x v) p

def Ty.scoped (k : Nat) : Ty → Bool
  | .param i => i < k
  | _ => true

def Term.scoped (n : Nat) : Term → Bool
  | .var i => i < n
  | .star => true

def Stmt.scoped (k : Nat) : Nat → Stmt → Bool
  | _, .bot => true
  | n, .eq a b => a.scoped n && b.scoped n
  | n, .holds i a => i < k && a.scoped n
  | n, .imp p q | n, .conj p q | n, .disj p q => p.scoped k n && q.scoped k n
  | n, .all A p | n, .ex A p => A.scoped k && p.scoped k (n+1)

/-- The target assignment w lists n elements, then parameters, unit and empty. -/
structure Matches (m : Interp M) (k n : Nat) (v w : Nat → M) : Prop where
  element : ∀ i, i < n → w i = v i
  param : ∀ i, i < k → w (n+(k-1-i)) = m.param i
  unit : w (n+k) = m.unit
  empty : w (n+k+1) = m.empty

variable {m : Interp M} {k n : Nat} {v w : Nat → M}

theorem Matches.push (h : Matches m k n v w) (x : M) :
    Matches m k (n+1) (extend x v) (extend x w) where
  element
    | 0, _ => rfl
    | i+1, hi => h.element i (Nat.lt_of_succ_lt_succ hi)
  param i hi := by rw [Nat.add_right_comm]; exact h.param i hi
  unit := by rw [Nat.add_right_comm]; exact h.unit
  empty := by rw [Nat.add_right_comm n 1 k]; exact h.empty

theorem Matches.ty (h : Matches m k n v w) : ∀ {A : Ty}, A.scoped k → w (A.index k n) = A.val m
  | .empty, _ => h.empty
  | .unit, _ => h.unit
  | .param i, hi => h.param i (of_decide_eq_true hi)

theorem Matches.term (h : Matches m k n v w) :
    ∀ {a : Term}, a.scoped n → w (a.index k n) = a.val m v
  | .var i, hi => h.element i (of_decide_eq_true hi)
  | .star, _ => h.empty

theorem formula_sat (F : Frame W M) (m : Interp M) (k : Nat) :
    ∀ (p : Stmt) (n : Nat) (s : W) {v w : Nat → M}, p.scoped k n → Matches m k n v w →
      (IZF.Sat F s w (p.formula k n) ↔ p.Sat F m s v)
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .eq a b, n, s, _, _, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    simp only [Stmt.formula, IZF.Sat, Stmt.Sat, h.term hp.1, h.term hp.2]
  | .holds i a, n, s, _, _, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [Stmt.formula, IZF.Sat, Stmt.Sat, h.term hp.2, Ty.index, h.param i hp.1]
  | .imp p q, n, s, _, _, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    exact forall_congr' fun r => imp_congr Iff.rfl
      (imp_congr (formula_sat F m k p n r hp.1 h) (formula_sat F m k q n r hp.2 h))
  | .conj p q, n, s, _, _, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    exact and_congr (formula_sat F m k p n s hp.1 h) (formula_sat F m k q n s hp.2 h)
  | .disj p q, n, s, _, _, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    exact or_congr (formula_sat F m k p n s hp.1 h) (formula_sat F m k q n s hp.2 h)
  | .all A p, n, s, v, w, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    have member : ∀ x, extend x w (A.index k (n+1)) = A.val m := fun x => (h.push x).ty hp.1
    have body := fun r x => formula_sat F m k p (n+1) r hp.2 (h.push x)
    simp only [Stmt.formula, IZF.Sat, Stmt.Sat, member, body]
    -- The target tests membership at every later world. One world is enough.
    exact ⟨fun a r hr x hx => a r hr x r (F.refl r) hx,
      fun a r hr x z hz hx => a z (F.trans hr hz) x hx⟩
  | .ex A p, n, s, v, w, hp, h => by
    simp only [Stmt.scoped, Bool.and_eq_true] at hp
    have member : ∀ x, extend x w (A.index k (n+1)) = A.val m := fun x => (h.push x).ty hp.1
    have body := fun x => formula_sat F m k p (n+1) s hp.2 (h.push x)
    simp only [Stmt.formula, IZF.Sat, Stmt.Sat, member, body]
    exact Iff.rfl

end Agreement

/-! ## Proofs -/

def Term.ren (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .star => .star

def Stmt.ren : (Nat → Nat) → Stmt → Stmt
  | _, .bot => .bot
  | f, .eq a b => .eq (a.ren f) (b.ren f)
  | f, .holds i a => .holds i (a.ren f)
  | f, .imp p q => .imp (p.ren f) (q.ren f)
  | f, .conj p q => .conj (p.ren f) (q.ren f)
  | f, .disj p q => .disj (p.ren f) (q.ren f)
  | f, .all A p => .all A (p.ren (liftRen f))
  | f, .ex A p => .ex A (p.ren (liftRen f))

def Stmt.shift (p : Stmt) : Stmt := p.ren Nat.succ

/-- Replace element zero by a term and lower the others. `d` counts binders passed. -/
def Term.subst (a : Term) (d : Nat) : Term → Term
  | .star => .star
  | .var i => if i < d then .var i else if i = d then a.ren (· + d) else .var (i-1)

def Stmt.substAt (a : Term) : Nat → Stmt → Stmt
  | _, .bot => .bot
  | d, .eq b c => .eq (a.subst d b) (a.subst d c)
  | d, .holds i b => .holds i (a.subst d b)
  | d, .imp p q => .imp (p.substAt a d) (q.substAt a d)
  | d, .conj p q => .conj (p.substAt a d) (q.substAt a d)
  | d, .disj p q => .disj (p.substAt a d) (q.substAt a d)
  | d, .all A p => .all A (p.substAt a (d+1))
  | d, .ex A p => .ex A (p.substAt a (d+1))

def Stmt.inst (p : Stmt) (a : Term) : Stmt := p.substAt a 0

/-- Hypothesis zero is the most recent. Typing facts are kept out of this list. -/
inductive Pf where
  | hyp (i : Nat)
  | absurd (goal : Stmt) (d : Pf)
  | impI (p : Stmt) (d : Pf)
  | impE (f x : Pf)
  | andI (l r : Pf)
  | andL (d : Pf)
  | andR (d : Pf)
  | orL (right : Stmt) (d : Pf)
  | orR (left : Stmt) (d : Pf)
  | orE (d l r : Pf)
  | allI (A : Ty) (d : Pf)
  | allE (a : Term) (d : Pf)
  | exI (A : Ty) (body : Stmt) (a : Term) (d : Pf)
  | exE (goal : Stmt) (d branch : Pf)
  | eqRefl (a : Term)
  /-- From a = b and P(a) conclude P(b). -/
  | eqSubst (A : Ty) (body : Stmt) (e d : Pf)
  /-- An element of Empty proves anything. -/
  | emptyElim (goal : Stmt) (a : Term)
  /-- From P(star) conclude P(a) for a : Unit. -/
  | unitElim (body : Stmt) (a : Term) (d : Pf)
  deriving Repr

structure Theorem where
  goal : Goal
  proof : Pf

/-- Where a source fact sits in the target hypotheses. Levels count from the
oldest one. Opening an existential packs a typing fact and a body together. -/
private structure Ref where
  level : Nat
  side : Option (Proof → Proof) := none

private structure Ctx where
  params : List Param
  vars : List (Ty × Ref) := []
  hyps : List (Stmt × Ref) := []
  /-- The oldest two hypotheses say that e is empty and u is a unit set. -/
  size : Nat := 2

namespace Ctx

private def proof (c : Ctx) (r : Ref) : Proof :=
  (r.side.getD id) (.hyp (c.size-1-r.level))

private def types (c : Ctx) : List Ty := c.vars.map Prod.fst
private def emptyLaw (c : Ctx) : Proof := .hyp (c.size-1)
private def unitLaw (c : Ctx) : Proof := .hyp (c.size-2)
private def index (c : Ctx) (a : Term) : Nat := a.index c.params.length c.vars.length
private def tyIndex (c : Ctx) (A : Ty) : Nat := A.index c.params.length c.vars.length
private def formula (c : Ctx) (p : Stmt) : Formula := p.formula c.params.length c.vars.length

private def assume (c : Ctx) (p : Stmt) : Ctx :=
  { c with hyps := (p, ⟨c.size, none⟩) :: c.hyps, size := c.size+1 }

private def push (c : Ctx) (A : Ty) (side : Option (Proof → Proof) := none) : Ctx :=
  { c with vars := (A, ⟨c.size, side⟩) :: c.vars, size := c.size+1,
           hyps := c.hyps.map fun (p, r) => (p.shift, r) }

/-- The set proof that an element belongs to its type. -/
private def typing (c : Ctx) : Term → Except String Proof
  | .star => pure (.impE (.andR (.allE (c.index .star) c.unitLaw)) c.emptyLaw)
  | .var i => match c.vars[i]? with
    | some (_, r) => pure (c.proof r)
    | none => throw s!"unknown element {i}"

end Ctx

private def infer (c : Ctx) : Pf → Except String (Stmt × Proof)
  | .hyp i => match c.hyps[i]? with
    | some (p, r) => pure (p, c.proof r)
    | none => throw s!"unknown hypothesis {i}"
  | .absurd goal d => do
    goal.check c.params c.types
    let (.bot, d) ← infer c d | throw "expected falsity"
    return (goal, .absurd (c.formula goal) d)
  | .impI p d => do
    p.check c.params c.types
    let (q, d) ← infer (c.assume p) d
    return (.imp p q, .impI (c.formula p) d)
  | .impE f x => do
    let (.imp p q, f) ← infer c f | throw "expected implication"
    let (r, x) ← infer c x
    unless r = p do throw "implication premise mismatch"
    return (q, .impE f x)
  | .andI l r => do
    let (p, l) ← infer c l
    let (q, r) ← infer c r
    return (.conj p q, .andI l r)
  | .andL d => do
    let (.conj p _, d) ← infer c d | throw "expected conjunction"
    return (p, .andL d)
  | .andR d => do
    let (.conj _ q, d) ← infer c d | throw "expected conjunction"
    return (q, .andR d)
  | .orL q d => do
    q.check c.params c.types
    let (p, d) ← infer c d
    return (.disj p q, .orL (c.formula q) d)
  | .orR p d => do
    p.check c.params c.types
    let (q, d) ← infer c d
    return (.disj p q, .orR (c.formula p) d)
  | .orE d l r => do
    let (.disj p q, d) ← infer c d | throw "expected disjunction"
    let (u, l) ← infer (c.assume p) l
    let (v, r) ← infer (c.assume q) r
    unless u = v do throw "case conclusions differ"
    return (u, .orE d l r)
  | .allI A d => do
    A.check c.params
    let c' := c.push A
    let (p, d) ← infer c' d
    return (.all A p, .allI (.impI (.mem 0 (c'.tyIndex A)) d))
  | .allE a d => do
    let (.all A p, d) ← infer c d | throw "expected universal quantifier"
    a.check c.types A
    return (p.inst a, .impE (.allE (c.index a) d) (← c.typing a))
  | .exI A body a d => do
    (Stmt.ex A body).check c.params c.types
    a.check c.types A
    let (p, d) ← infer c d
    unless p = body.inst a do throw "witness does not establish existential body"
    let c' := c.push A
    return (.ex A body, .exI (.conj (.mem 0 (c'.tyIndex A)) (c'.formula body)) (c.index a)
      (.andI (← c.typing a) d))
  | .exE goal d b => do
    goal.check c.params c.types
    let (.ex A p, d) ← infer c d | throw "expected existential quantifier"
    let c' := c.push A (some .andL)
    let (q, b) ← infer { c' with hyps := (p, ⟨c.size, some .andR⟩) :: c'.hyps } b
    unless q = goal.shift do throw "existential branch must prove the shifted goal"
    return (goal, .exE (c.formula goal) d b)
  | .eqRefl a => do
    discard <| a.type c.types
    return (.eq a a, .eqRefl (c.index a))
  | .eqSubst A body e d => do
    (Stmt.all A body).check c.params c.types
    let (.eq a b, e) ← infer c e | throw "expected equality"
    a.check c.types A
    let (p, d) ← infer c d
    unless p = body.inst a do throw "equality substitution premise mismatch"
    return (body.inst b, .eqSubst ((c.push A).formula body) e d)
  | .emptyElim goal a => do
    goal.check c.params c.types
    a.check c.types .empty
    return (goal, .absurd (c.formula goal) (.impE (.allE (c.index a) c.emptyLaw) (← c.typing a)))
  | .unitElim body a d => do
    (Stmt.all .unit body).check c.params c.types
    a.check c.types .unit
    let (p, d) ← infer c d
    unless p = body.inst .star do throw "expected a proof at the unit element"
    let eta := Proof.allE (c.tyIndex .unit) (.allE (c.tyIndex .empty) Encoding.unitEta.2)
    let same := Proof.impE (.allE (c.index a) (.impE (.impE eta c.emptyLaw) c.unitLaw))
      (← c.typing a)
    return (body.inst a, .eqSubst ((c.push .unit).formula body) same d)

/-- What `certify` establishes about a proof d of the translated goal. -/
structure Accepted (g : Goal) (d : Proof) : Prop where
  closed : g.body.scoped g.params.length 0 = true
  checked : (IZF.check .izf g.formula d).isOk = true

def certify (t : Theorem) : Except String {d : Proof // Accepted t.goal d} := do
  t.goal.check
  let (p, d) ← infer { params := t.goal.params } t.proof
  unless p = t.goal.body do throw "source proof has a different conclusion"
  let d := Proof.allI (.impI (isEmpty 0) (.allI (.impI (isUnit 0)
    (repeated .allI t.goal.params.length d))))
  unless t.goal.body.scoped t.goal.params.length 0 do throw "source goal is not closed"
  match h : t.goal.body.scoped t.goal.params.length 0, k : IZF.check .izf t.goal.formula d with
  | true, .ok _ => return ⟨d, h, k ▸ rfl⟩
  | _, .error e => throw s!"compiled proof was rejected: {e}"
  | false, _ => throw "source goal is not closed"

def Theorem.certificate (t : Theorem) : Except String Certificate := do
  return (t.goal.formula, (← certify t).val)

section Soundness
universe u w
variable {W : Type w} {M : Type u} {g : Goal} {d : Proof}

theorem Accepted.derives (h : Accepted g d) : Derives .izf [] g.formula := check_derives h.checked

/-- Assign values to k parameters, the first one outermost. -/
private def assign : Nat → (Nat → M) → (Nat → M) → Nat → M
  | 0, _, w => w
  | k+1, xs, w => assign k (fun i => xs (i+1)) (extend (xs 0) w)

private theorem assign_outer : ∀ (k : Nat) (xs w : Nat → M) (j : Nat), assign k xs w (k+j) = w j
  | 0, _, _, j => by rw [Nat.zero_add]; rfl
  | k+1, xs, w, j => by rw [Nat.add_right_comm]; exact assign_outer k _ _ (j+1)

private theorem assign_param : ∀ (k : Nat) (xs w : Nat → M) (i : Nat), i < k →
    assign k xs w (k-1-i) = xs i
  | k+1, xs, w, 0, _ => assign_outer k _ _ 0
  | k+1, xs, w, i+1, h => by
    have e : k+1-1-(i+1) = k-1-i := by omega
    rw [e]; exact assign_param k _ _ i (Nat.lt_of_succ_lt_succ h)

private theorem specialize (F : Frame W M) (s : W) (p : Formula) : ∀ (k : Nat) (xs w : Nat → M),
    IZF.Sat F s w (repeated .all k p) → IZF.Sat F s (assign k xs w) p
  | 0, _, _, h => h
  | k+1, xs, _, h => specialize F s p k _ _ (h s (F.refl s) (xs 0))

/-- An accepted source theorem holds under the direct reading in every model of
IZF, for every choice of parameters. The two guards only fix what Empty and
Unit denote. -/
theorem Accepted.sound (h : Accepted g d) {F : Frame W M} (model : Models .izf F) (s : W)
    (m : Interp M) (he : IZF.Sat F s (fun _ => m.empty) (isEmpty 0))
    (hu : IZF.Sat F s (fun _ => m.unit) (isUnit 0)) (v : Nat → M) :
    g.body.Sat F m s v := by
  let k := g.params.length
  let base := extend m.unit (extend m.empty v)
  have closed := check_sound h.checked model s v
  have empty : IZF.Sat F s (extend m.empty v) (isEmpty 0) :=
    (satRen F (isEmpty 0) s (f := fun _ => 0) (fun _ => rfl)).mpr he
  have unit : IZF.Sat F s base (isUnit 0) :=
    (satRen F (isUnit 0) s (f := fun _ => 0) (fun _ => rfl)).mpr hu
  have body := closed s (F.refl s) m.empty s (F.refl s) empty s (F.refl s) m.unit s (F.refl s) unit
  have body := specialize F s _ k m.param base body
  exact (formula_sat F m k g.body 0 s h.closed {
    element := fun i hi => absurd hi (Nat.not_lt_zero i)
    param := fun i hi => by rw [Nat.zero_add]; exact assign_param k _ _ i hi
    unit := by rw [Nat.zero_add]; exact assign_outer k _ _ 0
    empty := by rw [Nat.zero_add]; exact assign_outer k _ _ 1 }).mp body

end Soundness

/-! ## Examples -/

namespace Examples

/-- For a predicate P on Empty, every element of Empty satisfies P. -/
def emptyAll : Theorem where
  goal := ⟨[.pred .empty], .all .empty (.holds 0 (.var 0))⟩
  proof := .allI .empty (.emptyElim (.holds 0 (.var 0)) (.var 0))

/-- P(star) → ∀ x : Unit, P(x). -/
def unitInduction : Theorem where
  goal := ⟨[.pred .unit], .imp (.holds 0 .star) (.all .unit (.holds 0 (.var 0)))⟩
  proof := .impI (.holds 0 .star)
    (.allI .unit (.unitElim (.holds 0 (.var 0)) (.var 0) (.hyp 0)))

/-- ∀ x y : Unit, x = y. Eliminate y first, then x. -/
def unitSubsingleton : Theorem where
  goal := ⟨[], .all .unit (.all .unit (.eq (.var 1) (.var 0)))⟩
  proof := .allI .unit (.allI .unit
    (.unitElim (.eq (.var 2) (.var 0)) (.var 0)
      (.unitElim (.eq (.var 0) .star) (.var 1) (.eqRefl .star))))

/-- ∃ x : Unit, x = star. -/
def unitInhabited : Theorem where
  goal := ⟨[], .ex .unit (.eq (.var 0) .star)⟩
  proof := .exI .unit (.eq (.var 0) .star) .star (.eqRefl .star)

/-- For a set A with predicates P and Q, (∃ x : A, P x ∧ Q x) → ∃ x : A, Q x ∧ P x. -/
def swap : Theorem where
  goal := ⟨[.set, .pred (.param 0), .pred (.param 0)],
    .imp (.ex (.param 0) (.conj (.holds 1 (.var 0)) (.holds 2 (.var 0))))
      (.ex (.param 0) (.conj (.holds 2 (.var 0)) (.holds 1 (.var 0))))⟩
  proof :=
    let goal := Stmt.conj (.holds 2 (.var 0)) (.holds 1 (.var 0))
    .impI (.ex (.param 0) (.conj (.holds 1 (.var 0)) (.holds 2 (.var 0))))
      (.exE (.ex (.param 0) goal) (.hyp 0)
        (.exI (.param 0) goal (.var 0) (.andI (.andR (.hyp 0)) (.andL (.hyp 0)))))

/-- (∀ x : A, P x) → (∃ x : A, x = x) → ∃ x : A, P x. The middle premise is
needed because A may be empty. -/
def inhabited : Theorem where
  goal := ⟨[.set, .pred (.param 0)], .imp (.all (.param 0) (.holds 1 (.var 0)))
    (.imp (.ex (.param 0) (.eq (.var 0) (.var 0))) (.ex (.param 0) (.holds 1 (.var 0))))⟩
  proof := .impI (.all (.param 0) (.holds 1 (.var 0)))
    (.impI (.ex (.param 0) (.eq (.var 0) (.var 0)))
      (.exE (.ex (.param 0) (.holds 1 (.var 0))) (.hyp 0)
        (.exI (.param 0) (.holds 1 (.var 0)) (.var 0) (.allE (.var 0) (.hyp 2)))))

/-- ∀ x y : A, x = y → P x → P y. -/
def transport : Theorem where
  goal := ⟨[.set, .pred (.param 0)], .all (.param 0) (.all (.param 0)
    (.imp (.eq (.var 1) (.var 0)) (.imp (.holds 1 (.var 1)) (.holds 1 (.var 0)))))⟩
  proof := .allI (.param 0) (.allI (.param 0) (.impI (.eq (.var 1) (.var 0))
    (.impI (.holds 1 (.var 1))
      (.eqSubst (.param 0) (.holds 1 (.var 0)) (.hyp 1) (.hyp 0)))))

def theorems : List (String × Theorem) :=
  [("emptyAll", emptyAll), ("unitInduction", unitInduction),
   ("unitSubsingleton", unitSubsingleton), ("unitInhabited", unitInhabited),
   ("swap", swap), ("inhabited", inhabited), ("transport", transport)]

end Examples
end Lean2ZFC.IZF.Source
