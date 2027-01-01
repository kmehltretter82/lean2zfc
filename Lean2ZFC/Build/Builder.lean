import Std.Data.HashMap
import Lean2ZFC.PureZFC.Check

/-!
# Certificate builder (untrusted)

A small LCF-style layer that emits `ZFCCert` steps. Nothing here is trusted: every certificate is
re-checked by `checkZFC`.

**Names.** While a proof is being built, free variables are *names* counted from the outside: the
variable introduced at depth `d` is called `d`. A name does not change when further variables are
introduced, so `liftDepth` is the identity on formulas. A `Formula` represents names directly: the
free index `n` (as seen outside all binders) is the name `n`. `toIndex` converts to the de Bruijn
indices used in certificates when a step is emitted.
-/

namespace Lean2ZFC.PureZFC

namespace Formula

/-- Convert names into de Bruijn indices at certificate depth `d`. -/
def toIndex (d : Nat) (φ : Formula) : Formula := φ.ren (fun n => d - 1 - n)

end Formula

end Lean2ZFC.PureZFC

namespace Lean2ZFC.Build

open PureZFC

/-- A proved sequent, with names for free variables, and the certificate step proving it. -/
structure Thm where
  depth : Nat
  hyps : List Formula
  concl : Formula
  idx : Nat
  deriving Inhabited, Repr

/-- The renamings of free variables used while building. -/
inductive Renaming where
  /-- Names to de Bruijn indices at certificate depth `d`, see `Formula.toIndex`. -/
  | index (d : Nat)
  /-- The name `x` becomes the outermost bound variable: from `φ` to the body of `∀x. φ`. -/
  | abs (x : Nat)
  /-- The outermost bound variable becomes the name `v`, see `Formula.inst`. -/
  | inst (v : Nat)
  /-- Instantiate a predicate with `args.length` arguments under `c` binders. -/
  | args (args : List Nat) (c : Nat)
  deriving BEq, Hashable

def Renaming.apply : Renaming → Nat → Nat
  | .index d, n => d - 1 - n
  | .abs x, i => if i = x then 0 else i + 1
  | .inst v, i => if i = 0 then v else i - 1
  | .args l c, i => l.getD i (i - l.length + c)

structure State where
  steps : Array CertStep := #[]
  /-- Number of variables currently in scope. -/
  depth : Nat := 0
  /-- Sequents proved so far; proving one again costs nothing. -/
  memo : Std.HashMap (Nat × List Formula × Formula) Nat := {}
  /-- Avoid replaying an entire instantiated schema just to rediscover
  already memoized steps. Keys include the depth and every premise. -/
  instances : Std.HashMap (String × Nat × List (Nat × Formula) × List Nat × List Nat) Thm := {}
  /-- Reuse subtrees across the stored name representation and indexed
  certificate sequents. The independent checker still sees ordinary formulas. -/
  formulas : Std.HashMap Formula Formula := {}
  /-- Results of `rename`: renaming, number of binders passed, formula. -/
  renamed : Std.HashMap (Renaming × Nat × Formula) Formula := {}
  /-- Results of `stripDN`. -/
  stripped : Std.HashMap Formula Formula := {}
  /-- Closed library lemmas proved so far, by name. -/
  closed : Std.HashMap String Thm := {}
  /-- The two halves of conjunctions built by `andI`, so that taking them apart is free. -/
  halves : Std.HashMap Nat (Thm × Thm) := {}
  /-- Proofs `t` of `ψ` that `impI φ t` was applied to, by the step of `φ → ψ`. -/
  bodies : Std.HashMap Nat Thm := {}
  /-- Proofs `t` of `⊥` from `¬φ`, by the step of the `φ` concluded from it by `dne`. -/
  refutations : Std.HashMap Nat Thm := {}
  /-- Proofs `t` of `φ` that were applied to the hypothesis `¬φ`, by the step of the resulting `⊥`. -/
  clashes : Std.HashMap Nat Thm := {}
  /-- What is being proved, for size statistics only. -/
  label : String := ""
  /-- Formula nodes emitted per label. -/
  cost : Std.HashMap String (Nat × Nat) := {}

abbrev M := StateT State (Except String)

/-! ### Primitive steps -/

/-- The stored copy of `f`, whose immediate subformulas must be stored copies already. -/
def node (f : Formula) : M Formula := do
  if let some g := (← get).formulas[f]? then return g
  modify fun s => { s with formulas := s.formulas.insert f f }
  return f

/-- The stored copy of `f`. Formulas in a `Thm` are always stored copies, so comparing them and
looking them up takes constant time. -/
def share (f : Formula) : M Formula := do
  if let some g := (← get).formulas[f]? then return g
  match f with
  | .imp a b => do node (.imp (← share a) (← share b))
  | .all a => do node (.all (← share a))
  | _ => node f

/-- Rename the free variables of a stored copy, `c` binders down. Every subformula is renamed only
once, however often it occurs. -/
def rename (r : Renaming) (c : Nat) (f : Formula) : M Formula := do
  if f.bound ≤ c then return f
  let v := fun i => if i < c then i else r.apply (i - c) + c
  match f with
  | .mem i j => node (.mem (v i) (v j))
  | .eq i j => node (.eq (v i) (v j))
  | .bot => return f
  | .imp a b => memo f do node (.imp (← rename r c a) (← rename r c b))
  | .all a => memo f do node (.all (← rename r (c + 1) a))
where
  memo (f : Formula) (k : M Formula) : M Formula := do
    let key := (r, c, f)
    if let some g := (← get).renamed[key]? then return g
    let g ← k
    modify fun s => { s with renamed := s.renamed.insert key g }
    return g

/-- `f.inst v` for a stored copy `f`. -/
def inst (f : Formula) (v : Nat) : M Formula := rename (.inst v) 0 f

private def push (rule : Rule) (depth : Nat) (hyps : List Formula) (concl : Formula) : M Thm := do
  let concl ← share concl
  let hyps ← hyps.mapM share
  let key := (depth, hyps, concl)
  if let some idx := (← get).memo[key]? then return ⟨depth, hyps, concl, idx⟩
  let idx := (← get).steps.size
  let indexed := rename (.index depth) 0
  let seq : Sequent := ⟨depth, ← hyps.mapM indexed, ← indexed concl⟩
  let nodes := concl.size + (hyps.map Formula.size).sum
  modify fun s => { s with
    steps := s.steps.push ⟨rule, seq⟩
    memo := s.memo.insert key idx
    cost := s.cost.alter s.label fun c => some ((c.getD (0, 0)).1 + 1, (c.getD (0, 0)).2 + nodes) }
  return ⟨depth, hyps, concl, idx⟩

/-- Hypothesis lists are kept duplicate-free and sorted by hash, so that equal sets are mostly
equal lists. -/
private def insertHyp (φ : Formula) : List Formula → List Formula
  | [] => [φ]
  | ψ :: l =>
    if φ == ψ then ψ :: l
    else if hash φ ≤ hash ψ then (if l.contains φ then ψ :: l else φ :: ψ :: l)
    else ψ :: insertHyp φ l

private def unionHyps (a b : List Formula) : List Formula := a.foldl (fun l φ => insertHyp φ l) b

def depth : M Nat := return (← get).depth

/-- Attribute the steps of `k` to `label` in the size statistics. -/
def labelled {α : Type} (label : String) (k : M α) : M α := do
  let old := (← get).label
  modify fun s => { s with label }
  let r ← k
  modify fun s => { s with label := old }
  return r

def liftTo (t : Thm) (d : Nat) : M Thm := do
  if t.depth < d && t.hyps == [t.concl] then return ← push .hyp d t.hyps t.concl
  let mut t := t
  for _ in [t.depth:d] do
    t ← push (.liftDepth t.idx) (t.depth + 1) t.hyps t.concl
  return t

def hyp (φ : Formula) : M Thm := do push .hyp (← depth) [φ] φ

/-- Schema parameters are names while building, like all formulas. -/
def axiom_ (a : ZFAxiom) : M Thm := do
  let d ← depth
  let indexed ← match a with
    | .separation φ => pure (ZFAxiom.separation (← rename (.index d) 3 (← share φ)))
    | .replacement ψ => pure (ZFAxiom.replacement (← rename (.index d) 4 (← share ψ)))
    | a => pure a
  push (.ax indexed) d [] a.formula

def mp (f a : Thm) : M Thm := do
  let .imp φ ψ := f.concl | throw s!"mp: not an implication: {repr f.concl}"
  unless φ == a.concl do throw s!"mp: expected {repr φ}\n but got {repr a.concl}"
  let d := max f.depth a.depth
  -- shortcuts for steps that were only made to be undone
  if a.hyps == [φ] then
    if let some t := (← get).bodies[f.idx]? then return ← liftTo t d
  if ψ == .bot && f.hyps == [f.concl] then
    if let some t := (← get).refutations[a.idx]? then return ← liftTo t d
  let hyps := unionHyps f.hyps a.hyps
  let isHyp := ψ == .bot && f.hyps == [f.concl] && !a.hyps.contains f.concl
  let f ← liftTo f d
  let a ← liftTo a d
  let t ← push (.mp f.idx a.idx) d hyps ψ
  if isHyp then modify fun s => { s with clashes := s.clashes.insert t.idx a }
  return t

def impI (φ : Formula) (t : Thm) : M Thm := do
  -- `φ` may mention variables that `t` does not
  let φ ← share φ
  let t ← liftTo t (← depth)
  let r ← push (.impIntro t.idx (← rename (.index t.depth) 0 φ)) t.depth (t.hyps.filter (· != φ))
    (.imp φ t.concl)
  modify fun s => { s with bodies := s.bodies.insert r.idx t }
  return r

def exFalso (φ : Formula) (t : Thm) : M Thm := do
  let t ← liftTo t (← depth)
  push (.exFalso t.idx) t.depth t.hyps φ

def dne (t : Thm) : M Thm := do
  let .imp (.imp φ .bot) .bot := t.concl | throw "dne: not a double negation"
  let r ← push (.dne t.idx) t.depth t.hyps φ
  if let some b := (← get).bodies[t.idx]? then
    modify fun s => { s with refutations := s.refutations.insert r.idx b }
  return r

/-- Run `k` with a new variable in scope and generalize over it. -/
def allI (k : Nat → M Thm) : M Thm := do
  let x ← depth
  modify fun s => { s with depth := x + 1 }
  let t ← liftTo (← k x) (x + 1)
  modify fun s => { s with depth := x }
  push (.allIntro t.idx) x t.hyps (.all (← rename (.abs x) 0 t.concl))

def allE (t : Thm) (v : Nat) : M Thm := do
  let .all φ := t.concl | throw "allE: not a universal formula"
  let t ← liftTo t (max t.depth (v + 1))
  push (.allElim t.idx (t.depth - 1 - v)) t.depth t.hyps (← inst φ v)

def eqRefl (v : Nat) : M Thm := do push .eqRefl (← depth) [] (.eq v v)

/-- From `x_i = x_j` and `φ[x_i]` conclude `φ[x_j]`; the hole of `φ` is its index 0. -/
def eqSubst (φ : Formula) (i j : Nat) (e p : Thm) : M Thm := do
  let d ← depth
  let φ ← share φ
  let ax ← push
    (.eqSubst (← rename (.index d) 1 φ) (d - 1 - i) (d - 1 - j)) d []
    (.imp (.eq i j) (.imp (← inst φ i) (← inst φ j)))
  mp (← mp ax e) p

/-! ### Derived connectives -/

/-- Run `k` at certificate depth `d`, used to prove closed facts once and for all. -/
def atDepth {α : Type} (d : Nat) (k : M α) : M α := do
  let old ← depth
  modify fun s => { s with depth := d }
  let r ← k
  modify fun s => { s with depth := old }
  return r

/-- From `t : ⊥` under the extra hypothesis `¬φ`, conclude `φ`. -/
def byContra (φ : Formula) (t : Thm) : M Thm := do
  if let some a := (← get).clashes[t.idx]? then
    if a.concl == φ then return a
  match φ with
  | .imp ψ .bot => do
    -- `t` was derived from `¬¬ψ`; avoid a triple negation
    let h ← hyp ψ
    let n ← hyp (.neg ψ)
    let nn ← impI (.neg ψ) (← mp n h)
    impI ψ (← mp (← impI (.neg φ) t) nn)
  | _ => do dne (← impI (.neg φ) t)

/-! Conjunctions and existentials are written as in `Formula.exs`: the *refutation form* `r` of
`∃ x …, A ∧ B ∧ C` is `∀ x …, A → B → C → ⊥`, and the formula itself is `¬ r`. The formula with
refutation form `X → ⊥` is `X` itself. -/

/-- The formula with refutation form `r`. -/
def ofRefutation : Formula → Formula
  | .imp φ .bot => φ
  | r => .neg r

/-- `¬r` from a proof of `⊥` under the hypothesis `r`. -/
def intro (r : Formula) (k : Thm → M Thm) : M Thm := do impI r (← k (← hyp r))

/-- `t` proves the refutation form of a statement and `p` the statement; conclude `⊥`. -/
def clash (t p : Thm) : M Thm :=
  if t.concl == .imp p.concl .bot then mp t p else mp p t

/-- `ex`-introduction for `goal = ∃ x₁ … x_k, φ₁ ∧ … ∧ φ_n`. -/
def exI (goal : Formula) (vs : List Nat) (ps : List Thm) : M Thm := do
  let .imp r .bot := goal | throw "exI: not an existential"
  intro r fun h => do ps.foldlM mp (← vs.foldlM allE h)

def andI (a b : Thm) : M Thm := do
  let t ← intro (.imp a.concl (.neg b.concl)) fun h => do mp (← mp h a) b
  modify fun s => { s with halves := s.halves.insert t.idx (a, b) }
  return t

private def getConj (t : Thm) : M (Formula × Formula) :=
  match t.concl with
  | .imp (.imp φ r) .bot => return (φ, r)
  | _ => throw "not a conjunction"

def andL (t : Thm) : M Thm := do
  if let some (a, _) := (← get).halves[t.idx]? then return a
  let (φ, r) ← getConj t
  let n ← impI φ (← exFalso r (← mp (← hyp (.neg φ)) (← hyp φ)))
  byContra φ (← mp t n)

def andR (t : Thm) : M Thm := do
  if let some (_, b) := (← get).halves[t.idx]? then return b
  let (φ, r) ← getConj t
  let f ← mp t (← impI φ (← hyp r))
  match r with
  | .imp ψ .bot => byContra ψ f
  | _ => impI r f

def orL (a : Thm) (ψ : Formula) : M Thm := do
  impI (.neg a.concl) (← exFalso ψ (← mp (← hyp (.neg a.concl)) a))

def orR (φ : Formula) (b : Thm) : M Thm := impI (.neg φ) b

/-- Case analysis; `k1`, `k2` may use their hypothesis and must prove the same conclusion. -/
def orE (t : Thm) (k1 k2 : Thm → M Thm) : M Thm := do
  let .imp (.imp φ .bot) ψ := t.concl | throw "orE: not a disjunction"
  let a ← k1 (← hyp φ)
  let b ← k2 (← hyp ψ)
  let goal := a.concl
  let refute (g : Formula) (a b : Thm) : M Thm := do
    -- both `a` and `b` prove `¬g`
    let h ← hyp g
    let nφ ← impI φ (← mp a h)
    let nψ ← impI ψ (← mp b h)
    impI g (← mp nψ (← mp t nφ))
  match goal with
  | .imp g .bot => refute g a b
  | _ =>
    let h ← hyp (.neg goal)
    let nφ ← impI φ (← mp h a)
    let nψ ← impI ψ (← mp h b)
    dne (← impI (.neg goal) (← mp nψ (← mp t nφ)))

/-- A proof of the statement with refutation form `r`. Its hypotheses are the parts of a conjunction
instead of the whole statement. Taking it apart is free (see `State.halves`), and `extract` drops the
steps that are not needed. -/
partial def opened (r : Formula) : M Thm := do
  match r with
  | .imp a .bot => hyp a
  | .imp a r' =>
    let p ← hyp a
    let q ← opened r'
    let t ← intro r fun h => do clash (← mp h p) q
    modify fun s => { s with halves := s.halves.insert t.idx (p, q) }
    return t
  | _ => hyp (.neg r)

/-- The hypotheses of `opened r`. -/
partial def parts : Formula → List Formula
  | .imp a .bot => [a]
  | .imp a r => a :: parts r
  | r => [.neg r]

/-- From `t : ⊥` under the hypotheses `parts r`, conclude `r`. -/
partial def discharge (r : Formula) (t : Thm) : M Thm :=
  match r with
  | .imp a .bot => impI a t
  | .imp a r => do impI a (← discharge r t)
  | r => byContra r t

/-- Open an existential; the conclusion of `k` must not mention the new variable. -/
def exE (t : Thm) (k : Nat → Thm → M Thm) : M Thm := do
  let .imp (.all r) .bot := t.concl | throw "exE: not an existential"
  let x ← depth
  let r ← inst r x
  modify fun s => { s with depth := x + 1 }
  let b ← k x (← opened r)
  modify fun s => { s with depth := x }
  let g := b.concl
  if (parts r).all (!b.hyps.contains ·) then
    -- the witness was not needed: drop the variable
    let b ← liftTo b (x + 1)
    return ← push (.dropDepth b.idx) x b.hyps g
  -- `c` is assumed; `toBot` turns `g` into `⊥` under `c`
  let (c, toBot) := match g with
    | .imp c .bot => (c, fun (h : Thm) => mp b h)
    | _ => (Formula.neg g, fun (h : Thm) => mp h b)
  let all ← allI fun _ => do
    discharge r (← if g == .bot then pure b else toBot (← hyp c))
  let f ← mp t all
  if g == .bot then return f
  match g with
  | .imp c .bot => impI c f
  | _ => dne (← impI (.neg g) f)

/-- Remove all double negations of a stored copy. -/
def stripDN (f : Formula) : M Formula := do
  if let some g := (← get).stripped[f]? then return g
  let g ← match f with
    | .imp a b => do
      match ← stripDN a, ← stripDN b with
      | .imp φ .bot, .bot => pure φ
      | a, b => node (.imp a b)
    | .all φ => do node (.all (← stripDN φ))
    | φ => pure φ
  modify fun s => { s with stripped := s.stripped.insert f g }
  return g

/-- From `t : φ`, prove `ψ`, which differs from `φ` only in double negations. The axioms use the
standard abbreviations for `∃` and `∧`, the library the shorter `Formula.exs`. -/
partial def dnConv (t : Thm) (ψ : Formula) : M Thm := do
  let ψ ← share ψ
  if t.concl == ψ then return t
  let imp : M (Option Thm) := do
    let (.imp a b, .imp a' b') := (t.concl, ψ) | return none
    unless (← stripDN a) == (← stripDN a') && (← stripDN b) == (← stripDN b') do return none
    return some (← impI a' (← dnConv (← mp t (← dnConv (← hyp a') a)) b'))
  if let some r ← imp then return r
  match t.concl, ψ with
  | .all _, .all b => allI fun x => do dnConv (← allE t x) (← inst b x)
  | .imp (.imp _ .bot) .bot, ψ => dnConv (← dne t) ψ
  | _, .imp (.imp ψ .bot) .bot => intro (.neg ψ) fun h => do mp h (← dnConv t ψ)
  | φ, ψ => throw s!"dnConv: {repr φ}\n{repr ψ}"

/-! ### Finished certificates -/

/-- The certificate ending in step `idx`, without the steps it does not depend on. -/
def extract (steps : Array CertStep) (idx : Nat) : ZFCCert := Id.run do
  let prem : Rule → List Nat
    | .weaken p | .impIntro p _ | .exFalso p | .dne p | .allIntro p | .allElim p _
    | .liftDepth p | .dropDepth p => [p]
    | .mp p q => [p, q]
    | _ => []
  let mut used := Array.replicate steps.size false
  used := used.set! idx true
  for i in [0:idx + 1] do
    let k := idx - i
    if used[k]! then
      for p in prem steps[k]!.rule do used := used.set! p true
  let mut new := Array.replicate steps.size 0
  let mut out : ZFCCert := #[]
  for k in [0:idx + 1] do
    if used[k]! then
      new := new.set! k out.size
      let st := steps[k]!
      let n := fun p => new[p]!
      let rule := match st.rule with
        | .weaken p => .weaken (n p)
        | .mp p q => .mp (n p) (n q)
        | .impIntro p φ => .impIntro (n p) φ
        | .exFalso p => .exFalso (n p)
        | .dne p => .dne (n p)
        | .allIntro p => .allIntro (n p)
        | .allElim p v => .allElim (n p) v
        | .liftDepth p => .liftDepth (n p)
        | .dropDepth p => .dropDepth (n p)
        | r => r
      out := out.push { st with rule }
  return out

/-- Run a proof of a closed statement. -/
def runClosed (k : M Thm) : Except String (Formula × ZFCCert) := do
  let (t, s) ← k.run {}
  unless t.depth == 0 && t.hyps.isEmpty do
    throw s!"proof is not closed: depth {t.depth}, hypotheses {repr t.hyps}"
  return (t.concl, extract s.steps t.idx)

end Lean2ZFC.Build
