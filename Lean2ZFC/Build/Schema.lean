import Lean.ToExpr
import Lean2ZFC.Build.Builder

/-!
# Proof schemas (untrusted)

`Pf` is a compact first-order proof script that may mention *predicate parameters*. The compiler
instantiates those parameters with concrete formulas (for example "`y` is the value of the term
`t`") and replays the script with the certificate builder.

Scripts are not written by hand: `Lean2ZFC/Build/Extract.lean` extracts them from ordinary Lean
proofs about an arbitrary structure `(M, E)` satisfying the ZF axioms.
-/

namespace Lean2ZFC.Build

open PureZFC

deriving instance Lean.ToExpr for Formula
deriving instance Lean.ToExpr for ZFAxiom

/-- Formulas with predicate parameters. Free variables are names, as in `Builder`. -/
inductive SF where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | bot
  | imp (φ ψ : SF)
  | all (φ : SF)
  | pred (k : Nat) (args : List Nat)
  deriving Repr, Inhabited, BEq, Lean.ToExpr

/-- Proof scripts. A binder (`allI`, `exE`) introduces the next free name. -/
inductive Pf where
  | hyp (φ : SF)
  | mp (f a : Pf)
  | impI (φ : SF) (b : Pf)
  | allI (b : Pf)
  | allE (p : Pf) (v : Nat)
  | exFalso (φ : SF) (p : Pf)
  | byContra (φ : SF) (p : Pf)          -- `p : ⊥` under the hypothesis `¬φ`
  | refl (v : Nat)
  | subst (φ : SF) (i j : Nat) (e p : Pf)
  | ax (a : ZFAxiom) (φ : SF)           -- axioms without parameters, in the form `φ`
  | sep (φ : SF) (inst : SF)            -- instance for `φ`, in the form `inst`
  | repl (ψ : SF) (inst : SF)
  | andI (r : SF) (p q : Pf)            -- `r`: refutation form of the conjunction
  | andL (p : Pf)
  | andR (p : Pf)
  | orL (ψ : SF) (p : Pf)
  | orR (φ : SF) (p : Pf)
  | orE (p b c : Pf)
  | exI (r : SF) (v : Nat) (p : Pf)     -- `r`: refutation form of the existential
  | exE (p b : Pf)
  | fact (φ : SF) (p b : Pf)            -- `have h : φ := p; b`, inlined with sharing
  /-- Use another schema. A predicate argument is its arity and its body, whose outermost bound
  variables `0, 1, …` are the arguments. -/
  | call (name : String) (preds : List (Nat × SF)) (vars : List Nat)
  deriving Repr, Inhabited, Lean.ToExpr

/-- A theorem `∀ x₀ … x_{vars-1}, stmt` with `preds` predicate parameters. -/
structure Schema where
  preds : Nat
  vars : Nat
  pf : Pf
  deriving Repr, Inhabited, Lean.ToExpr

/-- Instantiation environment for a script. -/
structure Inst where
  /-- Predicate parameters: arguments are the indices `0, 1, …`; the name `n` is index
  `arity + n`. The first component is the arity. -/
  preds : Array (Nat × Formula) := #[]
  /-- Meaning of the script's names. -/
  names : Array Nat := #[]
  /-- Facts available under a formula, used in place of a hypothesis. -/
  facts : List (Formula × Thm) := []

def Inst.push (I : Inst) (x : Nat) : Inst := { I with names := I.names.push x }

namespace SF

/-- Instantiate under `c` binders. -/
def inst (I : Inst) : (c : Nat) → SF → Except String Formula
  | c, .mem i j => return .mem (← v c i) (← v c j)
  | c, .eq i j => return .eq (← v c i) (← v c j)
  | _, .bot => return .bot
  | c, .imp φ ψ => return .imp (← inst I c φ) (← inst I c ψ)
  | c, .all φ => return .all (← inst I (c + 1) φ)
  | c, .pred k args => do
    let some (ar, β) := I.preds[k]? | throw s!"schema: missing predicate {k}"
    unless ar == args.length do throw s!"schema: predicate {k} has arity {ar}, not {args.length}"
    let args ← args.toArray.mapM (v c)
    return β.ren fun i => if i < ar then args[i]! else i - ar + c
where
  v (c i : Nat) : Except String Nat :=
    if i < c then return i else
      match I.names[i - c]? with
      | some n => return n + c
      | none => throw s!"schema: unknown name {i - c}"

end SF

mutual

/-- Replay a script. `lib` looks up the schemas it calls. `args` are proofs of the first premises
of the statement: they are used directly wherever the script appeals to that premise, so no
implication has to be introduced and eliminated again. -/
partial def Pf.run (lib : String → Option Schema) (I : Inst) (pf : Pf) (args : List Thm := []) :
    M Thm := do
  let apply (t : Thm) : M Thm := args.foldlM Build.mp t
  let run (p : Pf) : M Thm := p.run lib I
  match pf with
  | .mp f a => f.run lib I ((← run a) :: args)
  | .impI φ b =>
    let φ ← φ.inst I 0
    match args with
    | t :: args =>
      unless t.concl == φ do
        throw s!"schema: premise mismatch, expected {repr φ}\n but got {repr t.concl}"
      b.run lib { I with facts := (φ, t) :: I.facts } args
    | [] => Build.impI φ (← run b)
  | .fact φ p b =>
    let t ← run p
    b.run lib { I with facts := (← φ.inst I 0, t) :: I.facts } args
  | .call name preds vars =>
    let some s := lib name | throw s!"schema: unknown lemma {name}"
    let vars ← vars.toArray.mapM nm
    if s.preds == 0 then
      -- closed lemma: proved once at depth 0, then instantiated
      let mut t ← match (← get).closed[name]? with
        | some t => pure t
        | none => do
          let t ← labelled ("closed " ++ name) (atDepth 0 (close s.pf s.vars #[]))
          modify fun st => { st with closed := st.closed.insert name t }
          pure t
      for v in vars do t ← Build.allE t v
      apply t
    else
      let preds ← preds.toArray.mapM fun (ar, β) => return (ar, ← β.inst I ar)
      s.pf.run lib { preds, names := vars } args
  | .hyp φ => do
    let φ ← φ.inst I 0
    match I.facts.lookup φ with
    | some t => apply t
    | none => apply (← Build.hyp φ)
  | .allI b => Build.allI fun x => b.run lib (I.push x)
  | .allE p v => do apply (← Build.allE (← run p) (← nm v))
  | .exFalso φ p => do apply (← Build.exFalso (← φ.inst I 0) (← run p))
  | .byContra φ p => do apply (← Build.byContra (← φ.inst I 0) (← run p))
  | .refl v => do eqRefl (← nm v)
  | .subst φ i j e p => do
    apply (← eqSubst (← φ.inst I 1) (← nm i) (← nm j) (← run e) (← run p))
  | .ax a φ => do
    let key := s!"axiom {repr a}"
    let t ← match (← get).closed[key]? with
      | some t => pure t
      | none => do
        let t ← atDepth 0 (do dnConv (← axiom_ a) (← φ.inst {} 0))
        modify fun st => { st with closed := st.closed.insert key t }
        pure t
    apply t
  | .sep φ i => do apply (← dnConv (← axiom_ (.separation (← φ.inst I 3))) (← i.inst I 0))
  | .repl ψ i => do apply (← dnConv (← axiom_ (.replacement (← ψ.inst I 4))) (← i.inst I 0))
  | .andI r p q => do
    let r ← r.inst I 0
    let t ← Build.intro r fun h => refuteBy lib I h pf
    if let .imp _ (.imp _ .bot) := r then
      let ab := (← run p, ← run q)
      modify fun s => { s with halves := s.halves.insert t.idx ab }
    return t
  | .andL p => do apply (← Build.andL (← run p))
  | .andR p => do apply (← Build.andR (← run p))
  | .orL ψ p => do Build.orL (← run p) (← ψ.inst I 0)
  | .orR φ p => do Build.orR (← φ.inst I 0) (← run p)
  | .orE p b c => do apply (← Build.orE (← run p) (fun _ => run b) (fun _ => run c))
  | .exI r _ _ => do Build.intro (← r.inst I 0) fun h => refuteBy lib I h pf
  | .exE p b => do
    apply (← Build.exE (← run p) fun x h =>
      b.run lib { I.push x with facts := (h.concl, h) :: I.facts })
where
  nm (v : Nat) : M Nat :=
    match I.names[v]? with
    | some n => return n
    | none => throw s!"schema: unknown name {v}"
  close (pf : Pf) : Nat → Array Nat → M Thm
    | 0, names => pf.run lib { names }
    | n + 1, names => Build.allI fun x => close pf n (names.push x)

/-- `h` proves the refutation form of what `pf` proves; conclude `⊥` without building the statement
in between. -/
partial def refuteBy (lib : String → Option Schema) (I : Inst) (h : Thm) (pf : Pf) : M Thm := do
  match pf, h.concl with
  | .fact φ p b, _ =>
    let t ← p.run lib I
    refuteBy lib { I with facts := (← φ.inst I 0, t) :: I.facts } h b
  | .andI _ p q, .imp a r =>
    if r != .bot then
      let t ← p.run lib I
      if t.concl == a then return ← refuteBy lib I (← Build.mp h t) q
    clash h (← pf.run lib I)
  | .exI _ v p, .all _ =>
    let some v := I.names[v]? | throw s!"schema: unknown name {v}"
    refuteBy lib I (← Build.allE h v) p
  | _, _ => clash h (← pf.run lib I)

end

end Lean2ZFC.Build
