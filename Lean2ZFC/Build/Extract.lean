import Lean
import Lean2ZFC.Build.Schema
import Lean2ZFC.ZF.Theory

/-!
# Extracting proof schemas from Lean proofs (untrusted)

`extract_schemas lib from ns` turns every theorem in the namespace `ns` into a `Schema`. The
theorems must have the shape

    theorem name {M : Type} {E : M → M → Prop} (Z : ZF.Theory E) (P … : M → … → Prop) (x … : M) … :
      <first-order statement over E, =, P …>

and their proofs must be first-order: after unfolding auxiliary lemmas only the logical
connectives, equality on `M`, classical case analysis, the fields of `Z`, and other theorems of the
same namespace may remain. Anything else is reported as an error at compile time.
-/

namespace Lean2ZFC.Build.Extract

open Lean Meta Elab

structure Ctx where
  M : Expr
  E : Expr
  Z : Expr
  ns : Name
  preds : List (FVarId × Nat) := []
  names : List (FVarId × Nat) := []
  /-- Next free name. -/
  next : Nat := 0

abbrev ExtM := ReaderT Ctx MetaM

/-- Index of the variable `e` below the binders `bs` (innermost first). -/
def varIdx (bs : List FVarId) (e : Expr) : ExtM Nat := do
  let e ← whnf (← instantiateMVars e)
  let .fvar id := e | throwError "not a variable: {e}"
  if let some i := bs.findIdx? (· == id) then return i
  match (← read).names.lookup id with
  | some n => return n + bs.length
  | none => throwError "unknown variable {e}"

def isM (t : Expr) : ExtM Bool := do
  return (← instantiateMVars t).consumeMData == (← read).M

mutual

partial def toSF (bs : List FVarId) (e : Expr) : ExtM SF := do
  let c ← read
  let e := (← instantiateMVars e).consumeMData.headBeta
  let neg (φ : SF) : SF := .imp φ .bot
  let conj (φ ψ : SF) : SF := neg (.imp φ (neg ψ))
  let unfold : ExtM SF := do
    match ← unfoldDefinition? e with
    | some e' => toSF bs e'
    | none =>
      let e' ← whnfCore e
      if e' == e then throwError "not first-order: {e}" else toSF bs e'
  if let .forallE n t b bi := e then
    if ← isM t then
      return ← withLocalDecl n bi t fun x => do
        return .all (← toSF (x.fvarId! :: bs) (b.instantiate1 x))
    else
      let φ ← toSF bs t
      return ← withLocalDecl n bi t fun h => return .imp φ (← toSF bs (b.instantiate1 h))
  let f := e.getAppFn
  let as := e.getAppArgs
  if f == c.E && as.size == 2 then return .mem (← varIdx bs as[0]!) (← varIdx bs as[1]!)
  if let .fvar id := f then
    if let some k := c.preds.lookup id then return .pred k (← as.toList.mapM (varIdx bs))
  match f.constName?, as with
  | some ``False, _ => return .bot
  | some ``True, _ => return .imp .bot .bot
  | some ``Not, #[a] => return neg (← toSF bs a)
  | some ``And, #[_, _] => return neg (← refuteConj bs e)
  | some ``Or, #[a, b] => return .imp (neg (← toSF bs a)) (← toSF bs b)
  | some ``Iff, #[a, b] =>
    let a ← toSF bs a
    let b ← toSF bs b
    return conj (.imp a b) (.imp b a)
  | some ``Eq, #[t, a, b] =>
    unless ← isM t do throwError "equality at a type other than M: {e}"
    return .eq (← varIdx bs a) (← varIdx bs b)
  | some ``Exists, #[t, p] =>
    unless ← isM t do throwError "∃ over a type other than M: {e}"
    withLocalDeclD `x t fun x => do
      return neg (.all (← refuteEx (x.fvarId! :: bs) (mkApp p x)))
  | _, _ => unfold

/-- `A → B → … → ⊥` for `A ∧ B ∧ …`; see `Formula.exs`. -/
partial def refuteConj (bs : List FVarId) (e : Expr) : ExtM SF := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a, b] => return .imp (← toSF bs a) (← refuteConj bs b)
  | _, _ => return .imp (← toSF bs e) .bot

/-- `∀ x …, A → B → … → ⊥` for `∃ x …, A ∧ B ∧ …`; see `Formula.exs`. -/
partial def refuteEx (bs : List FVarId) (e : Expr) : ExtM SF := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Exists, #[t, p] =>
    withLocalDeclD `x t fun x => return .all (← refuteEx (x.fvarId! :: bs) (mkApp p x))
  | _, _ => refuteConj bs e

end

/-- Translate `λ x₀ … x_{n-1}, body` with argument `i` as index `i`, padded with `pad` unused
binders. -/
def predBody (ar pad : Nat) (e : Expr) : ExtM SF := do
  let M := (← read).M
  let rec go (n : Nat) (xs : Array Expr) : ExtM SF := do
    match n with
    | 0 => toSF (xs.toList.map (·.fvarId!)) (mkAppN e (xs.extract 0 ar)).headBeta
    | n + 1 => withLocalDeclD `x M fun x => go n (xs.push x)
  go (ar + pad) #[]

/-- Arity of a predicate type `M → … → Prop`, if it is one. -/
partial def predArity? (t : Expr) : ExtM (Option Nat) := do
  let t := (← instantiateMVars t).consumeMData
  match t with
  | .forallE _ d b _ =>
    if (← isM d) && !b.hasLooseBVars then return (← predArity? b).map (· + 1) else return none
  | .sort .zero => return some 0
  | _ => return none

inductive ParamKind where
  | pred (ar : Nat)
  | var

/-- The leading predicate and variable parameters after `M`, `E`, `Z` have been instantiated. -/
partial def leading (ty : Expr) : ExtM (List ParamKind) := do
  match ty.consumeMData with
  | .forallE n d b bi =>
    let rest (k : ParamKind) := withLocalDecl n bi d fun x => return k :: (← leading (b.instantiate1 x))
    if ← isM d then rest .var
    else match ← predArity? d with
      | some ar => rest (.pred ar)
      | none => return []
  | _ => return []

def isLib (c : Name) : ExtM Bool := do
  unless (← read).ns.isPrefixOf c do return false
  return (← getConstInfo c) matches .thmInfo _

mutual

/-- Translate a proof, `b` being the body of a binder for a proof `p : t`. -/
partial def bindFact (n : Name) (t b : Expr) (p : Pf) : ExtM Pf := do
  let φ ← toSF [] t
  withLocalDeclD n t fun h => return .fact φ p (← proof (b.instantiate1 h))

/-- Apply the function proof `minor` to the already translated proofs `ps`. -/
partial def applyMinor (minor : Expr) (ps : List Pf) : ExtM Pf := do
  match ps with
  | [] => proof minor
  | p :: ps =>
    match minor.consumeMData.headBeta with
    | .lam n t b _ =>
      let φ ← toSF [] t
      withLocalDeclD n t fun h => return .fact φ p (← applyMinor (b.instantiate1 h) ps)
    | m => return (p :: ps).foldl .mp (← proof m)

/-- Apply a translated proof of `ty` to the remaining arguments. -/
partial def applyArgs (p : Pf) (ty : Expr) (args : List Expr) : ExtM Pf := do
  match args with
  | [] => return p
  | a :: args =>
    let .forallE _ d b _ ← whnf ty | throwError "cannot apply a proof of {ty}"
    let p ← if ← isM d then pure (.allE p (← varIdx [] a)) else return ← do
      applyArgs (.mp p (← proof a)) (b.instantiate1 a) args
    applyArgs p (b.instantiate1 a) args

partial def lamProof (e : Expr) (k : Expr → ExtM Pf) : ExtM Pf := do
  -- `e : P → goal`; continue with its body under a hypothesis
  match e.consumeMData.headBeta with
  | .lam n t b _ => withLocalDeclD n t fun h => k (b.instantiate1 h)
  | e =>
    let .forallE n t _ _ ← whnf (← inferType e) | throwError "expected a function: {e}"
    withLocalDeclD n t fun h => k (mkApp e h)

partial def proof (e : Expr) : ExtM Pf := do
  let c ← read
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .lam n t b _ =>
    if ← isM t then
      return ← withLocalDeclD n t fun x =>
        withReader (fun c => { c with names := (x.fvarId!, c.next) :: c.names, next := c.next + 1 }) do
          return .allI (← proof (b.instantiate1 x))
    else
      let φ ← toSF [] t
      return ← withLocalDeclD n t fun h => return .impI φ (← proof (b.instantiate1 h))
  | .letE n t v b _ =>
    if ← isProp t then return ← bindFact n t b (← proof v)
    else return ← proof (b.instantiate1 v)
  | _ => pure ()
  let f := e.getAppFn.consumeMData
  let as := e.getAppArgs
  if let .lam n t b _ := f then
    -- `(fun h => b) a …`
    let rest := as.extract 1 as.size
    if ← isProp t then
      let φ ← toSF [] t
      let p ← proof as[0]!
      return ← withLocalDeclD n t fun h =>
        return .fact φ p (← proof (mkAppN (b.instantiate1 h) rest))
    else return ← proof (mkAppN (b.instantiate1 as[0]!) rest)
  let withRest (n : Nat) (p : Pf) : ExtM Pf := do
    if as.size == n then return p
    applyArgs p (← inferType (mkAppN f (as.extract 0 n))) (as.extract n as.size).toList
  let axiom_ (a : PureZFC.ZFAxiom) : ExtM Pf := do
    withRest 3 (.ax a (← toSF [] (← inferType (mkAppN f (as.extract 0 3)))))
  match f with
  | .proj s i h =>
    unless s == ``And || s == ``Iff do throwError "cannot translate the projection {e}"
    let p ← proof h
    withRest 0 (if i == 0 then .andL p else .andR p)
  | .fvar _ => applyArgs (.hyp (← toSF [] (← inferType f))) (← inferType f) as.toList
  | .const n us =>
    match n with
    | ``And.intro =>
      return .andI (← refuteConj [] (mkApp2 (mkConst ``And) as[0]! as[1]!)) (← proof as[2]!)
        (← proof as[3]!)
    | ``Iff.intro =>
      let a ← toSF [] as[0]!
      let b ← toSF [] as[1]!
      return .andI (.imp (.imp a b) (.imp (.imp b a) .bot)) (← proof as[2]!) (← proof as[3]!)
    | ``And.left | ``Iff.mp => withRest 3 (.andL (← proof as[2]!))
    | ``And.right | ``Iff.mpr => withRest 3 (.andR (← proof as[2]!))
    | ``Or.inl => return .orL (← toSF [] as[1]!) (← proof as[2]!)
    | ``Or.inr => return .orR (← toSF [] as[0]!) (← proof as[2]!)
    | ``Exists.intro =>
      return .exI (← refuteEx [] (mkApp2 (mkConst ``Exists us) as[0]! as[1]!)) (← varIdx [] as[2]!)
        (← proof as[3]!)
    | ``Eq.refl => return .refl (← varIdx [] as[1]!)
    | ``True.intro => return .impI .bot (.hyp .bot)
    | ``Classical.em | ``Decidable.em =>
      let φ ← toSF [] as[0]!
      return .impI (.imp φ .bot) (.hyp (.imp φ .bot))
    | ``Classical.byContradiction | ``Decidable.byContradiction =>
      let i := if n == ``Classical.byContradiction then 1 else 2
      let φ ← toSF [] as[0]!
      withRest (i + 1) (.byContra φ (← lamProof as[i]! proof))
    | ``dite =>
      let φ ← toSF [] as[1]!
      withRest 5 (.orE (.impI (.imp φ .bot) (.hyp (.imp φ .bot)))
        (← lamProof as[3]! proof) (← lamProof as[4]! proof))
    | ``And.rec | ``Iff.rec =>
      let t ← proof as[4]!
      let φ ← toSF [] (← inferType as[4]!)
      withRest 5 (.fact φ t (← applyMinor as[3]! [.andL (.hyp φ), .andR (.hyp φ)]))
    | ``Or.rec =>
      withRest 6 (.orE (← proof as[5]!) (← lamProof as[3]! proof) (← lamProof as[4]! proof))
    | ``Exists.rec =>
      let t ← proof as[4]!
      let b ← withLocalDeclD `w c.M fun x =>
        withReader (fun c => { c with names := (x.fvarId!, c.next) :: c.names, next := c.next + 1 }) do
          lamProof (mkApp as[3]! x).headBeta proof
      withRest 5 (.exE t b)
    | ``Eq.rec =>
      -- `@Eq.rec α a motive m b h`
      unless ← isM as[0]! do throwError "rewriting at a type other than M: {e}"
      let φ ← withLocalDeclD `x c.M fun x =>
        toSF [x.fvarId!] (mkApp2 as[2]! x as[5]!).headBeta
      withRest 6 (.subst φ (← varIdx [] as[1]!) (← varIdx [] as[4]!) (← proof as[5]!)
        (← proof as[3]!))
    | ``False.rec =>
      withRest 2 (.exFalso (← toSF [] (mkApp as[0]! as[1]!).headBeta) (← proof as[1]!))
    | ``ZF.Theory.ext => axiom_ .ext
    | ``ZF.Theory.emptySet => axiom_ .emptySet
    | ``ZF.Theory.pairing => axiom_ .pairing
    | ``ZF.Theory.union => axiom_ .union
    | ``ZF.Theory.powerset => axiom_ .powerset
    | ``ZF.Theory.infinity => axiom_ .infinity
    | ``ZF.Theory.regularity => axiom_ .regularity
    | ``ZF.Theory.separation => withRest 4 (.sep (← predBody 1 2 as[3]!) (← toSF [] (← inferType (mkAppN f (as.extract 0 4)))))
    | ``ZF.Theory.replacement => withRest 4 (.repl (← predBody 2 2 as[3]!) (← toSF [] (← inferType (mkAppN f (as.extract 0 4)))))
    | _ =>
      let ty ← instantiateTypeLevelParams (← getConstInfo n).toConstantVal us
      if ← isLib n then
        let ty3 ← instantiateForall ty #[as[0]!, as[1]!, as[2]!]
        let kinds ← leading ty3
        let mut preds := []
        let mut vars := []
        for k in kinds, a in as.extract 3 as.size do
          match k with
          | .pred ar => preds := (ar, ← predBody ar 0 a) :: preds
          | .var => vars := (← varIdx [] a) :: vars
        withRest (3 + kinds.length) (.call n.getString! preds.reverse vars.reverse)
      else
        let info ← getConstInfo n
        let some v := info.value? (allowOpaque := true) | throwError "cannot translate {n} in {e}"
        proof ((v.instantiateLevelParams info.levelParams us).beta as)
  | _ => throwError "cannot translate the proof {e}"

end

/-- Extract one theorem. -/
def schema (ns n : Name) : MetaM Schema := do
  let info ← getConstInfo n
  let some value := info.value? (allowOpaque := true) | throwError "{n} has no proof"
  forallBoundedTelescope info.type (some 3) fun xs ty => do
    let ctx : Ctx := { M := xs[0]!, E := xs[1]!, Z := xs[2]!, ns }
    let kinds ← (leading ty).run ctx
    forallBoundedTelescope ty (some kinds.length) fun ys _ => do
      let mut ctx := ctx
      let mut np := 0
      for k in kinds, y in ys do
        match k with
        | .pred _ => ctx := { ctx with preds := (y.fvarId!, np) :: ctx.preds }; np := np + 1
        | .var => ctx := { ctx with names := (y.fvarId!, ctx.next) :: ctx.names, next := ctx.next + 1 }
      let pf ← (proof (value.beta (xs ++ ys))).run ctx
      return { preds := np, vars := ctx.next, pf }

/-- `extract_schemas lib from ns`: define `lib : List (String × Schema)`. -/
elab "extract_schemas " lib:ident " from " ns:ident : command => Command.liftTermElabM do
  let ns := ns.getId
  let names := (← getEnv).constants.fold (init := #[]) fun acc n ci =>
    if ns.isPrefixOf n && !n.isInternalDetail && ci matches .thmInfo _ then acc.push n else acc
  let names := names.qsort (fun a b => a.toString < b.toString)
  let lib := (← getCurrNamespace) ++ lib.getId
  let mut entries := #[]
  for n in names do
    let s ← try schema ns n catch e => throwError "{n}: {e.toMessageData}"
    let d := lib ++ n.componentsRev.head!
    addAndCompile <| .defnDecl {
      name := d, levelParams := [], type := mkConst ``Schema, value := toExpr s,
      hints := .regular 0, safety := .safe }
    entries := entries.push (← mkAppM ``Prod.mk #[toExpr n.getString!, mkConst d])
  let value ← mkListLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``Schema]) entries.toList
  addAndCompile <| .defnDecl {
    name := lib, levelParams := [], type := ← inferType value, value,
    hints := .regular 0, safety := .safe }
  logInfo m!"{names.size} schemas"

end Lean2ZFC.Build.Extract
