import Lean2ZFC.Source.Snapshot

/-!
# Structural reading of source statements

The input to this total, pure reader is an immutable snapshot. The reader has no access to
MetaM, the proof compiler or the showcase examples. Object definitions remain named in
the core. Type specialization, generated matchers and projections are administrative.
-/

namespace Lean2ZFC.Source
open Lean ZLeanCore

/-- Kernel binders are interleaved. The core has two separate de Bruijn stacks. -/
structure Scope where
  data : List Bool := []
  tys : List CoreTy := []
  hyps : List CoreProp := []

def Scope.variable (c : Scope) (A : CoreTy) : Scope :=
  ⟨true :: c.data, A :: c.tys, c.hyps.map CoreProp.shift⟩

def Scope.assume (c : Scope) (p : CoreProp) : Scope :=
  ⟨false :: c.data, c.tys, p :: c.hyps⟩

def Scope.index (c : Scope) (i : Nat) (isData : Bool) : Decode Nat := do
  unless c.data[i]? == some isData do unsupported s!"wrong sort or loose variable #{i}"
  return (c.data.take i).count isData

/-- Inspect the actual numeral instance. Arbitrary local OfNat instances
cannot silently change the bound of a finite type. -/
def finBound? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  if e.isConstOf ``Nat.zero then return 0
  let literal ← match e.getAppFn.constName?, e.getAppArgs with
    | some ``OfNat.ofNat, #[.const ``Nat [], v, inst] =>
      if inst == mkApp (mkConst ``instOfNatNat) v then pure v else none
    | _, _ => pure e
  let .lit (.natVal n) := literal | none
  guard (n ≤ 512)
  return n

/-- Only simple, closed data types. In particular no universe, proposition or dependent
function can become an object type. -/
def readTy? : Expr → Option CoreTy
  | .mdata _ t => readTy? t
  | .const ``Empty [] => some .empty
  | .app (.const ``Fin []) n => CoreTy.fin <$> finBound? n
  | .const ``Unit [] | .const ``PUnit [.succ .zero] => some .unit
  | .const ``Bool [] => some .bool
  | .const ``Nat [] => some .nat
  | .forallE _ a b _ => do return .fn (← readTy? a) (← readTy? b)
  | _ => none

def readTy (e : Expr) : Decode CoreTy := do
  let some A := readTy? e | unsupported s!"outside the data fragment: {e}"
  return A

/-- Administrative reduction only. Object-language conversions must still be justified
by explicit evidence in the core. -/
def strip (e : Expr) : Decode Expr := do
  let mut e := e
  for _ in [: (← get).limits.maxNodes] do
    tick
    let h := e.getAppFn
    match h with
    | .mdata _ b => e := mkAppN b e.getAppArgs
    | .letE _ _ v b _ => e := mkAppN (b.instantiate1 v) e.getAppArgs
    | .lam _ _ b _ =>
      let args := e.getAppArgs
      if h₀ : 0 < args.size then
        e := mkAppN (b.instantiate1 args[0]) (args.extract 1 args.size)
      else return e
    | _ => return e
  exhausted "maxNodes"

def delta (e : Expr) (depth : Nat) : Decode Expr := do
  let .const n us := e.getAppFn | unsupported s!"cannot specialize {e.getAppFn}"
  let (_, v) ← specialize n us e.getAppArgs depth
  return mkAppN v e.getAppArgs

/-- Project from the actual instance constructor. In particular a local, nonstandard
HAdd instance cannot silently be treated as natural-number addition. -/
private def project (fuel : Nat) (depth : Nat) (name : Name) (obj : Expr) : Decode Expr := do
  let mut obj := obj
  for i in [:fuel] do
    obj ← strip obj
    match name, obj.getAppFn.constName?, obj.getAppArgs with
    | ``HMul, some ``HMul.mk, #[_, _, _, f]
    | ``Mul, some ``Mul.mk, #[_, f]
    | ``HAdd, some ``HAdd.mk, #[_, _, _, f]
    | ``Add, some ``Add.mk, #[_, f]
    | ``OfNat, some ``OfNat.mk, #[_, _, f] => return f
    | _, _, _ => obj ← delta obj (depth + i)
  exhausted "expression depth"

/-- Open the equation compiler's auxiliary function and matcher, stopping at
the indicated constructor branch. Do not unfold the result of the match. -/
private def branch (e major : Expr) (depth : Nat) : Decode Expr := do
  let mut e := e
  for i in [: (← get).limits.maxUnfoldDepth + 1] do
    e ← strip e
    let xs := e.getAppArgs
    if e.isAppOf ``Nat.casesOn && xs.size >= 4 then
      unless (← strip xs[1]!) == major do unsupported "nested course-of-values match"
      let b := if major.isConstOf ``Nat.zero then xs[2]! else mkApp xs[3]! major.appArg!
      return ← strip (mkAppN b (xs.extract 4 xs.size))
    e ← delta e (depth + i)
  exhausted "maxUnfoldDepth"

/-- Read the primitive-recursive subset of the kernel's Nat.brecOn encoding.
Evaluate its two branches symbolically. The only history access admitted is
`history.1` applied to exactly the same extra parameters. Other history references
remain free and are rejected. Fresh placeholders cannot be captured by binders. -/
def recBranches (f : Expr) (extra : Array Expr) (depth : Nat) : Decode (Expr × Expr) := do
  unless f.isConst do unsupported "open Nat.brecOn functional"
  let marker (n : Name) := mkFVar ⟨n⟩
  let hist := marker `history
  let k := marker `pred
  let ih := marker `ih
  let ps := (Array.range extra.size).map (fun i => marker (.num `param i))
  let openAt (n : Expr) := branch (mkAppN (mkApp2 f n hist) ps) n depth
  let z ← openAt (mkConst ``Nat.zero)
  let b ← openAt (mkApp (mkConst ``Nat.succ) k)
  let call := mkAppN (.proj ``PProd 0 hist) ps
  let b := b.replace fun e => if e == call then some ih else none
  let z := z.replaceFVars ps extra
  -- Replace parameters while the two branch variables are still free. Doing
  -- this after abstraction would instantiate the IH with the last parameter.
  let b := (b.replaceFVars ps (extra.map (·.liftLooseBVars 0 2))).abstract #[k, ih]
  if z.hasFVar || b.hasFVar then unsupported "non-primitive Nat.brecOn history"
  return (z, b)

/-- A motive returning a closed object type, possibly followed by fixed arguments. -/
def resultTy (motive : Expr) (arity : Nat := 0) : Decode CoreTy := do
  let mut C ← readTy (← strip (mkApp motive (.bvar 0)))
  for _ in [:arity] do
    let .fn _ B := C | unsupported "too many recursor arguments"
    C := B
  return C

def readTm : Nat → Scope → Expr → Nat → Decode CoreTm
  | 0, _, _, _ => exhausted "expression depth"
  | fuel + 1, c, e, depth => do
    let e ← strip e
    let read := fun x => readTm fuel c x depth
    let h := e.getAppFn
    let xs := e.getAppArgs
    match e with
    | .bvar i => return .var (← c.index i true)
    | .lam _ a b _ =>
      let A ← readTy a
      return .lam A (← readTm fuel (c.variable A) b depth)
    | .lit (.natVal n) =>
      if n > (← get).limits.maxConvSteps then exhausted "maxConvSteps (numeral)"
      return Nat.repeat CoreTm.succ n .zero
    | _ => pure ()
    match h, xs with
    | .const ``Bool.false [], #[] => return .bfalse
    | .const ``Bool.true [], #[] => return .btrue
    | .const ``PUnit.unit [.succ .zero], #[] | .const ``Unit.unit [], #[] => return .unit
    | .const ``Nat.zero [], #[] => return .zero
    | .const ``Nat.succ [], #[] => return .lam .nat (.succ (.var 0))
    | .const ``Nat.succ [], #[n] => return .succ (← read n)
    | .const ``Bool.rec [.succ .zero], #[m, z, s, t] =>
      return .boolIf (← resultTy m) (← read z) (← read s) (← read t)
    | .const ``Nat.rec [.succ .zero], #[m, z, s, t] =>
      return .natRec (← resultTy m) (← read z) (← read s) (← read t)
    | .const ``Fin.elim0 [.succ .zero], #[a, t] => return .emptyElim (← readTy a) (← read t)
    | .const ``Empty.rec [.succ .zero], #[m, t] =>
      return .emptyElim (← resultTy m) (← read t)
    | .const ``Nat.brecOn [.succ .zero], _ =>
      unless xs.size >= 3 do unsupported "partial Nat.brecOn"
      let extra := xs.extract 3 xs.size
      let C ← resultTy xs[0]! extra.size
      let (z, b) ← recBranches xs[2]! extra depth
      let step ← readTm fuel ((c.variable .nat).variable C) b (depth + 1)
      return .natRec C (← read z) (.lam .nat (.lam C step)) (← read xs[1]!)
    | .proj n 0 obj, _ =>
      let v ← project fuel depth n obj
      return ← readTm fuel c (mkAppN v xs) (depth + 1)
    | .const n us, _ =>
      -- A recursor returning a function may itself be applied.
      if ((n == ``Bool.rec || n == ``Nat.rec) && xs.size > 4) ||
          ((n == ``Empty.rec || n == ``Fin.elim0) && xs.size > 2) then
        return .app (← read e.appFn!) (← read e.appArg!)
      let s ← get
      let key := n.toString
      if let some _ := s.env.findConst key then
        return ← xs.foldlM (fun t x => return CoreTm.app t (← read x)) (.const key)
      let (ty, v) ← specialize n us xs depth
      if !s.locked && us.isEmpty then
        if let some A := readTy? ty then
          let body ← readTm fuel {} v (depth + 1)
          modify fun st => { st with decls := st.decls ++ [⟨key, A, body⟩] }
          return ← xs.foldlM (fun t x => return CoreTm.app t (← read x)) (.const key)
      return ← readTm fuel c (mkAppN v xs) (depth + 1)
    | _, _ =>
      if let .app f x := e then return .app (← read f) (← read x)
      unsupported s!"data term {e}"

/-- Bound traversal even for an artificial, malformed snapshot. The independent
node counter also bounds branching work. -/
def syntaxDepth : Nat := 512

def term (c : Scope) (e : Expr) : Decode CoreTm := readTm syntaxDepth c e 0

def readProp : Nat → Scope → Expr → Nat → Decode CoreProp
  | 0, _, _, _ => exhausted "expression depth"
  | fuel + 1, c, e, depth => do
    let e ← strip e
    let read := fun x => readProp fuel c x depth
    if let .forallE _ a b _ := e then
      if let some A := readTy? a then
        return .all A (← readProp fuel (c.variable A) b depth)
      if b.hasLooseBVar 0 then unsupported "proof-dependent proposition"
      return .imp (← read a) (← read (b.lowerLooseBVars 1 1))
    match e.getAppFn, e.getAppArgs with
    | .const ``True [], #[] => return .top
    | .const ``False [], #[] => return .bot
    | .const ``Not [], #[a] => return .not (← read a)
    | .const ``And [], #[a,b] => return .and (← read a) (← read b)
    | .const ``Or [], #[a,b] => return .or (← read a) (← read b)
    | .const ``Iff [], #[a,b] => return .iff (← read a) (← read b)
    | .const ``Eq [.succ .zero], #[a,t,u] =>
      return .eq (← readTy a) (← term c t) (← term c u)
    | .const ``Exists [.succ .zero], #[a,p] =>
      let A ← readTy a
      return .ex A (← readProp fuel (c.variable A) (underBinder p) depth)
    | _, _ => readProp fuel c (← delta e depth) (depth + 1)
where
  underBinder (p : Expr) := mkApp (p.liftLooseBVars 0 1) (.bvar 0)

def prop (c : Scope) (e : Expr) : Decode CoreProp := readProp syntaxDepth c e 0

def motiveProp (c : Scope) (A : CoreTy) (p : Expr) : Decode CoreProp :=
  prop (c.variable A) (readProp.underBinder p)

structure Statement where
  defs : List ConstDecl
  conclusion : CoreProp
  deriving Repr

def Statement.env (r : Statement) : CoreEnv := r.defs.map .const

def readTarget : Decode Statement := do
  let t := (← get).source.target
  unless t.levelParams.isEmpty do unsupported "open universe parameters"
  let p ← prop {} t.type
  let r : Statement := ⟨(← get).decls, p⟩
  unless checkCoreEnv r.env && wfProp r.env [] p do unsupported "ill-typed statement"
  modify fun s => {s with locked := true}
  return r

def readStatement (s : SourceSnapshot) (limits : Limits := {}) : Except Failure Statement :=
  readTarget.run' {source := s, limits}

end Lean2ZFC.Source
