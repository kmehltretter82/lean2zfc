import Lean2ZFC.Compile.Family
import Lean2ZFC.Source.Read
import Lean2ZFC.Cli

/-! A bounded family reader. Re-prove the operation laws from their types
instead of following the array or quotient implementation in Lean. Acceptance
requires an independent first-order certificate for the exact generated goal.
The only user definition unfolded here is the body of a Fin constructor. -/
namespace Lean2ZFC.Source.FamilyReader
open Lean PureZFC PureZFC.Formula Family

private inductive Binding where
  | carrier (a : Nat)
  | elem (x a : Nat)
  | graph (f n a : Nat)
  | pred (s a : Nat)
  | rel (r a : Nat)
  | premise (p : Formula)

private structure Ctx where
  vars : Nat
  guards : List Formula
  entries : List (Expr × Binding) := []
  data : Bool := false

private def Ctx.lookup (c : Ctx) (x : Expr) := c.entries.lookup x.consumeMData

private def Ctx.carrier (c : Ctx) (a : Expr) : Option Nat := do
  if a.isConstOf ``Nat then return 0
  if a.isConstOf ``Bool then return 1
  let .carrier i ← c.lookup a | none
  return i

private def Ctx.elem (c : Ctx) (x : Expr) (a : Nat) : Option Nat := do
  let .elem i b ← c.lookup x | none
  guard (a == b)
  return i

private def Ctx.graph (c : Ctx) (f : Expr) (n a : Nat) : Option Nat := do
  let .graph i m b ← c.lookup f | none
  guard (n == m && a == b)
  return i

private def Ctx.bind (c : Ctx) (x t : Expr) : Option Ctx := do
  let t := t.consumeMData
  let i := c.vars
  let varDecl (b : Binding) (guards : List Formula) (data := true) :=
    {vars := i+1, guards := c.guards ++ guards, entries := (x,b) :: c.entries,
     data := c.data || data : Ctx}
  let proof (p : Formula) :=
    {c with guards := c.guards ++ [p], entries := (x,.premise p) :: c.entries, data := true}
  if t == mkSort (.succ .zero) then
    guard (!c.data)
    return varDecl (.carrier i) [] false
  if let some a := c.carrier t then return varDecl (.elem i a) [.mem i a]
  if let .forallE _ dom body _ := t then
    guard (!body.hasLooseBVar 0)
    if dom.isAppOfArity ``Fin 1 then
      let n ← c.elem dom.appArg! 0
      let a ← c.carrier body
      return varDecl (.graph i n a) [isFun n a i]
    guard (!c.data)
    let a ← c.carrier dom
    if body.isProp then return varDecl (.pred i a) [] false
    let .forallE _ dom' body' _ := body | none
    guard (dom == dom' && body'.isProp)
    return varDecl (.rel i a) [] false
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``Fin, #[k] =>
    let n ← c.elem k 0
    return varDecl (.elem i n) [.mem i n]
  | some ``Vector, #[A, k] =>
    let n ← c.elem k 0
    let a ← c.carrier A
    return varDecl (.graph i n a) [isFun n a i]
  | some ``Setoid, #[A] =>
    guard (!c.data)
    let a ← c.carrier A
    let refl := Formula.all (.imp (.mem 0 (a+1)) (isApp (i+1) 0 0))
    let symm := alls 2 (.imp (.mem 1 (a+2)) (.imp (.mem 0 (a+2))
      (.imp (isApp (i+2) 1 0) (isApp (i+2) 0 1))))
    let trans := alls 3 (.imp (.mem 2 (a+3)) (.imp (.mem 1 (a+3)) (.imp (.mem 0 (a+3))
      (.imp (isApp (i+3) 2 1) (.imp (isApp (i+3) 1 0) (isApp (i+3) 2 0))))))
    return varDecl (.rel i a) [refl, symm, trans] false
  | some ``Eq, #[A, l, r] =>
    let a ← c.carrier A
    return proof (.eq (← c.elem l a) (← c.elem r a))
  | some ``Setoid.r, #[_, s, l, r] =>
    let .rel j a ← c.lookup s | none
    return proof (isApp j (← c.elem l a) (← c.elem r a))
  | none, #[y] =>
    let .pred j a ← c.lookup t.getAppFn | none
    return proof (.mem (← c.elem y a) j)
  | none, #[l, r] =>
    let .rel j a ← c.lookup t.getAppFn | none
    return proof (isApp j (← c.elem l a) (← c.elem r a))
  | _, _ => none

private def successorOf (s n : Expr) : Bool :=
  if s.isAppOfArity ``Nat.succ 1 then s.appArg! == n else
  match s.getAppFn.constName?, s.getAppArgs with
  | some ``Nat.add, #[a, b] => a == n && finBound? b == some 1
  | some ``HAdd.hAdd, #[_, _, _, inst, a, b] =>
    inst == mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat) &&
    a == n && finBound? b == some 1
  | _, _ => false

private def finBody (env : Environment) (e : Expr) : Option Expr := do
  if e.isAppOf ``Fin.mk then return e
  let .const name [] := e.getAppFn | none
  let some (.defnInfo d) := env.find? name | none
  guard (!(ConstantInfo.defnInfo d).isUnsafe && d.levelParams.isEmpty)
  return (mkAppN d.value e.getAppArgs).headBeta.consumeMData

private def readOp (env : Environment) (c : Ctx) (a lhs rhs : Expr) : Option Op := do
  match lhs.getAppFn.constName?, lhs.getAppArgs with
  | some ``Fin.val, #[bound, term] =>
    guard (a.isConstOf ``Nat)
    if term.isAppOf ``Fin.cast then
      let #[s,t,h,x] := term.getAppArgs | none
      let n ← c.elem s 0
      let m ← c.elem t 0
      let .premise heq ← c.lookup h | none
      guard (heq == .eq n m && bound == t && rhs == mkApp2 (mkConst ``Fin.val) s x)
      return .castType n m (← c.elem x n)
    let b ← finBody env term
    let #[k,v,_] := b.getAppArgs | none
    guard (b.isAppOf ``Fin.mk && k == bound && successorOf k rhs && v == rhs)
    return .stepFin 0 (← c.elem rhs 0)
  | some ``Vector.get, #[A, k, v, idx] =>
    guard (a == A)
    let n ← c.elem k 0
    let i ← c.elem idx n
    let B ← c.carrier A
    match v.getAppFn.constName?, v.getAppArgs with
    | some ``Vector.replicate, #[A',k',x] =>
      guard (A == A' && k == k' && x == rhs)
      return .replicate n B (← c.elem x B) i
    | some ``Vector.ofFn, #[k',A',f] =>
      guard (A == A' && k == k' && rhs == mkApp f idx)
      let g := if f.isAppOfArity ``Vector.get 3 then f.appArg! else f
      return .get n B (← c.graph g n B) i
    | _, _ => none
  | some ``List.length, #[A,l] =>
    let #[A',k,f] := l.getAppArgs | none
    guard (a.isConstOf ``Nat && l.isAppOf ``List.ofFn && A == A' && k == rhs)
    let n ← c.elem k 0
    let B ← c.carrier A
    return .lengthOfFn 0 B n (← c.graph f n B)
  | some ``Subtype.val, #[A,p,s] =>
    let #[A',p',x,h] := s.getAppArgs | none
    guard (s.isAppOf ``Subtype.mk && A == A' && A == a && p == p' && x == rhs)
    let .pred j B ← c.lookup p | none
    let i ← c.elem x B
    let .premise condition ← c.lookup h | none
    guard (condition == .mem i j)
    return .subtype B i (.mem 0 (j+1))
  | some ``Quot.mk, #[A,r,x] | some ``Quotient.mk, #[A,r,x] =>
    let #[A',r',y] := rhs.getAppArgs | none
    guard (lhs.getAppFn == rhs.getAppFn && A == A' && r == r')
    let .rel j B ← c.lookup r | none
    let u ← c.elem x B
    let v ← c.elem y B
    guard (c.guards.contains (isApp j u v))
    return .quotSound B u v (isApp (j+2) 0 1)
  | _, _ => none

/-- Only the theorem type is read. There is no dispatch on theorem names. -/
def read (env : Environment) (type : Expr) : Option Problem := do
  let mut t := type
  let mut c : Ctx := if type.getUsedConstants.contains ``Bool then
    ⟨2, [isOmega 0, isTwo 1], [], false⟩ else ⟨1, [isOmega 0], [], false⟩
  for i in [:syntaxDepth] do
    t := t.consumeMData
    let .forallE _ dom body _ := t | break
    let x := mkFVar ⟨.num `family i⟩
    c ← c.bind x dom
    t := body.instantiate1 x
  guard (t.isAppOfArity ``Eq 3)
  let #[a,l,r] := t.getAppArgs | none
  return ⟨c.vars, c.guards, ← readOp env c a l.consumeMData r.consumeMData⟩

open Lean.Elab Lean.Elab.Command

syntax (name := zfcFamily) "#zfc_family " ident (" to " str str)? : command

elab_rules : command
  | `(#zfc_family $id:ident $[to $cert:str $stmt:str]?) => do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let env ← getEnv
    let some (.thmInfo th) := env.find? name | throwErrorAt id "expected a theorem"
    let some p := read env th.type | throwErrorAt id "unsupported bounded family statement"
    let result ← match Family.certify .zfOnly p with
      | .error e => throwErrorAt id "{(e.take 300).toString}"
      | .ok out => pure out
    if let (some c, some s) := (cert, stmt) then
      if c.getString == s.getString then throwError "expected two distinct paths"
      Cli.writeFile c.getString p.statement result.val
      IO.FS.writeFile s.getString (p.statement.write "" ++ "\n")
    logInfo m!"{name} family law accepted under zfOnly, steps={result.val.size} formula_nodes={Cli.nodes result.val}"

end Lean2ZFC.Source.FamilyReader
