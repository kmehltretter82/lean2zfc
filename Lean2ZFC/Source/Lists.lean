import Lean2ZFC.Compile.Lists
import Lean2ZFC.Cli

/-! The first LeanZF reader, for equations between lists. It reads only the type
of a theorem, never its name or its proof. The element type becomes an arbitrary
set, possibly empty, and every premise is kept. Anything else is reported as an
unsupported feature instead of being dropped or approximated. -/
namespace Lean2ZFC.Source.ListReader
open Lean Lists

def maxDepth : Nat := 64

/-- The element type `α : Type u`, the type `List α` and the list variables so far. -/
private structure Ctx where
  level : Level
  elem : Expr
  lists : Array Expr := #[]

private def Ctx.list (c : Ctx) : Expr := mkApp (mkConst ``List [c.level]) c.elem

private def describe (e : Expr) : String :=
  match e.getAppFn.consumeMData with
  | .const n _ => s!"{n}"
  | .lit _ => "a literal"
  | .lam .. => "a function"
  | .forallE .. => "a quantifier or implication"
  | .sort _ => "a sort"
  | _ => "a local variable"

private def readTerm (c : Ctx) : Nat → Expr → Except Failure ListTerm
  | 0, _ => throw (.limit s!"list terms nested deeper than {maxDepth}")
  | fuel+1, e => do
    let e := e.consumeMData
    if let some i := c.lists.findIdx? (· == e) then return .var i
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``List.nil, #[_] => return .nil
    | some ``List.reverse, #[_, s] => return .reverse (← readTerm c fuel s)
    | some ``List.append, #[_, s, t] => return .append (← readTerm c fuel s) (← readTerm c fuel t)
    | some ``HAppend.hAppend, #[_, _, _, inst, s, t] =>
      -- Another instance could give `++` a different meaning.
      unless inst.consumeMData == mkApp2 (mkConst ``instHAppendOfAppend [c.level]) c.list
          (mkApp (mkConst ``List.instAppend [c.level]) c.elem) do
        throw (.unsupported "an append instance other than the one for lists")
      return .append (← readTerm c fuel s) (← readTerm c fuel t)
    | _, _ => throw (.unsupported s!"list term {describe e}")

private def isNonempty (c : Ctx) (t : Expr) : Bool :=
  t == mkApp (mkConst ``Nonempty [.succ c.level]) c.elem

/-- `α → False` or `¬ Nonempty α`. -/
private def isEmptyType (c : Ctx) (t : Expr) : Bool :=
  (match t with | .forallE _ d b _ => d == c.elem && b.isConstOf ``False | _ => false) ||
    t == mkApp (mkConst ``Not) (mkApp (mkConst ``Nonempty [.succ c.level]) c.elem)

/-- Read `∀ (α : Type u), [condition on α] → ∀ lists, s = t`. -/
def read (type : Expr) : Except Failure Goal := do
  let .forallE _ dom body _ := type.consumeMData
    | throw (.unsupported "a statement without an element type")
  let .sort (.succ u) := dom.consumeMData
    | throw (.unsupported s!"first binder {describe dom} instead of an element type")
  let fresh (i : Nat) := mkFVar ⟨.num `leanzf i⟩
  let mut c : Ctx := { level := u, elem := fresh 0 }
  let mut t := (body.instantiate1 c.elem).consumeMData
  let mut carrier := Carrier.any
  if let .forallE _ dom body _ := t then
    let dom := dom.consumeMData
    let found := if isNonempty c dom then .nonempty else if isEmptyType c dom then .empty else .any
    if found != .any then
      carrier := found
      if body.hasLooseBVars then throw (.unsupported "a statement that mentions a proof")
      t := body.consumeMData
  for i in [:maxVars+1] do
    let .forallE _ dom body _ := t | break
    unless dom.consumeMData == c.list do
      throw (.unsupported s!"premise or variable of type {describe dom}")
    if i == maxVars then throw (.limit s!"more than {maxVars} list variables")
    let x := fresh (i+1)
    c := { c with lists := c.lists.push x }
    t := (body.instantiate1 x).consumeMData
  unless t.isAppOfArity ``Eq 3 do throw (.unsupported s!"conclusion {describe t}")
  let #[a, l, r] := t.getAppArgs | throw (.unsupported "conclusion")
  unless a.consumeMData == c.list do throw (.unsupported s!"equation in {describe a}")
  return ⟨carrier, c.lists.size, ← readTerm c maxDepth l, ← readTerm c maxDepth r⟩

open Lean.Elab Lean.Elab.Command

/-- `#leanzf name` certifies a list equation in ZF, and `#leanzf name to CERT STMT`
also writes the certificate and the separately computed statement. -/
syntax (name := leanzf) "#leanzf " ident (" to " str str)? : command

elab_rules : command
  | `(#leanzf $id:ident $[to $cert:str $stmt:str]?) => do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let some (.thmInfo th) := (← getEnv).find? name | throwErrorAt id "expected a theorem"
    let g ← match read th.type with
      | .error e => throwErrorAt id (toString e)
      | .ok g => pure g
    let (m, out) ← match certify g with
      | .error e => throwErrorAt id "{((toString e).take 300).toString}"
      | .ok result => pure result
    if let (some c, some s) := (cert, stmt) then
      Cli.writeFile c.getString g.statement out.val (expected := some (s.getString, g.statement))
    let lemmas := match m.law.requires with
      | [] => ""
      | ls => s!" from {", ".intercalate (ls.map Law.name)}"
    logInfo m!"{name} accepted in ZF, proof rebuilt as {m.law.name}{lemmas}, {""
      }steps={out.val.size} formula_nodes={Cli.nodes out.val}"

end Lean2ZFC.Source.ListReader
