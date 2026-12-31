import Lean
import Lean2ZFC.ZLeanCore.Check

/-!
# From a named kernel theorem to a closed input for the source reader

This is the extraction boundary. Store expressions, including level arguments, before any
specialization or reduction. Do not follow the *proofs* of the logical rules we replace.
In particular the proof of Lean's funext is irrelevant to the graph rule.
-/

namespace Lean2ZFC.Source
open Lean ZLeanCore

structure Limits where
  maxSpecializations : Nat := 128
  maxUnfoldDepth : Nat := 64
  maxConvSteps : Nat := 2048
  maxDeclarations : Nat := 1024
  maxNodes : Nat := 50000
  deriving Repr

inductive Failure where
  | unsupportedFeature (what : String)
  | resourceLimitReached (which : String)
  deriving Repr

instance : ToString Failure where
  toString
    | .unsupportedFeature msg => s!"UnsupportedFeature: {msg}"
    | .resourceLimitReached budget => s!"ResourceLimitReached: {budget}"

structure SourceDecl where
  name : Name
  levelParams : List Name
  type : Expr
  value : Expr
  deriving Inhabited

structure SourceSnapshot where
  target : SourceDecl
  /-- Sorted by kernel name. Transparent definitions and inlineable helper theorems. -/
  definitions : List SourceDecl

/-- Only the source statement of these lemmas is relevant. The core checker checks
each replacement derivation, including its type. -/
def proofRule (n : Name) : Bool :=
  [``funext, ``Eq.symm, ``Eq.trans, ``Eq.subst, ``congrArg, ``Classical.em,
   ``And.left, ``And.right, ``Or.elim, ``Iff.mp, ``Iff.mpr, ``Exists.elim,
   ``False.elim, ``Bool.false_ne_true].contains n

def forbidden (n : Name) : Bool :=
  n == ``propext || n == `Lean.ofReduceBool || n == `Lean.ofReduceNat ||
    n == `sorryAx

/-- Read the transitive dependency closure, including helper bodies. Reject forbidden
dependencies even if beta/zeta reduction would discard the offending argument. -/
def snapshot (env : Environment) (name : Name) (limits : Limits := {}) :
    Except Failure SourceSnapshot := do
  let some (.thmInfo t) := env.find? name
    | throw (.unsupportedFeature s!"{name} is not a theorem")
  let target : SourceDecl := ⟨t.name, t.levelParams, t.type, t.value⟩
  let mut todo := (t.type.getUsedConstants ++ t.value.getUsedConstants).toList
  let mut seen : NameSet := {}
  let mut defs := #[]
  -- Each pass removes every already visited name and expands at most one new name.
  for i in [:limits.maxDeclarations + 1] do
    todo := todo.dropWhile seen.contains
    let n :: rest := todo | return ⟨target, (defs.qsort (fun a b : SourceDecl => a.name.lt b.name)).toList⟩
    if i == limits.maxDeclarations then throw (.resourceLimitReached "maxDeclarations")
    if forbidden n then throw (.unsupportedFeature s!"forbidden dependency {n}")
    let some d := env.find? n | throw (.unsupportedFeature s!"missing dependency {n}")
    if d.isUnsafe then throw (.unsupportedFeature s!"unsafe dependency {n}")
    -- Lean 4.36 generates a new axiom for native_decide. Reject by declaration
    -- kind so no naming convention or particular helper name is required.
    if let .axiomInfo _ := d then throw (.unsupportedFeature s!"axiom dependency {n}")
    if let .opaqueInfo _ := d then throw (.unsupportedFeature s!"opaque dependency {n}")
    seen := seen.insert n
    todo := d.type.getUsedConstants.toList ++ rest
    let body? := match d with
      | .defnInfo v => some v.value
      | .thmInfo v => if proofRule n then none else some v.value
      | _ => none
    if let some v := body? then
      defs := defs.push (⟨n, d.levelParams, d.type, v⟩ : SourceDecl)
      todo := v.getUsedConstants.toList ++ todo
  throw (.resourceLimitReached "maxDeclarations")

/-- The state is local to one run. Proof decoding cannot add definitions to the
statement's environment. -/
structure DecodeState where
  source : SourceSnapshot
  limits : Limits
  instances : List (Name × List Level × List Expr) := []
  decls : List ConstDecl := []
  locked : Bool := false
  nodes : Nat := 0
  conversions : Nat := 0

abbrev Decode := StateT DecodeState (Except Failure)

def unsupported {α} (why : String) : Decode α := throw (.unsupportedFeature why)
def exhausted {α} (which : String) : Decode α := throw (.resourceLimitReached which)

def tick : Decode Unit := do
  let s ← get
  if s.nodes >= s.limits.maxNodes then exhausted "maxNodes"
  set {s with nodes := s.nodes + 1}

def DecodeState.env (s : DecodeState) : CoreEnv := s.decls.map .const

/-- Instantiate universe parameters before inspecting the argument telescope. Distinct
type arguments at the same universe count as distinct specializations. -/
def specialize (n : Name) (us : List Level) (args : Array Expr) (depth : Nat) :
    Decode (Expr × Expr) := do
  let s ← get
  if depth >= s.limits.maxUnfoldDepth then exhausted "maxUnfoldDepth"
  let some d := s.source.definitions.find? (·.name == n)
    | unsupported s!"cannot unfold {n}"
  unless d.levelParams.length == us.length && !us.any (fun u => u.hasParam || u.hasMVar) do
    unsupported s!"unresolved universe at {n}"
  let ty := d.type.instantiateLevelParams d.levelParams us
  let mut types := #[]
  let mut t := ty
  for a in args do
    let .forallE _ dom b _ := t.consumeMData | break
    unless dom.consumeMData.isSort do break
    types := types.push a
    t := b.instantiate1 a
  let key := (n, us, types.toList)
  unless s.instances.contains key do
    if s.instances.length >= s.limits.maxSpecializations then exhausted "maxSpecializations"
    set {s with instances := key :: s.instances}
  return (ty, d.value.instantiateLevelParams d.levelParams us)

end Lean2ZFC.Source
