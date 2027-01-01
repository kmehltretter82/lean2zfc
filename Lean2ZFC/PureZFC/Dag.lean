import Lean2ZFC.Build.Builder
import Lean2ZFC.PureZFC.Json

/-! A compact transport for the unchanged PureZFC checker. All formula
slots are references. Both children of a node must precede that node. -/
namespace Lean2ZFC.PureZFC.Dag
open Lean

def format := "lean2zfc.pzfc.dag.v1"

private def checkLimits (size height : Nat) : Except String Unit := do
  if size > 4194304 then throw s!"excessive formula expansion: {size} nodes exceed 4194304"
  if height > 512 then throw s!"excessive formula expansion: height {height} exceeds 512"

private structure Ref where
  id : Nat
  height : Nat

private structure Pool where
  ids : Std.HashMap Formula Ref := {}
  nodes : Array Json := #[]

private abbrev Encode := StateT Pool (Except String)

private def internNode (f : Formula) : Encode Ref := do
  if let some r := (← get).ids[f]? then return r
  let (node, height) ← match f with
    | .imp a b => do
      let l ← internNode a
      let r ← internNode b
      pure (Json.arr #["imp", toJson l.id, toJson r.id], max l.height r.height + 1)
    | .all a => do
      let r ← internNode a
      pure (Json.arr #["all", toJson r.id], r.height + 1)
    | .eq i j => pure (Json.arr #["eq", toJson i, toJson j], 1)
    | .mem i j => pure (Json.arr #["mem", toJson i, toJson j], 1)
    | .bot => pure (Json.arr #["bot"], 1)
  liftM (checkLimits f.size height)
  let r : Ref := ⟨(← get).nodes.size, height⟩
  modify fun s => ⟨s.ids.insert f r, s.nodes.push node⟩
  return r

private def intern (f : Formula) : Encode Json := do
  return toJson (← internNode f).id

private def ruleJson (r : Rule) : Encode Json := do
  let ax (body : Json) := Json.mkObj [("op","axiom"), ("axiom",body)]
  match r with
  | .impIntro i p => return Json.mkObj [("op","impIntro"),("p",toJson i),("phi",← intern p)]
  | .eqSubst p i j => return Json.mkObj [("op","eqSubst"),("i",toJson i),("j",toJson j),("phi",← intern p)]
  | .ax (.separation p) => return ax (Json.mkObj [("name","separation"),("phi",← intern p)])
  | .ax (.replacement p) => return ax (Json.mkObj [("name","replacement"),("psi",← intern p)])
  | _ => return r.toJson

private def stepJson (st : CertStep) : Encode Json := do
  let seq := Json.mkObj [("depth",toJson st.seq.depth),
    ("hyps",.arr (← st.seq.hyps.toArray.mapM intern)), ("concl",← intern st.seq.concl)]
  return Json.mkObj [("rule",← ruleJson st.rule),("seq",seq)]

def encode (policy : ChoicePolicy) (stmt : Formula) (c : ZFCCert) : Except String Json := do
  let (statement, pool) ← (intern stmt).run {}
  let (steps, pool) ← (c.mapM stepJson).run pool
  return Json.mkObj [("format",format), ("policy",policy.toJson), ("statement",statement),
    ("nodes",.arr pool.nodes), ("steps",.arr steps)]

private structure Node where
  f : Formula
  size : Nat
  height : Nat

private def getNode (pool : Array Node) (j : Json) : Except String Node := do
  let i ← j.getNat?
  let some f := pool[i]? | throw "unknown or forward formula reference"
  return f

private def decodeNode (pool : Array Node) (j : Json) : Except String Node := do
  match ← j.getArr? with
  | #[.str "mem", i, k] => return ⟨.mem (← i.getNat?) (← k.getNat?), 1, 1⟩
  | #[.str "eq", i, k] => return ⟨.eq (← i.getNat?) (← k.getNat?), 1, 1⟩
  | #[.str "bot"] => return ⟨.bot, 1, 1⟩
  | #[.str "all", a] =>
    let p ← getNode pool a
    return ⟨.all p.f, p.size + 1, p.height + 1⟩
  | #[.str "imp", a, b] =>
    let p ← getNode pool a
    let q ← getNode pool b
    return ⟨.imp p.f q.f, p.size + q.size + 1, max p.height q.height + 1⟩
  | _ => throw "malformed formula table entry"

def decode (j : Json) : Except String (ChoicePolicy × Formula × ZFCCert) := do
  unless (← j.getObj?).size == 5 && (← j.getObjValAs? String "format") == format do
    throw "invalid DAG certificate header"
  let policy ← match ← j.getObjValAs? String "policy" with
    | "zfOnly" => pure ChoicePolicy.zfOnly
    | "zfc" => pure ChoicePolicy.zfc
    | _ => throw "invalid policy"
  let mut pool := #[]
  for entry in ← (← j.getObjVal? "nodes").getArr? do
    let node ← decodeNode pool entry
    checkLimits node.size node.height
    pool := pool.push node
  let read (x : Json) := (getNode pool x).map (·.f)
  let stmt ← read (← j.getObjVal? "statement")
  let cert ← (← (← j.getObjVal? "steps").getArr?).mapM (CertStep.decode read)
  return (policy, stmt, cert)

end Lean2ZFC.PureZFC.Dag
