import Lean2ZFC.PureZFC.Json

namespace Lean2ZFC.PureZFC

open Lean

structure ParsedCert where
  policy : ChoicePolicy
  statement : Formula
  cert : ZFCCert

namespace ParsedCert

def field (json : Json) (name : String) : Except String Json :=
  json.getObjVal? name

def natField (json : Json) (name : String) : Except String Nat := do
  let value ← field json name
  value.getNat?

def stringField (json : Json) (name : String) : Except String String := do
  let value ← field json name
  value.getStr?

def arrayField (json : Json) (name : String) : Except String (Array Json) := do
  let value ← field json name
  value.getArr?

partial def formula : Json → Except String Formula
  | json => do
    let kind ← stringField json "k"
    match kind with
    | "mem" => pure (.mem (← natField json "i") (← natField json "j"))
    | "eq" => pure (.eq (← natField json "i") (← natField json "j"))
    | "bot" => pure .bot
    | "imp" => pure (.imp (← formula (← field json "l")) (← formula (← field json "r")))
    | "all" => pure (.all (← formula (← field json "body")))
    | _ => throw s!"unknown formula kind {kind}"

def parseAxiom (json : Json) : Except String ZFAxiom := do
  let name ← stringField json "name"
  match name with
  | "ext" => pure .ext
  | "emptySet" => pure .emptySet
  | "pairing" => pure .pairing
  | "union" => pure .union
  | "powerset" => pure .powerset
  | "infinity" => pure .infinity
  | "regularity" => pure .regularity
  | "choice" => pure .choice
  | "separation" => pure (.separation (← formula (← field json "phi")))
  | "replacement" => pure (.replacement (← formula (← field json "psi")))
  | _ => throw s!"unknown axiom {name}"

def rule (json : Json) : Except String Rule := do
  let op ← stringField json "op"
  match op with
  | "hyp" => pure .hyp
  | "weaken" => pure (.weaken (← natField json "p"))
  | "mp" => pure (.mp (← natField json "p") (← natField json "q"))
  | "impIntro" => pure (.impIntro (← natField json "p") (← formula (← field json "phi")))
  | "exFalso" => pure (.exFalso (← natField json "p"))
  | "dne" => pure (.dne (← natField json "p"))
  | "allIntro" => pure (.allIntro (← natField json "p"))
  | "allElim" => pure (.allElim (← natField json "p") (← natField json "v"))
  | "eqRefl" => pure .eqRefl
  | "eqSubst" => pure (.eqSubst (← formula (← field json "phi"))
      (← natField json "i") (← natField json "j"))
  | "liftDepth" => pure (.liftDepth (← natField json "p"))
  | "dropDepth" => pure (.dropDepth (← natField json "p"))
  | "axiom" => pure (.ax (← parseAxiom (← field json "axiom")))
  | _ => throw s!"unknown rule {op}"

def sequent (json : Json) : Except String Sequent := do
  let depth ← natField json "depth"
  let hyps ← arrayField json "hyps"
  let hyps' ← hyps.mapM formula
  let concl ← formula (← field json "concl")
  pure ⟨depth, hyps'.toList, concl⟩

def step (json : Json) : Except String CertStep := do
  let rule' ← rule (← field json "rule")
  let seq ← sequent (← field json "seq")
  pure ⟨rule', seq⟩

def parsePolicy (json : Json) : Except String ChoicePolicy := do
  let value ← stringField json "policy"
  match value with
  | "zfOnly" => pure .zfOnly
  | "zfc" => pure .zfc
  | _ => throw s!"unknown policy {value}"

def parseCert (json : Json) : Except String ParsedCert := do
  let format ← stringField json "format"
  if format != "lean2zfc.pzfc.v0" then
    throw "unsupported format"
  let policy' ← parsePolicy json
  let statement ← formula (← field json "statement")
  let steps ← arrayField json "steps"
  let cert ← steps.mapM step
  pure ⟨policy', statement, cert⟩

end ParsedCert

end Lean2ZFC.PureZFC
