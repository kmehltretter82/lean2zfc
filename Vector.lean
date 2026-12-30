import Lean
import Lean2ZFC.PureZFC.Parse

open Lean
open Lean2ZFC.PureZFC

namespace Vector

def errorKind : CheckError → String
  | .emptyCertificate => "emptyCertificate"
  | .badPremise _ _ => "badPremise"
  | .illFormedSequent _ => "illFormedSequent"
  | .ruleMismatch _ _ => "ruleMismatch"
  | .escapedHypothesis _ => "escapedHypothesis"
  | .schemaSideCondition _ => "schemaSideCondition"
  | .choiceForbidden _ => "choiceForbidden"
  | .statementNotClosed => "statementNotClosed"
  | .rootMismatch => "rootMismatch"

def errorStep : CheckError → Option Nat
  | .badPremise k _ => some k
  | .illFormedSequent k => some k
  | .ruleMismatch k _ => some k
  | .escapedHypothesis k => some k
  | .schemaSideCondition k => some k
  | .choiceForbidden k => some k
  | _ => none

def errorRule : CheckError → Option String
  | .ruleMismatch _ rule => some rule
  | _ => none

def errorJson (kind : String) (step : Option Nat) (rule : Option String) (message : String) : Json :=
  let fields := [("ok", Json.bool false), ("kind", Json.str kind)]
  let fields := match step with
    | some k => fields ++ [("step", Json.num k)]
    | none => fields
  let fields := match rule with
    | some r => fields ++ [("rule", Json.str r)]
    | none => fields
  let fields := if message.isEmpty then fields else fields ++ [("message", Json.str message)]
  Json.mkObj fields

def checkErrorJson (error : CheckError) : Json :=
  errorJson (errorKind error) (errorStep error) (errorRule error) ""

def main (args : List String) : IO Unit := do
  if args.length != 1 then
    IO.println (errorJson "schemaError" none none "expected one certificate path").compress
    return
  let text ← IO.FS.readFile args.head!
  match Json.parse text with
  | .error error => IO.println (errorJson "schemaError" none none error).compress
  | .ok json =>
    match ParsedCert.parseCert json with
    | .error error => IO.println (errorJson "schemaError" none none error).compress
    | .ok parsed =>
      match checkZFCDiag parsed.policy parsed.cert parsed.statement with
      | .ok _ => IO.println (Json.mkObj [("ok", Json.bool true)]).compress
      | .error error => IO.println (checkErrorJson error).compress

end Vector

def main (args : List String) : IO Unit :=
  Vector.main args
