import Lean2ZFC.Output
import Lean2ZFC.IZF.Check
import Lean.Data.Json

/-! Optional interchange layer. No JSON or file I/O dependencies in the calculus. -/

namespace Lean2ZFC.IZF
open Lean

deriving instance ToJson, FromJson for Formula
deriving instance ToJson, FromJson for Axiom
deriving instance ToJson, FromJson for Proof

def format := "lean2zfc.izf.v1"

def Theory.tag : Theory → String
  | .logic => "none"
  | .izf => "izf"
  | .izfBrouwer => "izf+brouwer"

def document (t : Theory) (goal : Formula) (d : Proof) : Json :=
  Json.mkObj [("format", format), ("logic", "intuitionistic"),
    ("theory", t.tag),
    ("statement", toJson goal), ("proof", toJson d)]

/-- Share the check-before-write path between the Lean command and the CLI. -/
def certify (t : Theory) (c : Certificate) (paths : Option (String × String)) :
    IO (Except String Unit) := do
  let (p, d) := c
  match check t p d with
  | .error e => return .error e
  | .ok _ =>
    if let some (path, expected) := paths then
      try
        Output.prepare [path, expected]
        IO.FS.writeFile path ((document t p d).compress ++ "\n")
        IO.FS.writeFile expected ((toJson p).compress ++ "\n")
      catch e => return .error e.toString
    return .ok ()

def readStatement (j : Json) : Except String Formula := do
  let goal : Formula ← fromJson? j
  unless j == toJson goal do throw "malformed expected statement"
  return goal

/-- The caller fixes both the theory and the goal. Re-encoding checks the
entire decoded document, including nested fields and the format version. -/
def checkDocument (t : Theory) (goal : Formula) (doc : Json) :
    Except String (PLift (Derives t [] goal)) := do
  let d ← doc.getObjValAs? Proof "proof"
  unless (← doc.getObjVal? "statement") == toJson goal do
    throw "certificate statement differs from expected statement"
  unless doc == document t goal d do throw "malformed certificate or wrong theory"
  check t goal d

end Lean2ZFC.IZF
