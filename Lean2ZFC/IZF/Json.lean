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

/-- Inspect both destinations before opening either. Canonicalizing the parent
also handles aliases of files that have yet to be created. -/
private def destination (path : System.FilePath) :
    IO (System.FilePath × Option IO.FS.Metadata) := do
  let some file := path.fileName
    | throw (IO.userError s!"expected an output file: {path}")
  let entry ← try pure (some (← path.symlinkMetadata)) catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  if let some md := entry then
    let target ← if md.type == .symlink then
        try path.metadata catch
          | .noFileOrDirectory .. =>
            throw (IO.userError s!"refusing to write through dangling symlink: {path}")
          | e => throw e
      else pure md
    unless target.type == .file do throw (IO.userError s!"expected an output file: {path}")
    return (← IO.FS.realPath path, some target)
  let parent := path.parent.getD "."
  unless ← parent.isDir do throw (IO.userError s!"expected an output directory: {parent}")
  return ((← IO.FS.realPath parent) / file, none)

/-- Lean exposes link counts but no inode numbers. Conservatively reject
multiply linked files with indistinguishable metadata. -/
private def possibleHardLinks : Option IO.FS.Metadata → Option IO.FS.Metadata → Bool
  | some a, some b => a.numLinks > 1 && a.numLinks == b.numLinks &&
      a.byteSize == b.byteSize && a.modified == b.modified
  | _, _ => false

/-- Share the check-before-write path between the Lean command and the CLI. -/
def certify (t : Theory) (c : Certificate) (paths : Option (String × String)) :
    IO (Except String Unit) := do
  let (p, d) := c
  match check t p d with
  | .error e => return .error e
  | .ok _ =>
    if let some (path, expected) := paths then
      if path == expected then return .error "expected two distinct paths"
      try
        let (a, ma) ← destination path
        let (b, mb) ← destination expected
        if a == b || possibleHardLinks ma mb then return .error "expected two distinct paths"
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
