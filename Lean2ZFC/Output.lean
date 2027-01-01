import Init.System.IO

/-! Common output checks for certificates and their expected statements. -/
namespace Lean2ZFC.Output

/-- Inspect a destination without opening it. Canonicalizing the parent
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

/-- Reserve absent paths before writing any payload. Exclusive creation
lets the filesystem detect aliases even when case or Unicode normalization
differs. Roll back only entries created here if a later reservation fails. -/
private def reserve (message : String) : List System.FilePath → IO Unit
  | [] => pure ()
  | path :: rest => do
    try
      discard <| IO.FS.Handle.mk path .writeNew
    catch
      | .alreadyExists .. => throw (IO.userError message)
      | e => throw e
    try reserve message rest catch e =>
      IO.FS.removeFile path
      throw e

/-- Validate the whole group before opening an existing file for writing. -/
def prepare (paths : List String) : IO Unit := do
  let message := if paths.length == 3 then "expected three distinct paths"
    else "expected two distinct paths"
  let mut seen := []
  let mut missing := []
  for path in paths do
    let (a, ma) ← destination path
    if seen.any (fun (b, mb) => a == b || possibleHardLinks ma mb) then
      throw (IO.userError message)
    seen := (a, ma) :: seen
    if ma.isNone then missing := a :: missing
  reserve message missing

end Lean2ZFC.Output
