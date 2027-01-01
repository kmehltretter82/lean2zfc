import Lean2ZFC.IZF.Examples
import Lean2ZFC.IZF.Json

/-! File adapter for hand-written certificates. The checker itself needs no IO. -/

namespace Lean2ZFC.IZF.Cli

private def runWith (t : Theory) (args : List String) : IO UInt32 := do
  let examples := ("finiteInput", Examples.finiteInput) :: Examples.certificates
  match args with
  | ["emit", name, path, expected] =>
    if path == expected then IO.eprintln "expected two distinct paths"; return 2
    let some c := examples.lookup name
      | IO.eprintln s!"unknown IZF example {name}"; return 2
    match ← certify t c (some (path, expected)) with
    | .error e => IO.eprintln s!"REJECTED: {e}"; return 1
    | .ok _ =>
      IO.println s!"{name} accepted logic=intuitionistic theory={t.tag}"
      return 0
  | ["check", path, expected] =>
    let cert := Lean.Json.parse (← IO.FS.readFile path)
    let stmt := Lean.Json.parse (← IO.FS.readFile expected)
    let result : Except String Unit := do
      let p ← readStatement (← stmt)
      discard <| checkDocument t p (← cert)
    match result with
    | .error e => IO.eprintln s!"REJECTED: {e}"; return 1
    | .ok _ => IO.println s!"ACCEPTED logic=intuitionistic theory={t.tag}"; return 0
  | _ =>
    IO.eprintln "usage: lean2zfc izf [with brouwer] (emit NAME OUT STMT | check CERT STMT)"
    IO.eprintln s!"examples: {String.intercalate ", " (Examples.certificates.map Prod.fst)}"
    IO.eprintln "with brouwer: finiteInput"
    return 2

def run : List String → IO UInt32
  | "with" :: "brouwer" :: rest => runWith .izfBrouwer rest
  | args => runWith .izf args

end Lean2ZFC.IZF.Cli
