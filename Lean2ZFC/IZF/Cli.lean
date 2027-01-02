import Lean2ZFC.IZF.Examples
import Lean2ZFC.IZF.Json

/-! File adapter for hand-written and compiled certificates. The checker itself needs no IO. -/

namespace Lean2ZFC.IZF.Cli
open Lean (Json)

private def pairs : List String → Option (List (String × String))
  | [] => some []
  | a :: b :: rest => ((a, b) :: ·) <$> pairs rest
  | _ => none

private def read (path : String) : IO (Except String Json) := do
  return Json.parse (← IO.FS.readFile path)

/-- One verdict per pair. With several pairs each line starts with its first file. -/
private def each (files : List String) (job : String → String → IO (Except String String)) :
    IO UInt32 := do
  let some ps := pairs files | IO.eprintln "expected pairs of files"; return 2
  let mut code := 0
  for (a, b) in ps do
    let label := if ps.length > 1 then s!"{a}: " else ""
    match ← job a b with
    | .error e => code := 1; IO.eprintln s!"{label}REJECTED: {e}"
    | .ok line => IO.println s!"{label}{line}"
  return code

private def replay (t : Theory) (goal : Json → Except String Formula) (path expected : String) :
    IO (Except String String) := do
  let cert ← read path
  let stmt ← read expected
  return do
    discard <| checkDocument t (← goal (← stmt)) (← cert)
    return s!"ACCEPTED logic=intuitionistic theory={t.tag}"

private def runWith (t : Theory) (args : List String) : IO UInt32 := do
  let examples := ("finiteInput", Examples.finiteInput) ::
    Examples.certificates ++ Encoding.certificates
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
  | "check" :: a :: b :: rest => each (a :: b :: rest) (replay t readStatement)
  | _ =>
    IO.eprintln "usage: lean2zfc izf [with brouwer] (emit NAME OUT STMT | check (CERT STMT)…)"
    IO.eprintln "       lean2zfc izf source (emit NAME OUT STMT SOURCE | check (CERT SOURCE)… | translate (SOURCE STMT)…)"
    IO.eprintln s!"examples: {String.intercalate ", " ((Examples.certificates ++ Encoding.certificates).map Prod.fst)}"
    IO.eprintln s!"source: {String.intercalate ", " (Source.Examples.theorems.map Prod.fst)}"
    IO.eprintln "with brouwer: finiteInput"
    return 2

private def runSource : List String → IO UInt32
  | ["emit", name, path, expected, source] => do
    let some t := Source.Examples.theorems.lookup name
      | IO.eprintln s!"unknown IZF source theorem {name}"; return 2
    let result ← match t.certificate with
      | .error e => pure (.error e)
      | .ok c => certify .izf c (some (path, expected)) (some (source, t.goal))
    match result with
    | .error e => IO.eprintln s!"REJECTED: {e}"; return 1
    | .ok _ => IO.println s!"{name} accepted logic=intuitionistic theory=izf"; return 0
  | "check" :: a :: b :: rest =>
    each (a :: b :: rest) (replay .izf fun j => Source.Goal.formula <$> readSource j)
  | "translate" :: a :: b :: rest => each (a :: b :: rest) fun source out => do
    match (← read source) >>= readSource with
    | .error e => return .error e
    | .ok g =>
      Output.prepare [out]
      IO.FS.writeFile out ((Lean.toJson g.formula).compress ++ "\n")
      return .ok "TRANSLATED"
  | _ => runWith .izf []

def run : List String → IO UInt32
  | "with" :: "brouwer" :: rest => runWith .izfBrouwer rest
  | "source" :: rest => runSource rest
  | args => runWith .izf args

end Lean2ZFC.IZF.Cli
