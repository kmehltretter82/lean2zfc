import Lean2ZFC.IZF.Json
import Lean.Elab.Command

/-! Checking a named IZF certificate with an explicit target. The term
must supply both a first-order statement and an executable proof tree. -/

namespace Lean2ZFC.IZF
open Lean Elab Command

def certifyNamed (name : String) (t : Theory) (c : Certificate)
    (paths : Option (String × String)) : CommandElabM Unit := do
  match ← certify t c paths with
  | .error e => throwError "{e}"
  | .ok _ => logInfo m!"{name} accepted logic=intuitionistic theory={t.tag}"

syntax (name := izfCertify) "#certify " ident " using " ident (" with " ident)?
  (" to " str str)? : command

macro_rules
  | `(#certify $id:ident using $target:ident $[with $ext:ident]? $[to $out:str $goal:str]?) => do
    unless target.getId == `izf do Macro.throwErrorAt target "expected izf"
    let theory ← match ext with
      | none => `(Theory.izf)
      | some e =>
        unless e.getId == `brouwer do Macro.throwErrorAt e "expected brouwer"
        `(Theory.izfBrouwer)
    let paths ← match out, goal with
      | some c, some s => `(some ($c, $s))
      | _, _ => `(none)
    `(run_cmd certifyNamed $(quote id.getId.toString) $theory $id $paths)

end Lean2ZFC.IZF
