import Lean2ZFC.IZF.Json
import Lean.Elab.Command

/-! Checking a named IZF certificate or source theorem with an explicit target.
A certificate supplies a first-order statement and a proof tree. A source
theorem is compiled first, and its goal can be exported to a third file. -/

namespace Lean2ZFC.IZF
open Lean Elab Command

class Target (α : Type) where
  certificate : α → Except String Certificate
  source : α → Option Source.Goal := fun _ => none

instance : Target (Formula × Proof) where
  certificate := .ok

instance : Target Source.Theorem where
  certificate := Source.Theorem.certificate
  source t := some t.goal

def certifyNamed {α : Type} [Target α] (name : String) (t : Theory) (x : α)
    (paths : Option (String × String × Option String)) : CommandElabM Unit := do
  let c ← match Target.certificate x with
    | .error e => throwError "{e}"
    | .ok c => pure c
  let source ← match paths with
    | some (_, _, some path) =>
      let some g := Target.source x | throwError "only a source theorem has a source file"
      pure (some (path, g))
    | _ => pure none
  match ← certify t c (paths.map fun (a, b, _) => (a, b)) source with
  | .error e => throwError "{e}"
  | .ok _ => logInfo m!"{name} accepted logic=intuitionistic theory={t.tag}"

syntax (name := izfCertify) "#certify " ident " using " ident (" with " ident)?
  (" to " str str (str)?)? : command

macro_rules
  | `(#certify $id:ident using $target:ident $[with $ext:ident]? $[to $out:str $goal:str $[$src:str]?]?) => do
    unless target.getId == `izf do Macro.throwErrorAt target "expected izf"
    let theory ← match ext with
      | none => `(Theory.izf)
      | some e =>
        unless e.getId == `brouwer do Macro.throwErrorAt e "expected brouwer"
        `(Theory.izfBrouwer)
    let paths ← match out, goal, src with
      | some c, some s, some (some f) => `(some ($c, $s, some $f))
      | some c, some s, _ => `(some ($c, $s, none))
      | _, _, _ => `(none)
    `(run_cmd certifyNamed $(quote id.getId.toString) $theory $id $paths)

end Lean2ZFC.IZF
