import Lean2ZFC.Source.Correspondence
import Lean2ZFC.Source.Lower
import Lean2ZFC.Source.Logic
import Lean2ZFC.Cli
import Lean2ZFC.IZF.Command

/-!
# Certifying named Lean theorems

    #zfc_certify Nat.zero_add
    #zfc_certify Nat.zero_add using classical with zfc
    #zfc_certify myTheorem using minimal to "proof.cert.json" "expected.json"
    #zfc_certify myCertificate using izf with brouwer

The bare command retains its classical ZF default. An explicit logic by
itself selects propositional natural deduction without set axioms.
`using izf` expects a named first-order certificate and checks it directly.
-/

namespace Lean2ZFC.Source
open Lean Elab Command ZLeanCore

inductive Theory where
  | none | zf | zfc
  deriving DecidableEq, Repr

/-- Only supported combinations have a backend. Never silently strengthen a logic. -/
inductive Backend where
  | logic (rules : ND.Logic)
  | sets (policy : PureZFC.ChoicePolicy)
  deriving DecidableEq, Repr

def selectBackend : ND.Logic → Theory → Except String Backend
  | m, .none => .ok (.logic m)
  | .classical, .zf => .ok (.sets .zfOnly)
  | .classical, .zfc => .ok (.sets .zfc)
  | _, _ => .error "the ZF and ZFC backends require classical logic"

private def parseBackend (logic theory : Option Name) : Except String Backend := do
  let m ← match logic with
    | some `minimal => pure ND.Logic.minimal
    | some `intuitionistic => pure ND.Logic.intuitionistic
    | some `classical | none => pure ND.Logic.classical
    | _ => throw "expected minimal, intuitionistic, classical or izf"
  let t ← match theory with
    | some `none => pure Theory.none
    | some `zf => pure Theory.zf
    | some `zfc => pure Theory.zfc
    | none => pure (if logic.isSome then Theory.none else Theory.zf)
    | _ => throw "expected none, zf or zfc"
  selectBackend m t

private def certifyLogic (name : Name) (m : ND.Logic) (paths : Option (String × String)) :
    CommandElabM Unit := do
  let (p, d) ← match snapshot (← getEnv) name >>= fun s => Propositional.lower s with
    | .error e => throwError "{toString e}"
    | .ok r => pure r
  match ND.check m p d with
  | .error e => throwError "{e}"
  | .ok _ => pure ()
  if let some (cert, stmt) := paths then
    let doc := ND.document m p d
    IO.FS.writeFile cert (doc.compress ++ "\n")
    IO.FS.writeFile stmt ((toJson p).compress ++ "\n")
  logInfo m!"{name} accepted under {(toJson m).compress} without set axioms"

syntax (name := zfcCertify) "#zfc_certify " ident (" using " ident)? (" with " ident)?
  (" to " str str)? : command

elab_rules : command
  | `(#zfc_certify $id:ident $[using $logic:ident]? $[with $theory:ident]? $[to $file:str $expected:str]?) => do
    if let some target := logic then
      if target.getId == `izf then
        return ← elabCommand (← `(#certify $id using $target $[with $theory]? $[to $file $expected]?))
    let backend ← match parseBackend (logic.map (·.getId)) (theory.map (·.getId)) with
      | .error e => throwErrorAt id "{e}"
      | .ok b => pure b
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let paths := file.bind fun f => expected.map fun s => (f.getString, s.getString)
    if let some (cert, stmt) := paths then
      if cert == stmt then throwError "expected two distinct paths"
    let policy ← match backend with
      | .logic m => return ← certifyLogic name m paths
      | .sets policy => pure policy
    let t₀ ← IO.monoMsNow
    let result ← liftTermElabM (lower name)
    let (snap, candidate) ← match result with
      | .error e => throwErrorAt id "{toString e}"
      | .ok r => pure r
    let out ← match certifySource snap name candidate.statement candidate.proof (policy := policy) with
      | .error e => throwErrorAt id "{(e.take 1500).toString}"
      | .ok o => pure o
    let ms := (← IO.monoMsNow) - t₀
    if let some (cert, stmt) := paths then
      let .ok src := readStatement snap | throwError "cannot re-read source statement"
      let p := closeAllParams src.env [] [] src.conclusion
      Cli.writeFile cert out.statement out.cert policy
      IO.FS.writeFile stmt ((p.write "") ++ "\n")
    let label := if policy == .zfOnly then "zfOnly" else "zfc"
    logInfo m!"{name} accepted under {label}, steps={out.cert.size} formula_nodes={Cli.nodes out.cert} statement_nodes={out.statement.size} time_ms={ms}"

/-- Explicitly certify the negative translation of a named proposition.
The three outputs are certificate, translated statement and original statement. -/
syntax (name := zfcNegative) "#zfc_negative " ident (" to " str str str)? : command

elab_rules : command
  | `(#zfc_negative $id:ident $[to $cert:str $stmt:str $src:str]?) => do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let (p, d) ← match snapshot (← getEnv) name >>= fun s => Propositional.lower s with
      | .error e => throwErrorAt id "{toString e}"
      | .ok r => pure r
    let result ← match ND.Negative.translate [] p d with
      | .error e => throwErrorAt id "{e}"
      | .ok proof => pure proof
    if let (some c, some t, some s) := (cert, stmt, src) then
      let paths := [c.getString, t.getString, s.getString]
      unless paths.eraseDups.length == 3 do throwError "expected three distinct paths"
      IO.FS.writeFile c.getString ((ND.Negative.document p result).compress ++ "\n")
      IO.FS.writeFile t.getString ((toJson (ND.negative p)).compress ++ "\n")
      IO.FS.writeFile s.getString ((toJson p).compress ++ "\n")
    logInfo m!"{name} negative translation accepted in minimal and intuitionistic logic"

end Lean2ZFC.Source
