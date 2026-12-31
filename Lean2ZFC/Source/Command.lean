import Lean2ZFC.Source.Correspondence
import Lean2ZFC.Source.Lower
import Lean2ZFC.Cli

/-!
# Certifying named Lean theorems under the ZF-only policy

    #zfc_certify Nat.zero_add
    #zfc_certify Nat.zero_add to "proof.cert.json" "expected.json"

Both paths are optional as a pair. The second file comes from the source reading,
independently of the compiler output and the certificate's own statement.
-/

namespace Lean2ZFC.Source
open Lean Elab Command ZLeanCore

syntax (name := zfcCertify) "#zfc_certify " ident (" to " str str)? : command

elab_rules : command
  | `(#zfc_certify $id:ident $[to $file:str $expected:str]?) => do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    let t₀ ← IO.monoMsNow
    let result ← liftTermElabM (lower name)
    let (snap, candidate) ← match result with
      | .error e => throwErrorAt id "{toString e}"
      | .ok r => pure r
    let out ← match certifySource snap name candidate.statement candidate.proof with
      | .error e => throwErrorAt id "{(e.take 1500).toString}"
      | .ok o => pure o
    let ms := (← IO.monoMsNow) - t₀
    if let (some cert, some stmt) := (file, expected) then
      if cert.getString == stmt.getString then throwError "expected two distinct paths"
      let .ok src := readStatement snap | throwError "cannot re-read source statement"
      let p := closeAllParams src.env [] [] src.conclusion
      Cli.writeFile cert.getString out.statement out.cert
      IO.FS.writeFile stmt.getString ((p.write "") ++ "\n")
    logInfo m!"{name} accepted under zfOnly, steps={out.cert.size} formula_nodes={Cli.nodes out.cert} statement_nodes={out.statement.size} time_ms={ms}"

end Lean2ZFC.Source
