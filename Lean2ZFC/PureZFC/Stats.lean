import Lean2ZFC.PureZFC.Json
import Lean2ZFC.PureZFC.Builder

namespace Lean2ZFC.PureZFC

def formulaSize : Formula → Nat
  | .mem _ _ => 1
  | .eq _ _ => 1
  | .bot => 1
  | .imp φ ψ => 1 + formulaSize φ + formulaSize ψ
  | .all φ => 1 + formulaSize φ

structure CertificateStats where
  steps : Nat
  statementNodes : Nat
  statementJsonBytes : Nat
  maxStepNodes : Nat
  certificateJsonBytes : Nat
  deriving Repr

def certificateStats (policy : ChoicePolicy) (stmt : Formula) (build : Builder Proof) :
    Except String CertificateStats := do
  let (p, cert) ← build.run #[]
  if p.seq != ⟨0, [], stmt⟩ then
    throw "root sequent mismatch"
  let maxStepNodes := cert.foldl (fun m st =>
    max m (max (formulaSize st.seq.concl) (st.seq.hyps.foldl (fun n φ => max n (formulaSize φ)) 0))) 0
  pure {
    steps := cert.size
    statementNodes := formulaSize stmt
    statementJsonBytes := (Formula.toJson stmt).compress.length
    maxStepNodes := maxStepNodes
    certificateJsonBytes := (certToJson policy stmt cert).compress.length
  }

end Lean2ZFC.PureZFC
