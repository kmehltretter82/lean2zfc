import Lean
import Lean2ZFCTests.Combinators
import Lean2ZFCTests.PureZFC

open Lean2ZFC.PureZFC
open Lean2ZFC.PureZFC.Tests

namespace Golden

def writeRaw (out : System.FilePath) (name : String) (policy : ChoicePolicy)
    (stmt : Formula) (cert : ZFCCert) : IO Unit := do
  if !checkZFC policy cert stmt then
    throw (IO.userError s!"Lean rejected golden certificate {name}")
  let path := out.join (name ++ ".json")
  IO.FS.writeFile path (certToJson policy stmt cert).compress
  IO.println s!"{path}: {cert.size} steps"

def writeBuild (out : System.FilePath) (name : String) (policy : ChoicePolicy)
    (stmt : Formula) (build : Builder Proof) : IO Unit := do
  match build.run #[] with
  | .error error => throw (IO.userError s!"builder failed for {name}: {error}")
  | .ok (p, cert) =>
    if p.seq != ⟨0, [], stmt⟩ then
      throw (IO.userError s!"root mismatch for {name}")
    writeRaw out name policy stmt cert

def mk (rule : Rule) (depth : Nat) (hyps : List Formula) (concl : Formula) : CertStep :=
  ⟨rule, ⟨depth, hyps, concl⟩⟩

def writeAxiom (out : System.FilePath) (policy : ChoicePolicy) (a : ZFAxiom) : IO Unit := do
  writeRaw out s!"axiom-{a.name}" policy a.formula #[mk (.ax a) 0 [] a.formula]

def main (args : List String) : IO Unit := do
  let out : System.FilePath := args.headD "artifacts"
  IO.FS.createDirAll out
  writeRaw out "existsSelf" .zfOnly existsSelf existsSelfCert
  writeBuild out "generalization" .zfOnly (.all (.eq 0 0)) (do
    let refl ← Builder.eqRefl 1 0
    Builder.allIntro refl 0 [])
  for a in zfAxioms do
    writeAxiom out .zfOnly a
  writeAxiom out .zfc .choice
  writeBuild out "infinityEmptyConsequence" .zfOnly
    (.ex (.ex (.conj (.mem 0 1) (.all (.neg (.mem 0 1)))))) Builder.infinityEmptyConsequence
  writeBuild out "infinitySuccessorConsequence" .zfOnly
    (.ex (.all (.imp (.mem 0 1)
      (.ex (.conj (.mem 0 2) (.all (.biimp (.mem 0 1) (.disj (.mem 0 2) (.eq 0 2)))))))))
    Builder.infinitySuccessorConsequence
  writeBuild out "empty" .zfOnly emptyUniqueStmt Builder.emptyUnique
  writeBuild out "pairing" .zfOnly pairingUniqueStmt Builder.pairingUnique
  writeBuild out "union" .zfOnly unionUniqueStmt Builder.unionUnique
  writeBuild out "powerset" .zfOnly powersetUniqueStmt Builder.powersetUnique
  writeBuild out "unit" .zfOnly unitUniqueStmt Builder.unitUnique
  writeBuild out "bool" .zfOnly boolUniqueStmt Builder.boolUnique
  writeBuild out "kuratowski" .zfOnly kuratowskiUniqueStmt Builder.kuratowskiUnique
  writeBuild out "product" .zfOnly productUniqueStmt Builder.productUniqueClosed
  writeBuild out "graph" .zfOnly graphUniqueStmt (Builder.graphUnique (.neg .bot))
  writeBuild out "fn" .zfOnly fnUniqueStmt Builder.fnUnique
  writeBuild out "emptyFnCharacterization" .zfOnly emptyFnCharacterizationStmt
    Builder.emptyFnCharacterization
  writeBuild out "emptyFnUnique" .zfOnly emptyFnUniqueStmt Builder.emptyFnUniqueClosed

end Golden

def main (args : List String) : IO Unit :=
  Golden.main args
