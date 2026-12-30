import Lean2ZFC.PureZFC.Builder

namespace Lean2ZFC.PureZFC.Tests

open Formula
open Builder

def accepts (policy : ChoicePolicy) (stmt : Formula) (build : Builder Proof) : Bool :=
  match build.run #[] with
  | .ok (p, cert) => p.seq == ⟨0, [], stmt⟩ && checkZFC policy cert stmt
  | .error _ => false

def symmetryStmt : Formula :=
  .all (.all (.imp (.eq 0 1) (.eq 1 0)))

def symmetryBuild : Builder Proof := do
  let h ← hyp 2 (.eq 0 1)
  let s ← symm h
  let i ← impIntro s (.eq 0 1)
  let a₁ ← allIntro i 1 []
  allIntro a₁ 0 []

#guard accepts .zfOnly symmetryStmt symmetryBuild

def conjunctionStmt : Formula :=
  .all (.imp (.eq 0 0) (.conj (.eq 0 0) (.eq 0 0)))

def conjunctionBuild : Builder Proof := do
  let h ← hyp 1 (.eq 0 0)
  let c ← andIntro h h
  let i ← impIntro c (.eq 0 0)
  allIntro i 0 []

#guard accepts .zfOnly conjunctionStmt conjunctionBuild

def disjunctionStmt : Formula :=
  .all (.imp (.eq 0 0) (.disj (.eq 0 0) (.neg (.eq 0 0))))

def disjunctionBuild : Builder Proof := do
  let h ← hyp 1 (.eq 0 0)
  let d ← orIntroL h (.neg (.eq 0 0))
  let i ← impIntro d (.eq 0 0)
  allIntro i 0 []

#guard accepts .zfOnly disjunctionStmt disjunctionBuild

def existsStmt : Formula := .ex (.eq 0 0)

def existsBuild : Builder Proof := do
  let refl ← eqRefl 1 0
  let ex ← exIntro refl (.eq 0 0) 0
  dropDepth ex ⟨0, [], existsStmt⟩

#guard accepts .zfOnly existsStmt existsBuild

end Lean2ZFC.PureZFC.Tests
