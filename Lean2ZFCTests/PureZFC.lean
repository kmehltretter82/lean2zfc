import Lean2ZFC.PureZFC.Dag

/-!
# Milestone 1 unit tests for `checkZFC`

Test both kernel reduction and compiled evaluation.
Covers the mandatory negative suite items 1–3 (escaped hypotheses, invalid schema side
conditions, Choice under `.zfOnly`) plus structural rejections.
-/

namespace Lean2ZFC.PureZFC.Tests

open Formula

example : Formula.eq 0 1 = Formula.eq 0 1 := by decide
example : Formula.mem 0 1 ≠ Formula.eq 0 1 := by decide +kernel

private def reflCert : ZFCCert :=
  #[⟨.eqRefl, ⟨1, [], .eq 0 0⟩⟩, ⟨.allIntro 0, ⟨0, [], .all (.eq 0 0)⟩⟩]

example : checkZFC .zfOnly reflCert (.all (.eq 0 0)) = true := rfl
#guard checkZFC .zfOnly reflCert (.all (.eq 0 0))

-- Check transport limits separately from proof validity, without
-- allocating the expanded tree. The shared subtrees double at each step.
private def wide := Nat.repeat (fun p => Formula.imp p p) 21 .bot
#guard (Dag.encode .zfOnly (.all wide) #[]).isOk
#guard !(Dag.encode .zfOnly (.all (.all wide)) #[]).isOk
#guard (Dag.encode .zfOnly (Nat.repeat Formula.all 511 .bot) #[]).isOk
#guard !(Dag.encode .zfOnly (Nat.repeat Formula.all 512 .bot) #[]).isOk

def diag? (p : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) : Option CheckError :=
  match checkZFCDiag p cert stmt with
  | .ok _ => none
  | .error e => some e

def mk (rule : Rule) (depth : Nat) (hyps : List Formula) (concl : Formula) : CertStep :=
  { rule, seq := { depth, hyps, concl } }

/-! ### Positive: every axiom is a one-step certificate of its own sentence -/

def zfAxioms : List ZFAxiom :=
  [.ext, .emptySet, .pairing, .union, .powerset, .infinity, .regularity,
   .separation (.mem 0 2), .replacement (.eq 0 1)]

#guard zfAxioms.all fun a =>
  a.formula.wfAt 0 && checkZFC .zfOnly #[mk (.ax a) 0 [] a.formula] a.formula

#guard checkZFC .zfc #[mk (.ax .choice) 0 [] ZFAxiom.choiceF] ZFAxiom.choiceF

/-- `∃ x, x = x`, derived from logic alone (uses `liftDepth`/`dropDepth`). -/
def H : Formula := .all (neg (.eq 0 0))
def existsSelf : Formula := ex (.eq 0 0)
def existsSelfCert : ZFCCert := #[
  mk .hyp 0 [H] H,
  mk (.liftDepth 0) 1 [H] H,
  mk (.allElim 1 0) 1 [H] (neg (.eq 0 0)),
  mk .eqRefl 1 [] (.eq 0 0),
  mk (.weaken 3) 1 [H] (.eq 0 0),
  mk (.mp 2 4) 1 [H] .bot,
  mk (.dropDepth 5) 0 [H] .bot,
  mk (.impIntro 6 H) 0 [] existsSelf ]

#guard checkZFC .zfOnly existsSelfCert existsSelf
#guard checkZFC .zfc existsSelfCert existsSelf

/-! ### Negative suite 1: escaped hypotheses / invalid generalization -/

-- `x_0 = x_0 ⊢ x_0 = x_0` at depth 1; generalizing while the hypothesis is still active.
def escapedCert : ZFCCert := #[
  mk .hyp 1 [.eq 0 0] (.eq 0 0),
  mk (.allIntro 0) 0 [] (.all (.eq 0 0)) ]
#guard diag? .zfOnly escapedCert (.all (.eq 0 0)) == some (.escapedHypothesis 1)
#guard diag? .zfc escapedCert (.all (.eq 0 0)) == some (.escapedHypothesis 1)

-- An undischarged hypothesis reaching the root.
#guard diag? .zfOnly #[mk .hyp 0 [.bot] .bot] .bot == some .rootMismatch
-- Open statement at the root.
#guard diag? .zfOnly #[mk .eqRefl 1 [] (.eq 0 0)] (.eq 0 0) == some .statementNotClosed
-- Dropping a depth that is actually used makes the sequent ill-formed.
#guard diag? .zfOnly
  #[mk .eqRefl 1 [] (.eq 0 0), mk (.dropDepth 0) 0 [] (.eq 0 0)] .bot
    == some (.illFormedSequent 1)

/-! ### Negative suite 2: invalid schema side conditions -/

-- Separation: `B` (index 1) occurs free in `φ = z ∈ B`.
#guard diag? .zfOnly #[mk (.ax (.separation (.mem 0 1))) 0 [] (ZFAxiom.separationF (.mem 0 1))]
  (ZFAxiom.separationF (.mem 0 1)) == some (.schemaSideCondition 0)
-- Replacement: `B` (index 3) occurs free in `ψ = x ∈ B`.
#guard diag? .zfOnly #[mk (.ax (.replacement (.mem 0 3))) 0 [] (ZFAxiom.replacementF (.mem 0 3))]
  (ZFAxiom.replacementF (.mem 0 3)) == some (.schemaSideCondition 0)
-- A parameter (index 3 = x_0 under the three binders) is fine at depth 1 ...
#guard (checkStep .zfOnly #[] 0
  (mk (.ax (.separation (.mem 0 3))) 1 [] (ZFAxiom.separationF (.mem 0 3)))).toOption.isSome
-- ... but out of scope at depth 0: the sequent is ill-formed.
#guard (checkStep .zfOnly #[] 0
  (mk (.ax (.separation (.mem 0 3))) 0 [] (ZFAxiom.separationF (.mem 0 3)))).toOption.isNone
-- Side condition is also checked independently of well-formedness.
#guard !(ZFAxiom.sideOK 0 (.separation (.mem 0 3)))
-- Wrong conclusion for the claimed axiom.
#guard diag? .zfOnly #[mk (.ax .ext) 0 [] ZFAxiom.emptyF] ZFAxiom.emptyF
  == some (.ruleMismatch 0 "axiom")

/-! ### Negative suite 3: Choice under `.zfOnly` -/

#guard diag? .zfOnly #[mk (.ax .choice) 0 [] ZFAxiom.choiceF] ZFAxiom.choiceF
  == some (.choiceForbidden 0)

/-! ### Structural rejections -/

#guard diag? .zfOnly #[] .bot == some .emptyCertificate
-- forward / self reference
#guard diag? .zfOnly #[mk (.mp 0 1) 0 [] .bot] .bot == some (.badPremise 0 0)
-- valid certificate, wrong statement
#guard diag? .zfOnly existsSelfCert (.all (.eq 0 0)) == some .rootMismatch
-- Tampered step in the middle of an otherwise valid certificate.
#guard diag? .zfOnly (existsSelfCert.set! 2 (mk (.allElim 1 0) 1 [H] .bot)) existsSelf
  == some (.ruleMismatch 2 "allElim")

/-! ### JSON sanity -/

#guard (certToJson .zfOnly existsSelf existsSelfCert).compress.length > 0
#guard (Lean.Json.parse
    "{\"k\":\"imp\",\"l\":{\"k\":\"mem\",\"i\":0,\"j\":1},\"r\":{\"k\":\"bot\"}}").toOption
  == some (Formula.toJson (.imp (.mem 0 1) .bot))

end Lean2ZFC.PureZFC.Tests
