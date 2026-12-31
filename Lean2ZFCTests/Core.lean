import Lean2ZFC.Compile.Showcase

/-!
# Milestone 1 tests for the `ZLeanCore` v0 checker

The two frozen v0 showcase theorems (`myNot_myNot`, `empty_fn_ext`) written out as explicit
`ZLeanCore` derivations, plus ill-typed rejections.
-/

namespace Lean2ZFC.ZLeanCore.Tests

open CoreTm TermConv PropConv CoreDeriv Showcase

#guard checkCoreEnv showcaseEnv

/-! ### Rejections -/

-- Ill-typed application.
#guard inferTm [] [] (.app .unit .unit) == none
-- `boolIf` branches of the wrong type.
#guard inferTm [] [] (.boolIf .bool .unit .bfalse .btrue) == none
-- Wrong statement for a valid proof.
#guard !checkCoreEnv [
  .const { name := "myNot", ty := .fn .bool .bool, body := .lam .bool myNotBody },
  .thm { name := "bad", stmt := .all .bool (.eq .bool (.app cNot (.var 0)) (.var 0)),
         proof := myNotProof } ]
-- Wrong declared type for a constant.
#guard !checkCoreEnv [.const { name := "c", ty := .unit, body := .btrue }]
-- Forward / self reference is rejected (declaration order matters).
#guard !checkCoreEnv [
  .thm { name := "t", stmt := .top, proof := .thmRef "t" }]
-- Duplicate names.
#guard !checkCoreEnv [
  .const { name := "c", ty := .bool, body := .btrue },
  .const { name := "c", ty := .bool, body := .bfalse }]
-- Conversion evidence must match the actual terms.
#guard inferConv showcaseEnv [] (cBeta .bool myNotBody .bfalse) ==
  some (.app (.lam .bool myNotBody) .bfalse, .boolIf .bool .btrue .bfalse .bfalse, .bool)
#guard inferConv showcaseEnv [] (cDelta "nope") == none
-- `existsElim` must not let the witness escape into the conclusion.
#guard inferDeriv [] [] [] (.existsElim
    (.existsIntro .bool (.eq .bool (.var 0) (.var 0)) .bfalse (.eqRefl .bool .bfalse))
    (.forallIntro .bool (.impIntro (.eq .bool (.var 0) (.var 0))
      (.eqRefl .bool (.var 0))))) == none
-- Empty-domain graph extensionality needs the empty-elimination premise, not just any proof.
#guard inferDeriv showcaseEnv [] [] (.funext .empty .bool .unit .unit .trueIntro) == none
-- `emptyInd` needs a term of type `Empty`.
#guard inferDeriv [] [] [] (.emptyInd .bot .bfalse) == none
-- Hypotheses must be well-formed in `Γ`, even when the derivation does not use them.
#guard !checkCore [] [] [.eq .bool (.var 5) (.var 5)] .trueIntro .top   -- out-of-scope variable
#guard !checkCore [] [] [.eq .bool .unit .unit] .trueIntro .top         -- ill-typed equation
#guard !checkCore [] [] [.top, .eq .bool .unit .unit] .trueIntro .top   -- not only the first one
-- The same kind of hypothesis is accepted once its variable is in scope.
#guard checkCore [] [.bool] [.eq .bool (.var 0) (.var 0)] (.hyp 0) (.eq .bool (.var 0) (.var 0))

/-! ### `Nat` -/

#guard inferTm [] [] (.succ .btrue) == none
#guard inferTm [] [] (.natRec .bool .zero (.lam .nat (.lam .bool (.var 0))) .zero) == none   -- base case
#guard inferTm [] [] (.natRec .nat .zero (.lam .nat (.succ (.var 0))) .zero) == none         -- step
#guard inferTm [] [] (.natRec .nat .zero addStep .btrue) == none                             -- argument
#guard inferConv [] [] (.cIotaSucc .nat .zero addStep .zero) ==
  some (.natRec .nat .zero addStep (.succ .zero),
    .app (.app addStep .zero) (.natRec .nat .zero addStep .zero), .nat)
#guard inferConv [] [] (.cIotaSucc .nat .zero addStep .btrue) == none
-- induction needs a base case and a step for the same proposition
def eq0 : CoreProp := .eq .nat (.var 0) .zero
#guard inferDeriv [] [.nat] [] (.natInd eq0 (.eqRefl .nat .zero) (.hyp 0) (.var 0)) == none
#guard inferDeriv [] [.nat] [.all .nat (.imp eq0 eq0)]
  (.natInd eq0 (.eqRefl .nat .zero) (.hyp 0) (.var 0)) == none
#guard inferDeriv [] [.nat] [.all .nat (.imp eq0 (.eq .nat (.succ (.var 0)) .zero))]
  (.natInd eq0 (.eqRefl .nat .zero) (.hyp 0) (.var 0)) == some eq0
#guard inferDeriv [] [.nat] [.all .nat (.imp eq0 (.eq .nat (.succ (.var 0)) .zero))]
  (.natInd eq0 .trueIntro (.hyp 0) (.var 0)) == none
#guard inferDeriv [] [.bool] [.all .nat (.imp eq0 (.eq .nat (.succ (.var 0)) .zero))]
  (.natInd eq0 (.eqRefl .nat .zero) (.hyp 0) (.var 0)) == none

end Lean2ZFC.ZLeanCore.Tests
