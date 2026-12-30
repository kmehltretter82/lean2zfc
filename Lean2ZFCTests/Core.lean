import Lean2ZFC.ZLeanCore.Check

/-!
# Milestone 1 tests for the `ZLeanCore` v0 checker

The two frozen v0 showcase theorems (`myNot_myNot`, `empty_fn_ext`) written out as explicit
`ZLeanCore` derivations, plus ill-typed rejections.
-/

namespace Lean2ZFC.ZLeanCore.Tests

open CoreTm TermConv PropConv CoreDeriv

/-- `def myNot (b : Bool) : Bool := match b with | false => true | true => false`
lowered to a `boolIf`. -/
def myNotBody : CoreTm := .boolIf .bool .btrue .bfalse (.var 0)
def cNot : CoreTm := .const "myNot"

def notFalseConv : TermConv :=   -- myNot false ≡ true
  cTrans (cTrans (cCongApp (cDelta "myNot") (cRefl .bfalse)) (cBeta .bool myNotBody .bfalse))
    (cIotaFalse .bool .btrue .bfalse)
def notTrueConv : TermConv :=    -- myNot true ≡ false
  cTrans (cTrans (cCongApp (cDelta "myNot") (cRefl .btrue)) (cBeta .bool myNotBody .btrue))
    (cIotaTrue .bool .btrue .bfalse)

def nn (t : CoreTm) : CoreTm := .app cNot (.app cNot t)

def nnFalseConv : TermConv :=    -- myNot (myNot false) ≡ false
  cTrans (cCongApp (cRefl cNot) notFalseConv) notTrueConv
def nnTrueConv : TermConv :=     -- myNot (myNot true) ≡ true
  cTrans (cCongApp (cRefl cNot) notTrueConv) notFalseConv

def myNotStmt : CoreProp := .all .bool (.eq .bool (nn (.var 0)) (.var 0))

def myNotProof : CoreDeriv :=
  .forallIntro .bool
    (.boolInd (.eq .bool (nn (.var 0)) (.var 0))
      (.conv (fcCongEq .bool (cSymm nnFalseConv) (cRefl .bfalse)) (.eqRefl .bool .bfalse))
      (.conv (fcCongEq .bool (cSymm nnTrueConv) (cRefl .btrue)) (.eqRefl .bool .btrue))
      (.var 0))

def emptyFn : CoreTy := .fn .empty .bool

def emptyFnExtStmt : CoreProp :=
  .all emptyFn (.all emptyFn (.eq emptyFn (.var 1) (.var 0)))

def emptyFnExtProof : CoreDeriv :=
  .forallIntro emptyFn (.forallIntro emptyFn
    (.funext .empty .bool (.var 1) (.var 0)
      (.forallIntro .empty
        (.emptyInd (.eq .bool (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))) (.var 0)))))

def showcaseEnv : CoreEnv := [
  .const { name := "myNot", ty := .fn .bool .bool, body := .lam .bool myNotBody },
  .thm { name := "myNot_myNot", stmt := myNotStmt, proof := myNotProof },
  .thm { name := "empty_fn_ext", stmt := emptyFnExtStmt, proof := emptyFnExtProof } ]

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

end Lean2ZFC.ZLeanCore.Tests
