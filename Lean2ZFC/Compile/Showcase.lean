import Lean2ZFC.ZLeanCore.Check

/-!
# Showcase theorems as hand-written `ZLeanCore` derivations

The v0 targets of `docs/ROADMAP.md` and the `Nat` theorems of Milestone 6a.
-/

namespace Lean2ZFC.ZLeanCore.Showcase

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

/-! ### Milestone 6a: `Nat` -/

/-- `fun _ ih => succ ih` -/
def addStep : CoreTm := .lam .nat (.lam .nat (.succ (.var 0)))
/-- `Nat.add m n`, by recursion on `n`; here `m` is variable 1 and `n` variable 0. -/
def addBody : CoreTm := .natRec .nat (.var 1) addStep (.var 0)
def add (m n : CoreTm) : CoreTm := .app (.app (.const "Nat.add") m) n

/-- `m + n ≡ natRec m step n` -/
def addUnfold (m n : CoreTm) : TermConv :=
  cTrans
    (cCongApp (cTrans (cCongApp (cDelta "Nat.add") (cRefl m)) (cBeta .nat (.lam .nat addBody) m))
      (cRefl n))
    (cBeta .nat (.natRec .nat m.shift addStep (.var 0)) n)

/-- `m + 0 ≡ m` -/
def addZero (m : CoreTm) : TermConv := cTrans (addUnfold m .zero) (cIotaZero .nat m addStep)

/-- `m + succ n ≡ succ (m + n)` -/
def addSucc (m n : CoreTm) : TermConv :=
  let r : CoreTm := .natRec .nat m addStep n
  cTrans (cTrans (cTrans (addUnfold m (.succ n)) (cIotaSucc .nat m addStep n))
    (cTrans (cCongApp (cBeta .nat (.lam .nat (.succ (.var 0))) n) (cRefl r))
      (cBeta .nat (.succ (.var 0)) r)))
    (cCongSucc (cSymm (addUnfold m n)))

def addZeroStmt : CoreProp := .all .nat (.eq .nat (add (.var 0) .zero) (.var 0))
def addZeroProof : CoreDeriv :=
  .forallIntro .nat (.conv (fcCongEq .nat (cSymm (addZero (.var 0))) (cRefl (.var 0)))
    (.eqRefl .nat (.var 0)))

def addSuccStmt : CoreProp := .all .nat (.all .nat
  (.eq .nat (add (.var 1) (.succ (.var 0))) (.succ (add (.var 1) (.var 0)))))
def addSuccProof : CoreDeriv :=
  let rhs : CoreTm := .succ (add (.var 1) (.var 0))
  .forallIntro .nat (.forallIntro .nat
    (.conv (fcCongEq .nat (cSymm (addSucc (.var 1) (.var 0))) (cRefl rhs)) (.eqRefl .nat rhs)))

/-- `∀ n, 0 + n = n` -/
def zeroAddStmt : CoreProp := .all .nat (.eq .nat (add .zero (.var 0)) (.var 0))
def zeroAddProof : CoreDeriv :=
  let lhs := add .zero (.var 0)
  .forallIntro .nat (.natInd (.eq .nat (add .zero (.var 0)) (.var 0))
    (.conv (fcCongEq .nat (cSymm (addZero .zero)) (cRefl .zero)) (.eqRefl .nat .zero))
    (.forallIntro .nat (.impIntro (.eq .nat lhs (.var 0))
      (.conv (fcCongEq .nat (cSymm (addSucc .zero (.var 0))) (cRefl (.succ (.var 0))))
        -- `succ (0 + n) = succ n` by rewriting with the induction hypothesis
        (.eqSubst .nat lhs (.var 0) (.eq .nat (.succ lhs.shift) (.succ (.var 0)))
          (.hyp 0) (.eqRefl .nat (.succ lhs))))))
    (.var 0))

def showcaseEnv : CoreEnv := [
  .const { name := "myNot", ty := .fn .bool .bool, body := .lam .bool myNotBody },
  .thm { name := "myNot_myNot", stmt := myNotStmt, proof := myNotProof },
  .thm { name := "empty_fn_ext", stmt := emptyFnExtStmt, proof := emptyFnExtProof },
  .const { name := "Nat.add", ty := .fn .nat (.fn .nat .nat), body := .lam .nat (.lam .nat addBody) },
  .thm { name := "add_zero", stmt := addZeroStmt, proof := addZeroProof },
  .thm { name := "add_succ", stmt := addSuccStmt, proof := addSuccProof },
  .thm { name := "zero_add", stmt := zeroAddStmt, proof := zeroAddProof } ]

end Lean2ZFC.ZLeanCore.Showcase
