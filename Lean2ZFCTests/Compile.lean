import Lean2ZFC.Compile.Compile
import Lean2ZFC.Compile.Showcase

/-!
# Compiler tests

Every derivation rule and every conversion rule of `ZLeanCore` is compiled at least once, and the
result is checked by `checkZFC` against the independently computed statement (`certify`).
-/

namespace Lean2ZFC.ZLeanCore.CompileTests

open PureZFC CoreTm TermConv PropConv CoreDeriv Showcase

/-- Infer what `d` proves in `Γ; Ξ` and certify exactly that; returns the reason for a failure. -/
def run (Γ : List CoreTy) (Ξ : List CoreProp) (d : CoreDeriv) : Option String :=
  match inferDeriv showcaseEnv Γ Ξ d with
  | none => some "ill-typed test"
  | some φ =>
    match certify .zfOnly showcaseEnv Γ Ξ d φ with
    | .ok _ => none
    | .error e => some (e.take 600).toString

def ok (Γ : List CoreTy) (Ξ : List CoreProp) (d : CoreDeriv) : Bool := run Γ Ξ d == none

def b0 : CoreProp := .eq .bool (.var 0) .bfalse
def b1 : CoreProp := .eq .bool (.var 0) .btrue
def bb : CoreTy := .fn .bool .bool

/-! ### Showcases -/

#guard ["myNot_myNot", "empty_fn_ext"].all fun n =>
  match showcaseEnv.findThm n with
  | some t => (certify .zfOnly showcaseEnv [] [] (.thmRef n) t.stmt).toOption.isSome
  | none => false

/-! ### Propositional rules, with open contexts -/

#guard ok [.bool] [b0] (.hyp 0)
#guard ok [] [] .trueIntro
#guard ok [.bool] [.bot] (.falseElim b0 (.hyp 0))
#guard ok [.bool] [.and b0 b1] (.andIntro (.andElimR (.hyp 0)) (.andElimL (.hyp 0)))
#guard ok [.bool] [.or b0 b1]
  (.orElim (.hyp 0) (.impIntro b0 (.orIntroR b1 (.hyp 0))) (.impIntro b1 (.orIntroL b0 (.hyp 0))))
#guard ok [.bool] [b1, b0] (.impElim (.impIntro b0 (.hyp 1)) (.hyp 1))
#guard ok [.bool] [.imp b0 b1, .imp b1 b0] (.iffIntro (.hyp 0) (.hyp 1))
#guard ok [.bool] [.iff b0 b1, b0] (.iffElimL (.hyp 0) (.hyp 1))
#guard ok [.bool] [.iff b0 b1, b1] (.iffElimR (.hyp 0) (.hyp 1))
#guard ok [.bool] [.not b0] (.notIntro b0 (.notElim (.hyp 1) (.hyp 0)))
#guard ok [.bool] [] (.em b0)
-- several variables and hypotheses at once
#guard ok [.bool, .unit, bb] [.eq .bool (.app (.var 2) (.var 0)) .btrue, .eq .unit (.var 1) .unit]
  (.andIntro (.hyp 1) (.hyp 0))

/-! ### Quantifiers -/

#guard ok [.bool] [.all .bool (.or b0 b1)] (.forallElim (.hyp 0) (.app cNot (.var 0)))
#guard ok [.bool] [] (.existsIntro .bool (.eq .bool (.var 0) (.var 1)) (.var 0) (.eqRefl .bool (.var 0)))
#guard ok [] [] (.existsIntro bb (.eq .bool (.app (.var 0) .bfalse) .btrue) cNot
  (.conv (.fcCongEq .bool (.cSymm notFalseConv) (.cRefl .btrue)) (.eqRefl .bool .btrue)))
-- `∃ x, x = true ∧ y = y` gives `y = y` without the witness
#guard ok [.bool] [.ex .bool (.and b1 (.eq .bool (.var 1) (.var 1)))]
  (.existsElim (.hyp 0) (.forallIntro .bool (.impIntro (.and b1 (.eq .bool (.var 1) (.var 1)))
    (.andElimR (.hyp 0)))))
#guard ok [] [] (.forallIntro .bool (.forallIntro bb (.eqRefl .bool (.app (.var 0) (.var 1)))))

/-! ### Data -/

#guard ok [.empty] [] (.emptyInd (.eq .bool .btrue .bfalse) (.var 0))
#guard ok [.empty] [] (.eqRefl .bool (.emptyElim .bool (.var 0)))
#guard ok [] [] (.eqRefl .unit .unit)
#guard ok [.bool] [] (.boolInd (.or b0 b1) (.orIntroL (.eq .bool .bfalse .btrue) (.eqRefl .bool .bfalse))
  (.orIntroR (.eq .bool .btrue .bfalse) (.eqRefl .bool .btrue)) (.var 0))
#guard ok [.bool, .bool] [.eq .bool (.var 0) (.var 1), .eq .bool (.app cNot (.var 0)) .btrue]
  (.eqSubst .bool (.var 0) (.var 1) (.eq .bool (.app cNot (.var 0)) .btrue) (.hyp 0) (.hyp 1))
-- replacing under a quantifier and in a negative position
#guard ok [.bool, .bool] [.eq .bool (.var 0) (.var 1),
    .all .bool (.imp (.eq .bool (.var 0) (.var 1)) (.eq .bool (.var 1) (.var 0)))]
  (.eqSubst .bool (.var 0) (.var 1)
    (.all .bool (.imp (.eq .bool (.var 0) (.var 1)) (.eq .bool (.var 1) (.var 0)))) (.hyp 0) (.hyp 1))
-- functions of functions
#guard ok [] [] (.eqRefl (.fn bb .bool) (.lam bb (.app (.var 0) .btrue)))
#guard ok [bb, bb] [.all .bool (.eq .bool (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0)))]
  (.funext .bool .bool (.var 0) (.var 1) (.hyp 0))
#guard ok [] [] (.funext .empty .bool (.lam .empty .btrue) (.lam .empty .bfalse)
  (.forallIntro .empty (.emptyInd (.eq .bool (.app (.lam .empty .btrue) (.var 0))
    (.app (.lam .empty .bfalse) (.var 0))) (.var 0))))

/-! ### Conversions -/

/-- `t₁ ≡ t₂` used on `t₁ = t₁`, once in each direction. -/
def conv (Γ : List CoreTy) (κ : TermConv) : Bool :=
  match inferConv showcaseEnv Γ κ with
  | none => false
  | some (t, u, A) =>
    ok Γ [] (.conv (.fcCongEq A (.cRefl t) κ) (.eqRefl A t)) &&
    ok Γ [] (.conv (.fcCongEq A (.cSymm κ) (.cRefl u)) (.eqRefl A u))

#guard conv [.bool] (.cRefl (.var 0))
#guard conv [] (.cDelta "myNot")
#guard conv [] notFalseConv
#guard conv [] nnTrueConv
#guard conv [.empty] (.cCongEmptyElim .bool (.cRefl (.var 0)))
#guard conv [.bool] (.cBeta .bool (.var 0) (.var 0))
#guard conv [.bool] (.cBeta .bool (.lam .bool (.boolIf .bool (.var 0) (.var 1) (.var 2)))
  (.app cNot (.var 0)))
#guard conv [.bool, .bool] (.cIotaTrue .bool (.var 0) (.var 1))
#guard conv [.bool] (.cCongLam .bool (.cIotaFalse .bool (.var 0) (.var 1)))
#guard conv [.bool] (.cCongLam .bool (.cBeta .bool (.var 1) (.var 0)))
#guard conv [.bool] (.cCongBoolIf .bool (.cIotaFalse .bool (.var 0) .btrue)
  (.cIotaTrue .bool .btrue (.var 0)) (.cBeta .bool (.var 0) .btrue))
#guard conv [.bool] (.cCongApp (.cBeta .bool (.lam .bool (.var 1)) (.var 0)) (.cRefl .btrue))

/-! ### `Nat` -/

def n0 : CoreProp := .eq .nat (.var 0) .zero
def one' : CoreTm := .succ .zero
/-- `Nat → Bool`, by recursion with a result type other than `Nat`. -/
def isZero (n : CoreTm) : CoreTm := .natRec .bool .btrue (.lam .nat (.lam .bool .bfalse)) n
/-- Recursion with a function type as result: `iter b n = (fun x => x)` with `cNot` applied. -/
def iter (n : CoreTm) : CoreTm :=
  .natRec bb (.lam .bool (.var 0)) (.lam .nat (.lam bb (.lam .bool (.app cNot (.app (.var 1) (.var 0)))))) n

#guard ok [] [] (.eqRefl .nat .zero)
#guard ok [.nat] [] (.eqRefl .nat (.succ (.succ (.var 0))))
#guard ok [.nat] [] (.eqRefl .bool (isZero (.var 0)))
#guard ok [.nat] [] (.eqRefl bb (iter (.var 0)))
#guard ok [] [] .boolNe
#guard conv [.nat] (.cCongSucc (.cBeta .nat (.var 0) (.var 0)))
#guard conv [.nat] (.cCongNatRec .nat (.cBeta .nat (.var 0) .zero) (.cRefl addStep)
  (.cBeta .nat (.var 0) (.var 0)))
#guard conv [] (.cIotaZero .bool .btrue (.lam .nat (.lam .bool .bfalse)))
#guard conv [.nat] (.cIotaSucc .bool .btrue (.lam .nat (.lam .bool .bfalse)) (.var 0))
#guard conv [.nat] (.cIotaSucc .nat (.var 0) addStep (.succ (.var 0)))
#guard conv [] (.cDelta "Nat.add")
-- induction at a compound argument, in a context with other variables and hypotheses
#guard ok [.nat, .bool] [.eq .bool (.var 1) .btrue]
  (.natInd (.eq .nat (.var 0) (.var 0)) (.eqRefl .nat .zero)
    (.forallIntro .nat (.impIntro (.eq .nat (.var 0) (.var 0)) (.eqRefl .nat (.succ (.var 0)))))
    (.succ (.var 0)))
#guard ["add_zero", "zero_add"].all fun n =>
  match showcaseEnv.findThm n with
  | some t => (certify .zfOnly showcaseEnv [] [] (.thmRef n) t.stmt).toOption.isSome
  | none => false

def iota : TermConv := .cIotaFalse .bool .btrue (.var 0)
def K : PropConv := .fcCongEq .bool iota (.cRefl (.var 0))
def lhs : CoreProp := .eq .bool (.boolIf .bool .btrue (.var 0) .bfalse) (.var 0)

#guard ok [.bool] [lhs] (.conv K (.hyp 0))
#guard ok [.bool] [.not lhs] (.conv (.fcCongNot K) (.hyp 0))
#guard [BinOp.and, .or, .imp, .iff].all fun op =>
  let φ := match op with
    | .and => CoreProp.and lhs b0
    | .or => .or lhs b0
    | .imp => .imp lhs b0
    | .iff => .iff lhs b0
  ok [.bool] [φ] (.conv (.fcCongBin op K (.fcRefl b0)) (.hyp 0))
#guard ok [] [.all .bool lhs] (.conv (.fcCongQuant .all .bool K) (.hyp 0))
#guard ok [] [.ex .bool lhs] (.conv (.fcCongQuant .ex .bool K) (.hyp 0))
#guard ok [.bool] [b1] (.conv (.fcTrans (.fcSymm (.fcRefl b1)) (.fcRefl b1)) (.hyp 0))
#guard ok [.bool] [.eq .bool .btrue (.var 0)] (.conv (.fcTrans (.fcSymm K) K) (.hyp 0))

/-! ### Rejections -/

-- a derivation of something else
#guard (certify .zfOnly showcaseEnv [] [] (.thmRef "empty_fn_ext") myNotStmt).toOption.isNone
-- the environment is checked, too
#guard (certify .zfOnly [.thm ⟨"t", .bot, .thmRef "t"⟩] [] [] (.thmRef "t") .bot).toOption.isNone
-- Conclusion spoofing: the certificate of one theorem does not pass for another statement.
#guard match compile .zfOnly showcaseEnv [] [] (.thmRef "empty_fn_ext") emptyFnExtStmt with
  | .ok out =>
    checkZFC .zfOnly out.cert (closeAllParams showcaseEnv [] [] emptyFnExtStmt) &&
    !checkZFC .zfOnly out.cert (closeAllParams showcaseEnv [] [] myNotStmt)
  | .error _ => false

end Lean2ZFC.ZLeanCore.CompileTests
