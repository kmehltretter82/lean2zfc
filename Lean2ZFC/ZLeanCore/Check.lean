import Lean2ZFC.ZLeanCore.Syntax

/-!
# `ZLeanCore` checker (spec §2.2, §2.4)

Executable type / conversion / derivation checker. Judgements are *inferred*:
`inferTm`, `inferConv`, `inferPConv`, `inferDeriv` return the type/equation/proposition or `none`.
Types (`CoreTy`) are closed in v0, so only terms and propositions have de Bruijn variables.

Conventions: `Γ : List CoreTy` (head = var 0), `Ξ : List CoreProp` (hypotheses, indexed by `hyp`).
-/

namespace Lean2ZFC.ZLeanCore

def CoreTy.isEmptyDomain : CoreTy → Bool
  | .empty | .fin 0 => true
  | _ => false

def inferTm (E : CoreEnv) : List CoreTy → CoreTm → Option CoreTy
  | Γ, .var i => Γ[i]?
  | Γ, .emptyElim C t => do
    req (← (inferTm E Γ t).map CoreTy.isEmptyDomain)
    pure C
  | _, .unit => some .unit
  | _, .bfalse => some .bool
  | _, .btrue => some .bool
  | Γ, .lam A t => do
    let B ← inferTm E (A :: Γ) t
    pure (.fn A B)
  | Γ, .app t u => do
    let .fn A B ← inferTm E Γ t | none
    req (inferTm E Γ u == some A)
    pure B
  | Γ, .boolIf C t0 t1 tb => do
    req (inferTm E Γ t0 == some C && inferTm E Γ t1 == some C && inferTm E Γ tb == some .bool)
    pure C
  | _, .const c => do
    let d ← E.findConst c
    pure d.ty
  | _, .zero => some .nat
  | Γ, .succ t => do
    req (inferTm E Γ t == some .nat)
    pure .nat
  | Γ, .natRec C z s n => do
    req (inferTm E Γ z == some C && inferTm E Γ s == some (.fn .nat (.fn C C)) &&
      inferTm E Γ n == some .nat)
    pure C

/-- Well-formedness of propositions (every `eq` is well-typed). -/
def wfProp (E : CoreEnv) : List CoreTy → CoreProp → Bool
  | _, .top => true
  | _, .bot => true
  | Γ, .not φ => wfProp E Γ φ
  | Γ, .and φ ψ => wfProp E Γ φ && wfProp E Γ ψ
  | Γ, .or φ ψ => wfProp E Γ φ && wfProp E Γ ψ
  | Γ, .imp φ ψ => wfProp E Γ φ && wfProp E Γ ψ
  | Γ, .iff φ ψ => wfProp E Γ φ && wfProp E Γ ψ
  | Γ, .all A φ => wfProp E (A :: Γ) φ
  | Γ, .ex A φ => wfProp E (A :: Γ) φ
  | Γ, .eq A t u => inferTm E Γ t == some A && inferTm E Γ u == some A

/-- Term conversion: returns `(t₁, t₂, A)` with `t₁ ≡ t₂ : A`. -/
def inferConv (E : CoreEnv) : List CoreTy → TermConv → Option (CoreTm × CoreTm × CoreTy)
  | Γ, .cRefl t => do
    let A ← inferTm E Γ t
    pure (t, t, A)
  | Γ, .cSymm κ => do
    let (a, b, A) ← inferConv E Γ κ
    pure (b, a, A)
  | Γ, .cTrans κ₁ κ₂ => do
    let (a, b, A) ← inferConv E Γ κ₁
    let (b', c, A') ← inferConv E Γ κ₂
    req (b == b' && A == A')
    pure (a, c, A)
  | Γ, .cCongEmptyElim C κ => do
    let (a, b, A) ← inferConv E Γ κ
    req A.isEmptyDomain
    pure (.emptyElim C a, .emptyElim C b, C)
  | Γ, .cCongLam A κ => do
    let (a, b, B) ← inferConv E (A :: Γ) κ
    pure (.lam A a, .lam A b, .fn A B)
  | Γ, .cCongApp κ₁ κ₂ => do
    let (f, f', F) ← inferConv E Γ κ₁
    let (a, a', A) ← inferConv E Γ κ₂
    let .fn A' B := F | none
    req (A == A')
    pure (.app f a, .app f' a', B)
  | Γ, .cCongBoolIf C κ₀ κ₁ κb => do
    let (a0, b0, C0) ← inferConv E Γ κ₀
    let (a1, b1, C1) ← inferConv E Γ κ₁
    let (ab, bb, Cb) ← inferConv E Γ κb
    req (C0 == C && C1 == C && Cb == .bool)
    pure (.boolIf C a0 a1 ab, .boolIf C b0 b1 bb, C)
  | Γ, .cBeta A t u => do
    let B ← inferTm E (A :: Γ) t
    req (inferTm E Γ u == some A)
    pure (.app (.lam A t) u, t.subst0 u, B)
  | Γ, .cIotaFalse C t₀ t₁ => do
    req (inferTm E Γ t₀ == some C && inferTm E Γ t₁ == some C)
    pure (.boolIf C t₀ t₁ .bfalse, t₀, C)
  | Γ, .cIotaTrue C t₀ t₁ => do
    req (inferTm E Γ t₀ == some C && inferTm E Γ t₁ == some C)
    pure (.boolIf C t₀ t₁ .btrue, t₁, C)
  | _, .cDelta c => do
    let d ← E.findConst c
    pure (.const c, d.body, d.ty)
  | Γ, .cCongSucc κ => do
    let (a, b, A) ← inferConv E Γ κ
    req (A == .nat)
    pure (.succ a, .succ b, .nat)
  | Γ, .cCongNatRec C κz κs κn => do
    let (z, z', Cz) ← inferConv E Γ κz
    let (s, s', Cs) ← inferConv E Γ κs
    let (n, n', Cn) ← inferConv E Γ κn
    req (Cz == C && Cs == .fn .nat (.fn C C) && Cn == .nat)
    pure (.natRec C z s n, .natRec C z' s' n', C)
  | Γ, .cIotaZero C z s => do
    req (inferTm E Γ z == some C && inferTm E Γ s == some (.fn .nat (.fn C C)))
    pure (.natRec C z s .zero, z, C)
  | Γ, .cIotaSucc C z s n => do
    req (inferTm E Γ (.natRec C z s n) == some C)
    pure (.natRec C z s (.succ n), .app (.app s n) (.natRec C z s n), C)

/-- Proposition conversion: returns `(φ, ψ)` with `φ ≡ ψ`. -/
def inferPConv (E : CoreEnv) : List CoreTy → PropConv → Option (CoreProp × CoreProp)
  | Γ, .fcRefl φ => do
    req (wfProp E Γ φ)
    pure (φ, φ)
  | Γ, .fcSymm K => do
    let (a, b) ← inferPConv E Γ K
    pure (b, a)
  | Γ, .fcTrans K₁ K₂ => do
    let (a, b) ← inferPConv E Γ K₁
    let (b', c) ← inferPConv E Γ K₂
    req (b == b')
    pure (a, c)
  | Γ, .fcCongNot K => do
    let (a, b) ← inferPConv E Γ K
    pure (.not a, .not b)
  | Γ, .fcCongBin op K₁ K₂ => do
    let (a, a') ← inferPConv E Γ K₁
    let (b, b') ← inferPConv E Γ K₂
    match op with
    | .and => pure (.and a b, .and a' b')
    | .or => pure (.or a b, .or a' b')
    | .imp => pure (.imp a b, .imp a' b')
    | .iff => pure (.iff a b, .iff a' b')
  | Γ, .fcCongQuant q A K => do
    let (a, b) ← inferPConv E (A :: Γ) K
    match q with
    | .all => pure (.all A a, .all A b)
    | .ex => pure (.ex A a, .ex A b)
  | Γ, .fcCongEq A κ₁ κ₂ => do
    let (a, a', A₁) ← inferConv E Γ κ₁
    let (b, b', A₂) ← inferConv E Γ κ₂
    req (A₁ == A && A₂ == A)
    pure (.eq A a b, .eq A a' b')

/-- Derivation checker: returns the proved proposition. -/
def inferDeriv (E : CoreEnv) : List CoreTy → List CoreProp → CoreDeriv → Option CoreProp
  | _, Ξ, .hyp h => Ξ[h]?
  | _, _, .trueIntro => some .top
  | Γ, Ξ, .falseElim φ d => do
    req (wfProp E Γ φ)
    let .bot ← inferDeriv E Γ Ξ d | none
    pure φ
  | Γ, Ξ, .andIntro d e => do
    let a ← inferDeriv E Γ Ξ d
    let b ← inferDeriv E Γ Ξ e
    pure (.and a b)
  | Γ, Ξ, .andElimL d => do
    let .and a _ ← inferDeriv E Γ Ξ d | none
    pure a
  | Γ, Ξ, .andElimR d => do
    let .and _ b ← inferDeriv E Γ Ξ d | none
    pure b
  | Γ, Ξ, .orIntroL ψ d => do
    req (wfProp E Γ ψ)
    let a ← inferDeriv E Γ Ξ d
    pure (.or a ψ)
  | Γ, Ξ, .orIntroR φ e => do
    req (wfProp E Γ φ)
    let b ← inferDeriv E Γ Ξ e
    pure (.or φ b)
  | Γ, Ξ, .orElim d e₁ e₂ => do
    let .or φ ψ ← inferDeriv E Γ Ξ d | none
    let .imp φ' χ ← inferDeriv E Γ Ξ e₁ | none
    let .imp ψ' χ' ← inferDeriv E Γ Ξ e₂ | none
    req (φ == φ' && ψ == ψ' && χ == χ')
    pure χ
  | Γ, Ξ, .impIntro φ d => do
    req (wfProp E Γ φ)
    let ψ ← inferDeriv E Γ (φ :: Ξ) d
    pure (.imp φ ψ)
  | Γ, Ξ, .impElim d e => do
    let .imp φ ψ ← inferDeriv E Γ Ξ d | none
    req (inferDeriv E Γ Ξ e == some φ)
    pure ψ
  | Γ, Ξ, .iffIntro d₁ d₂ => do
    let .imp φ ψ ← inferDeriv E Γ Ξ d₁ | none
    let .imp ψ' φ' ← inferDeriv E Γ Ξ d₂ | none
    req (φ == φ' && ψ == ψ')
    pure (.iff φ ψ)
  | Γ, Ξ, .iffElimL d e => do
    let .iff φ ψ ← inferDeriv E Γ Ξ d | none
    req (inferDeriv E Γ Ξ e == some φ)
    pure ψ
  | Γ, Ξ, .iffElimR d e => do
    let .iff φ ψ ← inferDeriv E Γ Ξ d | none
    req (inferDeriv E Γ Ξ e == some ψ)
    pure φ
  | Γ, Ξ, .notIntro φ d => do
    req (wfProp E Γ φ)
    let .bot ← inferDeriv E Γ (φ :: Ξ) d | none
    pure (.not φ)
  | Γ, Ξ, .notElim d e => do
    let .not φ ← inferDeriv E Γ Ξ d | none
    req (inferDeriv E Γ Ξ e == some φ)
    pure .bot
  | Γ, Ξ, .forallIntro A d => do
    let φ ← inferDeriv E (A :: Γ) (Ξ.map CoreProp.shift) d
    pure (.all A φ)
  | Γ, Ξ, .forallElim d t => do
    let .all A φ ← inferDeriv E Γ Ξ d | none
    req (inferTm E Γ t == some A)
    pure (φ.subst0 t)
  | Γ, Ξ, .existsIntro A φ t d => do
    req (wfProp E (A :: Γ) φ && inferTm E Γ t == some A)
    req (inferDeriv E Γ Ξ d == some (φ.subst0 t))
    pure (.ex A φ)
  | Γ, Ξ, .existsElim d e => do
    let .ex A φ ← inferDeriv E Γ Ξ d | none
    let .all A' (.imp φ' χ) ← inferDeriv E Γ Ξ e | none
    req (A == A' && φ == φ')
    χ.lower?
  | Γ, _, .em φ => do
    req (wfProp E Γ φ)
    pure (.or φ (.not φ))
  | Γ, _, .emptyInd φ t => do
    req (wfProp E Γ φ && (inferTm E Γ t).any CoreTy.isEmptyDomain)
    pure φ
  | Γ, Ξ, .boolInd φ dF dT t => do
    req (wfProp E (.bool :: Γ) φ && inferTm E Γ t == some .bool)
    req (inferDeriv E Γ Ξ dF == some (φ.subst0 .bfalse))
    req (inferDeriv E Γ Ξ dT == some (φ.subst0 .btrue))
    pure (φ.subst0 t)
  | Γ, _, .eqRefl A t => do
    req (inferTm E Γ t == some A)
    pure (.eq A t t)
  | Γ, Ξ, .eqSubst A t₁ t₂ φ dEq dLhs => do
    req (wfProp E (A :: Γ) φ && inferTm E Γ t₁ == some A && inferTm E Γ t₂ == some A)
    req (inferDeriv E Γ Ξ dEq == some (.eq A t₁ t₂))
    req (inferDeriv E Γ Ξ dLhs == some (φ.subst0 t₁))
    pure (φ.subst0 t₂)
  | Γ, Ξ, .funext A B f g d => do
    req (inferTm E Γ f == some (.fn A B) && inferTm E Γ g == some (.fn A B))
    req (inferDeriv E Γ Ξ d ==
      some (.all A (.eq B (.app f.shift (.var 0)) (.app g.shift (.var 0)))))
    pure (.eq (.fn A B) f g)
  | Γ, Ξ, .conv K d => do
    let (φ, ψ) ← inferPConv E Γ K
    req (inferDeriv E Γ Ξ d == some φ)
    pure ψ
  | _, _, .thmRef name => do
    let t ← E.findThm name
    pure t.stmt
  | _, _, .boolNe => some (.not (.eq .bool .bfalse .btrue))
  | Γ, Ξ, .natInd φ d0 dS t => do
    req (wfProp E (.nat :: Γ) φ && inferTm E Γ t == some .nat)
    req (inferDeriv E Γ Ξ d0 == some (φ.subst0 .zero))
    req (inferDeriv E Γ Ξ dS == some (.all .nat (.imp φ φ.substSucc)))
    pure (φ.subst0 t)

/-- `d` proves the closed-over-`Γ` proposition `φ` under hypotheses `Ξ`.
Every hypothesis must be well-formed in `Γ`, whether or not `d` uses it: `closeAllParams` closes
over all of `Ξ`, so an ill-scoped hypothesis would leave the target statement open. -/
def checkCore (E : CoreEnv) (Γ : List CoreTy) (Ξ : List CoreProp) (d : CoreDeriv)
    (φ : CoreProp) : Bool :=
  Ξ.all (wfProp E Γ) && wfProp E Γ φ && inferDeriv E Γ Ξ d == some φ

private def checkEntry (acc : CoreEnv) : EnvEntry → Bool
  | .const d =>
    !(acc.any (·.name == d.name)) && inferTm acc [] d.body == some d.ty
  | .thm d =>
    !(acc.any (·.name == d.name)) && checkCore acc [] [] d.proof d.stmt

private def checkEnvAux (acc : CoreEnv) : List EnvEntry → Bool
  | [] => true
  | e :: rest => checkEntry acc e && checkEnvAux (acc ++ [e]) rest

/-- All declarations are well-typed, uniquely named, and refer only to earlier declarations. -/
def checkCoreEnv (E : CoreEnv) : Bool := checkEnvAux [] E

end Lean2ZFC.ZLeanCore
