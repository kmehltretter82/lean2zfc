import Lean2ZFC.Basic

/-!
# `ZLeanCore` v0 syntax (spec §2.2)

Naming differences from the spec's grammar (because of Lean keywords / clashes):
`CoreProp.True/False/Not/And/Or/Imp/Iff/Forall/Exists/Eq` are written
`top/bot/not/and/or/imp/iff/all/ex/eq`.
-/

namespace Lean2ZFC.ZLeanCore

inductive CoreTy where
  | empty
  | unit
  | bool
  | fn (A B : CoreTy)
  deriving DecidableEq, Repr

inductive CoreTm where
  | var (idx : Nat)
  | emptyElim (C : CoreTy) (t : CoreTm)
  | unit
  | bfalse
  | btrue
  | lam (A : CoreTy) (t : CoreTm)           -- binds var 0 : A
  | app (t u : CoreTm)
  | boolIf (C : CoreTy) (t0 t1 tb : CoreTm) -- non-dependent eliminator
  | const (c : String)
  deriving DecidableEq, Repr

namespace CoreTm

def ren : (Nat → Nat) → CoreTm → CoreTm
  | f, .var i => .var (f i)
  | f, .emptyElim C t => .emptyElim C (ren f t)
  | _, .unit => .unit
  | _, .bfalse => .bfalse
  | _, .btrue => .btrue
  | f, .lam A t => .lam A (ren (liftRen f) t)
  | f, .app t u => .app (ren f t) (ren f u)
  | f, .boolIf C a b c => .boolIf C (ren f a) (ren f b) (ren f c)
  | _, .const c => .const c

def shift (t : CoreTm) : CoreTm := t.ren (· + 1)

def liftSubst (σ : Nat → CoreTm) : Nat → CoreTm
  | 0 => .var 0
  | n + 1 => (σ n).shift

def subst : (Nat → CoreTm) → CoreTm → CoreTm
  | σ, .var i => σ i
  | σ, .emptyElim C t => .emptyElim C (subst σ t)
  | _, .unit => .unit
  | _, .bfalse => .bfalse
  | _, .btrue => .btrue
  | σ, .lam A t => .lam A (subst (liftSubst σ) t)
  | σ, .app t u => .app (subst σ t) (subst σ u)
  | σ, .boolIf C a b c => .boolIf C (subst σ a) (subst σ b) (subst σ c)
  | _, .const c => .const c

/-- `t.subst0 u`: instantiate var 0 with `u`, lowering the remaining indices. -/
def subst0 (t : CoreTm) (u : CoreTm) : CoreTm :=
  t.subst (fun i => if i = 0 then u else .var (i - 1))

end CoreTm

inductive CoreProp where
  | top
  | bot
  | not (φ : CoreProp)
  | and (φ ψ : CoreProp)
  | or (φ ψ : CoreProp)
  | imp (φ ψ : CoreProp)
  | iff (φ ψ : CoreProp)
  | all (A : CoreTy) (φ : CoreProp)   -- binds var 0 : A
  | ex (A : CoreTy) (φ : CoreProp)    -- binds var 0 : A
  | eq (A : CoreTy) (t u : CoreTm)
  deriving DecidableEq, Repr

namespace CoreTm

/-- Does variable `k` occur free? -/
def occurs : Nat → CoreTm → Bool
  | k, .var i => i == k
  | k, .emptyElim _ t => occurs k t
  | _, .unit => false
  | _, .bfalse => false
  | _, .btrue => false
  | k, .lam _ t => occurs (k + 1) t
  | k, .app t u => occurs k t || occurs k u
  | k, .boolIf _ a b c => occurs k a || occurs k b || occurs k c
  | _, .const _ => false

end CoreTm

namespace CoreProp

def ren : (Nat → Nat) → CoreProp → CoreProp
  | _, .top => .top
  | _, .bot => .bot
  | f, .not φ => .not (ren f φ)
  | f, .and φ ψ => .and (ren f φ) (ren f ψ)
  | f, .or φ ψ => .or (ren f φ) (ren f ψ)
  | f, .imp φ ψ => .imp (ren f φ) (ren f ψ)
  | f, .iff φ ψ => .iff (ren f φ) (ren f ψ)
  | f, .all A φ => .all A (ren (liftRen f) φ)
  | f, .ex A φ => .ex A (ren (liftRen f) φ)
  | f, .eq A t u => .eq A (t.ren f) (u.ren f)

def shift (φ : CoreProp) : CoreProp := φ.ren (· + 1)

def subst : (Nat → CoreTm) → CoreProp → CoreProp
  | _, .top => .top
  | _, .bot => .bot
  | σ, .not φ => .not (subst σ φ)
  | σ, .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | σ, .or φ ψ => .or (subst σ φ) (subst σ ψ)
  | σ, .imp φ ψ => .imp (subst σ φ) (subst σ ψ)
  | σ, .iff φ ψ => .iff (subst σ φ) (subst σ ψ)
  | σ, .all A φ => .all A (subst (CoreTm.liftSubst σ) φ)
  | σ, .ex A φ => .ex A (subst (CoreTm.liftSubst σ) φ)
  | σ, .eq A t u => .eq A (t.subst σ) (u.subst σ)

def subst0 (u : CoreTm) (φ : CoreProp) : CoreProp :=
  φ.subst (fun i => if i = 0 then u else .var (i - 1))

def occurs : Nat → CoreProp → Bool
  | _, .top => false
  | _, .bot => false
  | k, .not φ => occurs k φ
  | k, .and φ ψ => occurs k φ || occurs k ψ
  | k, .or φ ψ => occurs k φ || occurs k ψ
  | k, .imp φ ψ => occurs k φ || occurs k ψ
  | k, .iff φ ψ => occurs k φ || occurs k ψ
  | k, .all _ φ => occurs (k + 1) φ
  | k, .ex _ φ => occurs (k + 1) φ
  | k, .eq _ t u => t.occurs k || u.occurs k

/-- Lower all indices by one provided var 0 does not occur. -/
def lower? (φ : CoreProp) : Option CoreProp :=
  if φ.occurs 0 then none else some (φ.ren (· - 1))

end CoreProp

inductive BinOp where
  | and | or | imp | iff
  deriving DecidableEq, Repr

inductive QuantKind where
  | all | ex
  deriving DecidableEq, Repr

inductive TermConv where
  | cRefl (t : CoreTm)
  | cSymm (κ : TermConv)
  | cTrans (κ₁ κ₂ : TermConv)
  | cCongEmptyElim (C : CoreTy) (κ : TermConv)
  | cCongLam (A : CoreTy) (κ : TermConv)
  | cCongApp (κ₁ κ₂ : TermConv)
  | cCongBoolIf (C : CoreTy) (κ₀ κ₁ κb : TermConv)
  | cBeta (A : CoreTy) (t u : CoreTm)
  | cIotaFalse (C : CoreTy) (t₀ t₁ : CoreTm)
  | cIotaTrue (C : CoreTy) (t₀ t₁ : CoreTm)
  | cDelta (c : String)
  deriving DecidableEq, Repr

inductive PropConv where
  | fcRefl (φ : CoreProp)
  | fcSymm (K : PropConv)
  | fcTrans (K₁ K₂ : PropConv)
  | fcCongNot (K : PropConv)
  | fcCongBin (op : BinOp) (K₁ K₂ : PropConv)
  | fcCongQuant (q : QuantKind) (A : CoreTy) (K : PropConv)
  | fcCongEq (A : CoreTy) (κ₁ κ₂ : TermConv)
  deriving DecidableEq, Repr

inductive CoreDeriv where
  | hyp (h : Nat)
  | trueIntro
  | falseElim (φ : CoreProp) (d : CoreDeriv)
  | andIntro (d e : CoreDeriv)
  | andElimL (d : CoreDeriv)
  | andElimR (d : CoreDeriv)
  | orIntroL (ψ : CoreProp) (d : CoreDeriv)
  | orIntroR (φ : CoreProp) (e : CoreDeriv)
  | orElim (d e₁ e₂ : CoreDeriv)           -- e₁ : φ → χ, e₂ : ψ → χ
  | impIntro (φ : CoreProp) (d : CoreDeriv)
  | impElim (d e : CoreDeriv)
  | iffIntro (d₁ d₂ : CoreDeriv)           -- d₁ : φ → ψ, d₂ : ψ → φ
  | iffElimL (d e : CoreDeriv)
  | iffElimR (d e : CoreDeriv)
  | notIntro (φ : CoreProp) (d : CoreDeriv) -- d proves ⊥ under hypothesis φ
  | notElim (d e : CoreDeriv)
  | forallIntro (A : CoreTy) (d : CoreDeriv)
  | forallElim (d : CoreDeriv) (t : CoreTm)
  | existsIntro (A : CoreTy) (φ : CoreProp) (t : CoreTm) (d : CoreDeriv)
  | existsElim (d e : CoreDeriv)           -- e : ∀ x:A, φ → ψ  (x ∉ ψ)
  | em (φ : CoreProp)
  | emptyInd (φ : CoreProp) (t : CoreTm)
  | boolInd (φ : CoreProp) (dF dT : CoreDeriv) (t : CoreTm)
  | eqRefl (A : CoreTy) (t : CoreTm)
  | eqSubst (A : CoreTy) (t₁ t₂ : CoreTm) (φ : CoreProp) (dEq dLhs : CoreDeriv)
  | funext (A B : CoreTy) (f g : CoreTm) (d : CoreDeriv)
  | conv (K : PropConv) (d : CoreDeriv)
  | thmRef (name : String)
  deriving Repr

structure ConstDecl where
  name : String
  ty : CoreTy
  body : CoreTm
  deriving Repr

structure ThmDecl where
  name : String
  stmt : CoreProp
  proof : CoreDeriv
  deriving Repr

inductive EnvEntry where
  | const (d : ConstDecl)
  | thm (d : ThmDecl)
  deriving Repr

/-- Declarations in order, oldest first; each may only refer to earlier ones. -/
abbrev CoreEnv := List EnvEntry

namespace EnvEntry
def name : EnvEntry → String
  | .const d => d.name
  | .thm d => d.name
end EnvEntry

namespace CoreEnv

def findConst (E : CoreEnv) (c : String) : Option ConstDecl :=
  E.findSome? fun | .const d => if d.name == c then some d else none | _ => none

def findThm (E : CoreEnv) (c : String) : Option ThmDecl :=
  E.findSome? fun | .thm d => if d.name == c then some d else none | _ => none

end CoreEnv

end Lean2ZFC.ZLeanCore
