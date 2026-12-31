import Lean2ZFC.Compile.Denote

/-!
# Unfolding constants in derivations (untrusted)

After unfolding, `cDelta` relates a term to itself.
-/

namespace Lean2ZFC.ZLeanCore

def TermConv.unfold (D : Defs) : TermConv → TermConv
  | .cRefl t => .cRefl (t.unfold D)
  | .cSymm κ => .cSymm (κ.unfold D)
  | .cTrans κ₁ κ₂ => .cTrans (κ₁.unfold D) (κ₂.unfold D)
  | .cCongEmptyElim C κ => .cCongEmptyElim C (κ.unfold D)
  | .cCongLam A κ => .cCongLam A (κ.unfold D)
  | .cCongApp κ₁ κ₂ => .cCongApp (κ₁.unfold D) (κ₂.unfold D)
  | .cCongBoolIf C a b c => .cCongBoolIf C (a.unfold D) (b.unfold D) (c.unfold D)
  | .cBeta A t u => .cBeta A (t.unfold D) (u.unfold D)
  | .cIotaFalse C a b => .cIotaFalse C (a.unfold D) (b.unfold D)
  | .cIotaTrue C a b => .cIotaTrue C (a.unfold D) (b.unfold D)
  | .cDelta c => .cRefl ((CoreTm.const c).unfold D)
  | .cCongSucc κ => .cCongSucc (κ.unfold D)
  | .cCongNatRec C a b c => .cCongNatRec C (a.unfold D) (b.unfold D) (c.unfold D)
  | .cIotaZero C z s => .cIotaZero C (z.unfold D) (s.unfold D)
  | .cIotaSucc C z s n => .cIotaSucc C (z.unfold D) (s.unfold D) (n.unfold D)

def PropConv.unfold (D : Defs) : PropConv → PropConv
  | .fcRefl φ => .fcRefl (φ.unfold D)
  | .fcSymm K => .fcSymm (K.unfold D)
  | .fcTrans K₁ K₂ => .fcTrans (K₁.unfold D) (K₂.unfold D)
  | .fcCongNot K => .fcCongNot (K.unfold D)
  | .fcCongBin op K₁ K₂ => .fcCongBin op (K₁.unfold D) (K₂.unfold D)
  | .fcCongQuant q A K => .fcCongQuant q A (K.unfold D)
  | .fcCongEq A κ₁ κ₂ => .fcCongEq A (κ₁.unfold D) (κ₂.unfold D)

def CoreDeriv.unfold (D : Defs) : CoreDeriv → CoreDeriv
  | .hyp h => .hyp h
  | .trueIntro => .trueIntro
  | .falseElim φ d => .falseElim (φ.unfold D) (d.unfold D)
  | .andIntro d e => .andIntro (d.unfold D) (e.unfold D)
  | .andElimL d => .andElimL (d.unfold D)
  | .andElimR d => .andElimR (d.unfold D)
  | .orIntroL ψ d => .orIntroL (ψ.unfold D) (d.unfold D)
  | .orIntroR φ e => .orIntroR (φ.unfold D) (e.unfold D)
  | .orElim d a b => .orElim (d.unfold D) (a.unfold D) (b.unfold D)
  | .impIntro φ d => .impIntro (φ.unfold D) (d.unfold D)
  | .impElim d e => .impElim (d.unfold D) (e.unfold D)
  | .iffIntro d e => .iffIntro (d.unfold D) (e.unfold D)
  | .iffElimL d e => .iffElimL (d.unfold D) (e.unfold D)
  | .iffElimR d e => .iffElimR (d.unfold D) (e.unfold D)
  | .notIntro φ d => .notIntro (φ.unfold D) (d.unfold D)
  | .notElim d e => .notElim (d.unfold D) (e.unfold D)
  | .forallIntro A d => .forallIntro A (d.unfold D)
  | .forallElim d t => .forallElim (d.unfold D) (t.unfold D)
  | .existsIntro A φ t d => .existsIntro A (φ.unfold D) (t.unfold D) (d.unfold D)
  | .existsElim d e => .existsElim (d.unfold D) (e.unfold D)
  | .em φ => .em (φ.unfold D)
  | .emptyInd φ t => .emptyInd (φ.unfold D) (t.unfold D)
  | .boolInd φ dF dT t => .boolInd (φ.unfold D) (dF.unfold D) (dT.unfold D) (t.unfold D)
  | .eqRefl A t => .eqRefl A (t.unfold D)
  | .eqSubst A t u φ d e => .eqSubst A (t.unfold D) (u.unfold D) (φ.unfold D) (d.unfold D) (e.unfold D)
  | .funext A B f g d => .funext A B (f.unfold D) (g.unfold D) (d.unfold D)
  | .conv K d => .conv (K.unfold D) (d.unfold D)
  | .thmRef n => .thmRef n
  | .boolNe => .boolNe
  | .natInd φ d0 dS t => .natInd (φ.unfold D) (d0.unfold D) (dS.unfold D) (t.unfold D)

end Lean2ZFC.ZLeanCore
