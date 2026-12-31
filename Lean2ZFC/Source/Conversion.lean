import Lean2ZFC.Source.Read

/-!
# Bounded reconstruction of conversion evidence

Head reduction exposes a constructor or neutral term. Compare matching subterms
recursively, without normalizing either side past a shared subterm. All evidence is
replayed by inferConv/inferPConv. This module is outside the correspondence checker.
-/

namespace Lean2ZFC.Source
open ZLeanCore

private def charge : Decode Unit := do
  tick
  let s ← get
  if s.conversions >= s.limits.maxConvSteps then exhausted "maxConvSteps"
  set {s with conversions := s.conversions + 1}

private def trans (a b : TermConv) : TermConv := match a, b with
  | .cRefl _, k | k, .cRefl _ => k
  | _, _ => .cTrans a b

private def symm : TermConv → TermConv
  | .cRefl t => .cRefl t
  | .cSymm k => k
  | k => .cSymm k

private def head : Nat → CoreTm → Decode (CoreTm × TermConv)
  | 0, _ => exhausted "conversion depth"
  | fuel + 1, t => do
    tick
    let next (u : CoreTm) (k : TermConv) := do
      charge
      let (v, l) ← head fuel u
      pure (v, trans k l)
    match t with
    | .const n =>
      let some d := (← get).env.findConst n | unsupported s!"unknown constant {n}"
      next d.body (.cDelta n)
    | .app f x =>
      let (g, k) ← head fuel f
      let l := if f == g then TermConv.cRefl t else .cCongApp k (.cRefl x)
      if let .lam A b := g then
        return ← next (b.subst0 x) (trans l (.cBeta A b x))
      return (.app g x, l)
    | .boolIf C z s b =>
      let (a, k) ← head fuel b
      let l := if a == b then TermConv.cRefl t else .cCongBoolIf C (.cRefl z) (.cRefl s) k
      match a with
      | .bfalse => next z (trans l (.cIotaFalse C z s))
      | .btrue => next s (trans l (.cIotaTrue C z s))
      | _ => return (.boolIf C z s a, l)
    | .natRec C z s n =>
      let (a, k) ← head fuel n
      let l := if a == n then TermConv.cRefl t else .cCongNatRec C (.cRefl z) (.cRefl s) k
      match a with
      | .zero => next z (trans l (.cIotaZero C z s))
      | .succ p =>
        next (.app (.app s p) (.natRec C z s p)) (trans l (.cIotaSucc C z s p))
      | _ => return (.natRec C z s a, l)
    | _ => return (t, .cRefl t)

def termConv : Nat → CoreTm → CoreTm → Decode TermConv
  | 0, _, _ => exhausted "conversion depth"
  | fuel + 1, x, y => do
    if x == y then return .cRefl x
    charge
    let (a, k) ← head syntaxDepth x
    let (b, l) ← head syntaxDepth y
    if a == b then return trans k (symm l)
    let go := termConv fuel
    let mid ← match a, b with
      | .succ u, .succ v => pure (TermConv.cCongSucc (← go u v))
      | .app f u, .app g v => pure (.cCongApp (← go f g) (← go u v))
      | .lam A u, .lam B v => do
        unless A == B do unsupported "binder conversion"
        pure (.cCongLam A (← go u v))
      | .emptyElim C u, .emptyElim _ v => pure (.cCongEmptyElim C (← go u v))
      | .boolIf C u v t, .boolIf _ u' v' t' =>
        pure (.cCongBoolIf C (← go u u') (← go v v') (← go t t'))
      | .natRec C u v t, .natRec _ u' v' t' =>
        pure (.cCongNatRec C (← go u u') (← go v v') (← go t t'))
      | _, _ => unsupported "no core conversion between the two data terms"
    return trans k (trans mid (symm l))

def propConv (p q : CoreProp) : Decode PropConv := do
  if p == q then return .fcRefl p
  charge
  match p, q with
  | .eq A t u, .eq _ v w => return .fcCongEq A (← termConv syntaxDepth t v) (← termConv syntaxDepth u w)
  | .not a, .not b => return .fcCongNot (← propConv a b)
  | .and a b, .and c d => return .fcCongBin .and (← propConv a c) (← propConv b d)
  | .or a b, .or c d => return .fcCongBin .or (← propConv a c) (← propConv b d)
  | .imp a b, .imp c d => return .fcCongBin .imp (← propConv a c) (← propConv b d)
  | .iff a b, .iff c d => return .fcCongBin .iff (← propConv a c) (← propConv b d)
  | .all A a, .all _ b => return .fcCongQuant .all A (← propConv a b)
  | .ex A a, .ex _ b => return .fcCongQuant .ex A (← propConv a b)
  | _, _ => unsupported "no core conversion between the two propositions"

def proves (c : Scope) (d : CoreDeriv) : Decode CoreProp := do
  let some p := inferDeriv (← get).env c.tys c.hyps d | unsupported "ill-typed proof step"
  return p

def fit (c : Scope) (d : CoreDeriv) (goal : Option CoreProp) : Decode CoreDeriv := do
  let some q := goal | return d
  let p ← proves c d
  if p == q then return d
  return .conv (← propConv p q) d

end Lean2ZFC.Source
