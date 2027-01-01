import Lean2ZFC.Logic
import Lean2ZFC.Source.Read

/-! Read a leading telescope of propositional parameters as schematic atoms.
Only implication introduces a hypothesis. Conjunction and disjunction are primitive. -/
namespace Lean2ZFC.Source.Propositional
open Lean ND

private def formula : Nat → Expr → Nat → Decode Formula
  | 0, _, _ => exhausted "formula depth"
  | fuel + 1, raw, depth => do
    let e ← strip raw
    let sub (x : Expr) := formula fuel x depth
    match e with
    | .fvar ⟨.num `atom i⟩ => return .atom i
    | .forallE _ a b _ =>
      if b.hasLooseBVar 0 then unsupported "proof-dependent proposition"
      return .imp (← sub a) (← sub (b.lowerLooseBVars 1 1))
    | _ => pure ()
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``True, #[] => return .top
    | some ``False, #[] => return .bot
    | some ``Not, #[p] => return .imp (← sub p) .bot
    | some ``And, #[p, q] => return .conj (← sub p) (← sub q)
    | some ``Or, #[p, q] => return .disj (← sub p) (← sub q)
    | some ``Iff, #[p, q] =>
      let a ← sub p
      let b ← sub q
      return .conj (.imp a b) (.imp b a)
    | _, _ => formula fuel (← delta e depth) (depth + 1)

private def proof : Nat → Expr → Nat → Decode Proof
  | 0, _, _ => exhausted "proof depth"
  | fuel + 1, raw, depth => do
    let e ← strip raw
    let sub (x : Expr) := proof fuel x depth
    let fm (p : Expr) := formula syntaxDepth p depth
    -- Supply one missing proof argument under a fresh implication binder.
    -- Lift previously supplied arguments so their hypotheses stay in scope.
    let introduce (p : Formula) : Decode Proof := do
      return .intro p (← sub (mkApp (e.liftLooseBVars 0 1) (.bvar 0)))
    match e with
    | .bvar i => return .hyp i
    | .lam _ p d _ => return .intro (← fm p) (← sub d)
    | .proj ``And 0 d | .proj ``Iff 0 d => return .left (← sub d)
    | .proj ``And 1 d | .proj ``Iff 1 d => return .right (← sub d)
    | _ => pure ()
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``True.intro, #[] => return .truth
    | some ``False.elim, #[_] | some ``False.rec, #[_] => introduce .bot
    | some ``False.elim, #[p, d] => return .explosion (← fm p) (← sub d)
    | some ``False.rec, #[m, d] => return .explosion (← fm (mkApp m d)) (← sub d)
    | some ``Classical.em, #[p] => return .em (← fm p)
    | some ``And.intro, #[p, _] => introduce (← fm p)
    | some ``And.intro, #[_, q, _] => introduce (← fm q)
    | some ``Iff.intro, #[p, q] => introduce (.imp (← fm p) (← fm q))
    | some ``Iff.intro, #[p, q, _] => introduce (.imp (← fm q) (← fm p))
    | some ``And.intro, #[_, _, a, b] | some ``Iff.intro, #[_, _, a, b] =>
      return .pair (← sub a) (← sub b)
    | some ``And.left, #[p, q] | some ``And.right, #[p, q] =>
      introduce (.conj (← fm p) (← fm q))
    | some ``Iff.mp, #[p, q] | some ``Iff.mpr, #[p, q] =>
      let a ← fm p
      let b ← fm q
      introduce (.conj (.imp a b) (.imp b a))
    | some ``And.left, #[_, _, d] | some ``Iff.mp, #[_, _, d] => return .left (← sub d)
    | some ``And.right, #[_, _, d] | some ``Iff.mpr, #[_, _, d] => return .right (← sub d)
    | some ``Or.inl, #[p, q] => return .intro (← fm p) (.inl (← fm q) (.hyp 0))
    | some ``Or.inr, #[p, q] => return .intro (← fm q) (.inr (← fm p) (.hyp 0))
    | some ``Or.inl, #[_, q, d] => return .inl (← fm q) (← sub d)
    | some ``Or.inr, #[p, _, d] => return .inr (← fm p) (← sub d)
    | some ``Or.elim, #[p, q, _] => introduce (.disj (← fm p) (← fm q))
    | some ``Or.elim, #[p, _, r, _] => introduce (.imp (← fm p) (← fm r))
    | some ``Or.elim, #[_, q, r, _, _] => introduce (.imp (← fm q) (← fm r))
    | some ``Or.rec, #[_, _, _, l, r, d]
    | some ``Or.casesOn, #[_, _, _, d, l, r]
    | some ``Or.elim, #[_, _, _, d, l, r] => return .cases (← sub d) (← sub l) (← sub r)
    | n, _ =>
      if let .app f x := e then
        if n.isNone || n.any proofRule || n == some ``False.rec then
          return .mp (← sub f) (← sub x)
      proof fuel (← delta e depth) (depth + 1)

private def parameters (t : Expr) : Decode (Array Expr × Formula) := do
  let mut args := #[]
  let mut t := t
  for i in [:syntaxDepth] do
    t ← strip t
    let .forallE _ dom b _ := t | break
    unless dom.consumeMData.isProp do break
    let x := mkFVar ⟨.num `atom i⟩
    args := args.push x
    t := b.instantiate1 x
  return (args, ← formula syntaxDepth t 0)

def lower (s : SourceSnapshot) (limits : Limits := {}) : Except Failure (Formula × Proof) :=
  StateT.run' (s := {source := s, limits}) do
    let (args, p) ← parameters s.target.type
    return (p, ← proof syntaxDepth (mkAppN s.target.value args) 0)

end Lean2ZFC.Source.Propositional
