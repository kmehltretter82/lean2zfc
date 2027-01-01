import Lean2ZFC.Source.Conversion

/-!
# Untrusted proof reconstruction

Read actual kernel proof terms, carrying expected propositions down into eliminator
branches. Re-infer the result in the current core context before inserting conversions.
In particular no tactic, name of a target theorem or defeq oracle supplies evidence.
-/

namespace Lean2ZFC.Source
open Lean ZLeanCore

private abbrev Recur := Scope → Expr → Option CoreProp → Nat → Decode CoreDeriv

private def eliminate (next : Recur) (c : Scope) (depth : Nat) (f x : Expr) :
    Decode CoreDeriv := do
  let d ← next c f none depth
  match ← proves c d with
  | .all _ _ => return .forallElim d (← term c x)
  | .imp p _ => return .impElim d (← next c x p depth)
  | .not p => return .notElim d (← next c x p depth)
  | _ => unsupported "proof application"

/-- Prefer specializing the *conclusion* of a quantified equality when
a compound data argument would otherwise be substituted throughout its
induction proof. Variables and small constructors still inline directly. -/
private def quantifiedEquality (ty : Expr) (arity : Nat) : Bool :=
  match arity, ty.consumeMData with
  | 0, t => t.isAppOfArity ``Eq 3
  | k+1, .forallE _ dom b _ => (readTy? dom).isSome && quantifiedEquality b k
  | _, _ => false

private def rule (next : Recur) (c : Scope) (e : Expr) (goal : Option CoreProp)
    (depth : Nat) : Decode CoreDeriv := do
  let sub (x : Expr) (p : CoreProp) := next c x p depth
  let infer (x : Expr) := next c x none depth
  let tm := term c
  let pr := prop c
  match e with
  | .bvar i => return .hyp (← c.index i false)
  | .lam _ a b _ =>
    if let some A := readTy? a then
      let q := match goal with | some (.all _ q) => some q | _ => none
      return .forallIntro A (← next (c.variable A) b q depth)
    let p ← pr a
    if let some (.not _) := goal then
      return .notIntro p (← next (c.assume p) b (some .bot) depth)
    let q := match goal with | some (.imp _ q) => some q | _ => none
    return .impIntro p (← next (c.assume p) b q depth)
  | .proj ``And 0 h => return .andElimL (← infer h)
  | .proj ``And 1 h => return .andElimR (← infer h)
  | _ => pure ()
  let boolCases (m t z s : Expr) := do
    let p ← motiveProp c .bool m
    pure (CoreDeriv.boolInd p (← sub z (p.subst0 .bfalse)) (← sub s (p.subst0 .btrue)) (← tm t))
  let induction (m t z s : Expr) := do
    let p ← motiveProp c .nat m
    pure (CoreDeriv.natInd p (← sub z (p.subst0 .zero))
      (← sub s (.all .nat (.imp p p.substSucc))) (← tm t))
  let subst (a x y h v : Expr) (p : CoreProp) := do
    let A ← readTy a
    let u ← tm x
    let w ← tm y
    pure (CoreDeriv.eqSubst A u w p (← sub h (.eq A u w)) (← sub v (p.subst0 u)))
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``True.intro, #[] => return .trueIntro
  | some ``False.elim, #[p, h] => return .falseElim (← pr p) (← sub h .bot)
  | some ``And.intro, #[p, q, d, g] => return .andIntro (← sub d (← pr p)) (← sub g (← pr q))
  | some ``And.left, #[_, _, h] => return .andElimL (← infer h)
  | some ``And.right, #[_, _, h] => return .andElimR (← infer h)
  | some ``Or.inl, #[p, q, h] => return .orIntroL (← pr q) (← sub h (← pr p))
  | some ``Or.inr, #[p, q, h] => return .orIntroR (← pr p) (← sub h (← pr q))
  | some ``Or.elim, #[p, q, r, h, l, u] =>
    let p ← pr p
    let q ← pr q
    let r ← pr r
    return .orElim (← sub h (.or p q)) (← sub l (.imp p r)) (← sub u (.imp q r))
  | some ``Iff.intro, #[p, q, d, g] =>
    let p ← pr p
    let q ← pr q
    return .iffIntro (← sub d (.imp p q)) (← sub g (.imp q p))
  | some ``Iff.mp, #[p, _, d, g] => return .iffElimL (← infer d) (← sub g (← pr p))
  | some ``Iff.mpr, #[_, q, d, g] => return .iffElimR (← infer d) (← sub g (← pr q))
  | some ``Classical.em, #[p] => return .em (← pr p)
  | some ``Exists.intro, #[a, m, x, h] =>
    let A ← readTy a
    let p ← motiveProp c A m
    let u ← tm x
    return .existsIntro A p u (← sub h (p.subst0 u))
  | some ``Exists.elim, #[a, m, q, d, g] =>
    let A ← readTy a
    let p ← motiveProp c A m
    return .existsElim (← sub d (.ex A p)) (← sub g (.all A (.imp p (← pr q).shift)))
  | some ``Fin.elim0, #[p, t] | some ``Empty.elim, #[p, t] => return .emptyInd (← pr p) (← tm t)
  | some ``Empty.rec, #[m, t] => return .emptyInd (← pr (mkApp m t)) (← tm t)
  | some ``Bool.false_ne_true, #[] => return .boolNe
  | some ``Bool.casesOn, #[m, t, z, s] | some ``Bool.recOn, #[m, t, z, s] => boolCases m t z s
  | some ``Bool.rec, #[m, z, s, t] => boolCases m t z s
  | some ``Nat.rec, #[m, z, s, t] | some ``Nat.recAux, #[m, z, s, t] => induction m t z s
  | some ``Nat.recOn, #[m, t, z, s] => induction m t z s
  | some ``Nat.brecOn, args =>
    -- For a motive ∀ k, ∀ xs, P k xs, specialize the induction to the
    -- arguments xs at this call. recBranches checks the IH uses the same xs.
    unless args.size >= 3 do unsupported "partial proof recursor"
    let extra := args.extract 3 args.size
    let (z, b) ← recBranches args[2]! extra depth
    let mut motive ← strip (readProp.underBinder args[0]!)
    for arg in extra do
      let .forallE _ ty body _ := motive | unsupported "expected a quantified induction motive"
      discard <| readTy ty
      motive ← strip (body.instantiate1 (arg.liftLooseBVars 0 1))
    let p ← prop (c.variable .nat) motive
    let step ← next ((c.variable .nat).assume p) b p.substSucc (depth + 1)
    return .natInd p (← sub z (p.subst0 .zero)) (.forallIntro .nat (.impIntro p step)) (← tm args[1]!)
  | some ``Eq.mpr, #[_, _, he, v] | some ``Eq.mp, #[_, _, he, v] =>
    -- Tactic rewrites use congrArg P h to transport a proof. Use the
    -- original data equality h directly, without equality of propositions.
    let he ← strip he
    let he := if he.isAppOfArity ``id 2 then he.appArg! else he
    let (some ``congrArg, #[a, _, x, y, m, h]) := (he.getAppFn.constName?, he.getAppArgs)
      | unsupported "expected a rewrite by congrArg"
    let A ← readTy a
    let p ← motiveProp c A m
    if e.isAppOf ``Eq.mp then return ← subst a x y h v p
    let u ← tm x
    let w ← tm y
    let eq ← sub h (.eq A u w)
    let rev := CoreDeriv.eqSubst A u w (.eq A (.var 0) u.shift) eq (.eqRefl A u)
    return .eqSubst A w u p rev (← sub v (p.subst0 w))
  | some ``Eq.refl, #[a, t] | some ``rfl, #[a, t] =>
    let A ← readTy a
    let u ← tm t
    -- Either endpoint can anchor reflexivity. Choosing the right one usually
    -- keeps compound terms out of the membership proof.
    if let some (.eq _ x y) := goal then
      if u == x || u == y then return .eqRefl A y
    return .eqRefl A u
  | some ``Eq.symm, #[a, x, y, h] =>
    let A ← readTy a
    let u ← tm x
    let v ← tm y
    return .eqSubst A u v (.eq A (.var 0) u.shift) (← sub h (.eq A u v)) (.eqRefl A u)
  | some ``Eq.trans, #[a, x, y, z, h, g] =>
    subst a y z g h (.eq (← readTy a) (← tm x).shift (.var 0))
  | some ``Eq.subst, #[a, m, x, y, h, v] | some ``Eq.ndrec, #[a, x, m, v, y, h] =>
    subst a x y h v (← motiveProp c (← readTy a) m)
  | some ``Eq.rec, #[a, x, m, v, y, h] =>
    let .lam _ _ b _ ← strip (readProp.underBinder m) | unsupported "equality motive"
    if b.hasLooseBVar 0 then unsupported "proof-dependent equality motive"
    let p ← prop (c.variable (← readTy a)) (b.lowerLooseBVars 1 1)
    subst a x y h v p
  | some ``congrArg, #[a, b, x, y, f, h] =>
    let A ← readTy a
    let B ← readTy b
    let u ← tm x
    let v ← tm y
    let lhs ← tm (mkApp f x)
    let rhs ← term (c.variable A) (readProp.underBinder f)
    return .eqSubst A u v (.eq B lhs.shift rhs) (← sub h (.eq A u v)) (.eqRefl B lhs)
  | some ``funext, #[a, m, f, g, h] =>
    let A ← readTy a
    let B ← resultTy m
    let u ← tm f
    let v ← tm g
    let p := CoreProp.eq B (.app u.shift (.var 0)) (.app v.shift (.var 0))
    return .funext A B u v (← sub h (.all A p))
  | n, _ =>
    -- Tactic-generated casesOn applications can have further proof arguments.
    if let .app f x := e then
      if n.isNone || n.any proofRule || [``Fin.elim0, ``Bool.casesOn, ``Bool.rec, ``Bool.recOn,
        ``Nat.rec, ``Nat.recOn, ``Nat.recAux, ``Eq.ndrec, ``Eq.rec].contains (n.getD .anonymous) then
        return ← eliminate next c depth f x
    if let .const name [] := e.getAppFn then
      let args := e.getAppArgs
      if args.any (fun x => x.consumeMData.getAppNumArgs ≥ 2) then
        if let some decl := (← get).source.definitions.find? (·.name == name) then
          if decl.levelParams.isEmpty && quantifiedEquality decl.type args.size then
            -- Inlining may saturate a partial recursor or discard an argument.
            -- Only specialize if every argument can stand alone as a data term.
            let terms? ← try pure (some (← args.mapM tm)) catch _ => pure none
            if let some terms := terms? then
              let (ty, v) ← specialize name [] #[] depth
              let d ← next {} v (← prop {} ty) (depth + 1)
              return terms.foldl CoreDeriv.forallElim d
    next c (← delta e depth) goal (depth + 1)

def readProof : Nat → Recur
  | 0 => fun _ _ _ _ => exhausted "proof depth"
  | fuel + 1 => fun c e p depth => do
    let d ← rule (readProof fuel) c (← strip e) p depth
    fit c d p

structure Lowered where
  statement : Statement
  proof : CoreDeriv
  deriving Repr

def lowerSnapshot (s : SourceSnapshot) (limits : Limits := {}) : Except Failure Lowered :=
  StateT.run' (s := {source := s, limits}) do
    let r ← readTarget
    let d ← readProof syntaxDepth {} s.target.value r.conclusion 0
    unless checkCore r.env [] [] d r.conclusion do unsupported "core rejected reconstructed derivation"
    return ⟨r, d⟩

def lower (name : Name) (limits : Limits := {}) :
    MetaM (Except Failure (SourceSnapshot × Lowered)) := do
  let env ← getEnv
  return do
    let s ← snapshot env name limits
    return (s, ← lowerSnapshot s limits)

end Lean2ZFC.Source
