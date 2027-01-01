import Lean2ZFC.Build.Library
import Lean2ZFC.Compile.Unfold
import Lean2ZFC.PureZFC.Sound

/-!
# The compiler (untrusted)

`compile` turns a `ZLeanCore` derivation into a `PureZFC` certificate. Its output is only ever
accepted after `checkZFC` has checked it against the independently computed statement, see
`certify` below and `docs/SPECIFICATION.md` §3.3.

Overview:
* For every type `A` that occurs, a set `Y_A` with `DenotesType A Y_A` is fixed once, on the outside.
* `value` proves for a term `t : A` that it has exactly one value and that this value lies in `Y_A`.
* `convImp`, `propImp` turn conversions into implications between translated formulas.
* `congr` lifts such implications through arbitrary formulas; with the leaf "`w = a` iff `w` is the
  value of `u`" it is also the substitution lemma.
* `deriv` follows the derivation rules.
-/

namespace Lean2ZFC.ZLeanCore

open PureZFC Build

/-- Facts about the set `set` interpreting a type `A`. -/
structure TyInfo where
  set : Nat
  /-- `DenotesType A set` -/
  den : Thm
  /-- `∀ Y, DenotesType A Y → Y = set` -/
  uniq : Thm
  /-- The defining property of the set in terms of the sets of the component types. -/
  shape : Thm

structure Ctx where
  types : List (CoreTy × TyInfo) := []
  /-- Variables, innermost first: type, first-order name, and a proof of `name ∈ Y_type`. -/
  vars : List (CoreTy × Nat × Thm) := []
  hyps : List CoreProp := []
  thms : List (String × CoreProp × CoreDeriv) := []

namespace Ctx

def env (c : Ctx) : Nat → Nat := fun i => ((c.vars[i]?).map (·.2.1)).getD 0
def tys (c : Ctx) : List CoreTy := c.vars.map (·.1)

def ty (c : Ctx) (A : CoreTy) : M TyInfo :=
  match c.types.lookup A with
  | some i => return i
  | none => throw s!"compile: type {repr A} was not prepared"

def push (c : Ctx) (A : CoreTy) (x : Nat) (mem : Thm) : Ctx :=
  { c with vars := (A, x, mem) :: c.vars, hyps := c.hyps.map CoreProp.shift }

end Ctx

/-! ### Predicates passed to library schemas: arguments are the indices `0, 1, …` -/

def valPred (c : Ctx) (t : CoreTm) : Nat × Formula := (1, DenotesVal (up 1 c.env) t 0)
def bodyPred (c : Ctx) (t : CoreTm) : Nat × Formula := (2, DenotesVal (cons 0 (up 2 c.env)) t 1)
def typePred (A : CoreTy) : Nat × Formula := (1, DenotesType A 0)
def inTypePred (A : CoreTy) : Nat × Formula := (1, InType A 0)
def truthPred (c : Ctx) (φ : CoreProp) : Nat × Formula := (1, Truth (cons 0 (up 1 c.env)) φ)

/-- Open `t : ∃ y, T y ∧ y ∈ Y ∧ ∀ z, T z → z = y`. -/
def openVal (t : Thm) (k : (a : Nat) → (isVal mem uniq : Thm) → M Thm) : M Thm :=
  exE t fun a h => do
    let r ← andR h
    k a (← andL h) (← andL r) (← andR r)

/-! ### Types -/

/-- `∀ x, InType A x ↔ x ∈ Y_A`, at `x`. -/
def guardAt (c : Ctx) (A : CoreTy) (x : Nat) : M Thm := do
  let i ← c.ty A
  use "guard" [typePred A] [i.set, x] [i.den, i.uniq]

def guardAll (c : Ctx) (A : CoreTy) : M Thm := allI (guardAt c A)

/-- `x ∈ Y_A` from the hypothesis `InType A x`. -/
def memOfGuard (c : Ctx) (A : CoreTy) (x : Nat) : M Thm := do
  mp (← andL (← guardAt c A x)) (← hyp (InType A x))

/-- Run `k` in the context extended by `x : A`, assuming only `InType A x`. Inside, membership is a
plain hypothesis `x ∈ Y_A`, which keeps sequents small; it is cut at the end. -/
def withVar (c : Ctx) (A : CoreTy) (x : Nat) (k : Ctx → M Thm) : M Thm := do
  let mem : Formula := .mem x (← c.ty A).set
  let r ← k (c.push A x (← hyp mem))
  if r.hyps.contains mem then mp (← impI mem r) (← memOfGuard c A x) else return r

/-! ### Values of terms -/

/-- The sets for `Nat`, `C`, `C → C`, `Nat → C → C`, and the shapes of all but the second. -/
structure RecTypes where
  sets : List Nat
  shapes : List Thm

def recTypes (c : Ctx) (C : CoreTy) : M RecTypes := do
  let n ← c.ty .nat
  let f ← c.ty (.fn C C)
  let g ← c.ty (.fn .nat (.fn C C))
  return ⟨[n.set, (← c.ty C).set, f.set, g.set], [n.shape, f.shape, g.shape]⟩

/-- Largest free variable of a term, plus one. -/
def CoreTm.bound : CoreTm → Nat
  | .var i => i + 1
  | .emptyElim _ t => t.bound
  | .unit | .bfalse | .btrue | .zero | .const _ => 0
  | .succ t => t.bound
  | .natRec _ z s n => max z.bound (max s.bound n.bound)
  | .lam _ t => t.bound - 1
  | .app t u => max t.bound u.bound
  | .boolIf _ a b c => max a.bound (max b.bound c.bound)

/-- Number of variables that must be in scope to talk about `t`. Proving facts about `t` at this
depth lets all later uses share them. -/
def Ctx.scope (c : Ctx) (t : CoreTm) : Nat :=
  let types := c.types.foldl (fun n i => max n (i.2.set + 1)) 0
  ((c.vars.take t.bound).map (·.2.1 + 1)).foldl max types

mutual

/-- `t : A` has exactly one value, and it lies in `Y_A`. -/
partial def value (c : Ctx) (t : CoreTm) : M (CoreTy × Thm) := do
  let d ← Build.depth
  atDepth (min d (c.scope t)) (value' c t)

/-- `∀ x ∈ Y_A, …` the value of `t` at `x` exists uniquely, and lies in its type. -/
partial def bodyValue (c : Ctx) (A : CoreTy) (t : CoreTm) : M Thm := do
  let mem (x : Nat) : M Formula := return .mem x (← c.ty A).set
  allI fun x => do
    let (_, r) ← value (c.push A x (← hyp (← mem x))) t
    impI (← mem x) r

partial def value' (c : Ctx) : CoreTm → M (CoreTy × Thm)
  | .var i => do
    let some (A, x, mem) := c.vars[i]? | throw s!"compile: unbound variable {i}"
    return (A, ← use "var_val" [] [x, (← c.ty A).set] [mem])
  | .emptyElim C t => do
    let (A, h) ← value c t
    let e ← c.ty A
    return (C, ← use "elim_val" [valPred c t] [e.set, (← c.ty C).set] [e.shape, h])
  | .unit => do
    let i ← c.ty .unit
    return (.unit, ← use "unit_val" [] [i.set] [i.shape])
  | .bfalse => do
    let i ← c.ty .bool
    return (.bool, ← use "false_val" [] [i.set] [i.shape])
  | .btrue => do
    let i ← c.ty .bool
    return (.bool, ← use "true_val" [] [i.set] [i.shape])
  | .lam A t => do
    let some B := inferTm [] (A :: c.tys) t | throw "compile: ill-typed function body"
    let a ← c.ty A
    let b ← c.ty B
    let f ← c.ty (.fn A B)
    return (.fn A B, ← use "lam_val" [typePred A, bodyPred c t] [a.set, b.set, f.set]
      [f.shape, a.den, a.uniq, ← bodyValue c A t])
  | .app t u => do
    let (F, ht) ← value c t
    let .fn A B := F | throw "compile: application of a non-function"
    let (_, hu) ← value c u
    let f ← c.ty F
    return (B, ← use "app_val" [valPred c t, valPred c u] [(← c.ty A).set, (← c.ty B).set, f.set]
      [f.shape, ht, hu])
  | .boolIf C t0 t1 tb => do
    let (_, h0) ← value c t0
    let (_, h1) ← value c t1
    let (_, hb) ← value c tb
    return (C, ← use "ite_val" [valPred c t0, valPred c t1, valPred c tb]
      [(← c.ty .bool).set, (← c.ty C).set] [hb, h0, h1])
  | .zero => do
    let i ← c.ty .nat
    return (.nat, ← use "zero_val" [] [i.set] [i.shape])
  | .succ t => do
    let (_, h) ← value c t
    let i ← c.ty .nat
    return (.nat, ← use "succ_val" [valPred c t] [i.set] [i.shape, h])
  | .natRec C z s n => do
    let (_, hz) ← value c z
    let (_, hs) ← value c s
    let (_, hn) ← value c n
    let r ← recTypes c C
    return (C, ← use "rec_val" [valPred c z, valPred c s, valPred c n] r.sets
      (r.shapes ++ [hz, hs, hn]))
  | .const n => throw s!"compile: constant {n} was not unfolded"

end

/-- Fix sets for the given types, which must be listed after their components. -/
def withTypes (c : Ctx) : List CoreTy → (Ctx → M Thm) → M Thm
  | [], k => k c
  | A :: As, k =>
    if (c.types.lookup A).isSome then withTypes c As k else do
      let base (ex uniq : String) : M Thm := do
        exE (← use ex [] [] []) fun Y h => do
          let u ← allI fun Y' => do
            let φ := DenotesType A Y'
            impI φ (← use uniq [] [Y, Y'] [h, ← hyp φ])
          withTypes { c with types := (A, ⟨Y, h, u, h⟩) :: c.types } As k
      match A with
      | .empty | .fin 0 => base "empt_ex" "empt_uniq"
      | .fin (n+1) => do
        let (_, val) ← value c (Nat.repeat CoreTm.succ (n+1) .zero)
        openVal val fun Y den _ uniq =>
          withTypes { c with types := (A, ⟨Y, den, uniq, den⟩) :: c.types } As k
      | .unit => base "one_ex" "one_uniq"
      | .bool => base "two_ex" "two_uniq"
      | .nat => base "omega_ex" "omega_uniq"
      | .fn B C => do
        let b ← c.ty B
        let d ← c.ty C
        exE (← use "funSp_ex" [] [b.set, d.set] []) fun F h => do
          let den ← use "fn_den" [typePred B, typePred C] [b.set, d.set, F] [b.den, d.den, h]
          let uniq ← use "fn_uniq" [typePred B, typePred C] [b.set, d.set, F] [b.uniq, d.uniq, h]
          withTypes { c with types := (A, ⟨F, den, uniq, h⟩) :: c.types } As k

/-! ### Congruence -/

/-- Proves `φ → ψ` for the pairs it knows about. -/
abbrev Leaf := Formula → Formula → M (Option Thm)

/-- From a proof `t` of some `φ`, prove `ψ`, where `φ` and `ψ` have the same shape and differ only
at leaves. A subformula of the second half of an implication may use the first half as a
hypothesis. -/
partial def congr (leaf : Leaf) (t : Thm) (ψ : Formula) : M Thm := do
  let ψ ← share ψ
  if t.concl == ψ then return t
  if let some l ← leaf t.concl ψ then return ← mp l t
  match t.concl, ψ with
  | .imp a _, .imp a' b' =>
    let ha ← congr leaf (← hyp a') a
    impI a' (← congr leaf (← mp t ha) b')
  | .all _, .all b => allI fun x => do congr leaf (← allE t x) (← inst b x)
  | φ, _ => throw s!"compile: formulas do not match:\n{repr φ}\n{repr ψ}"

/-- `congr` as an implication. -/
def congrImp (leaf : Leaf) (φ ψ : Formula) : M Thm := do
  impI φ (← labelled "congr" <| congr leaf (← hyp φ) ψ)

/-- Leaf for substitution: `w = a` versus "`w` is the value of `u`", where `a` is that value. -/
def substLeaf (c : Ctx) (u : CoreTm) (a : Nat) (isVal : Thm) (uniq : M Thm) : Leaf := fun φ ψ => do
  if let .eq w a' := φ then
    if a' == a && ψ == DenotesVal c.env u w then
      return some (← use "eq_leaf" [valPred c u] [a, w] [isVal])
  if let .eq w a' := ψ then
    if a' == a && φ == DenotesVal c.env u w then return some (← allE (← uniq) w)
  return none

def firstLeaf (leaves : List Leaf) : Leaf := fun φ ψ => do
  for l in leaves do
    if let some t ← l φ ψ then return some t
  return none

/-- Leaf given by a family of implications `T n → U n` (`fwd = true`) and `U n → T n`, where `n` is
one of the names introduced since `base`. -/
def nameLeaf (base : Nat) (T U : Nat → Formula) (k : (fwd : Bool) → Nat → M Thm) : Leaf :=
  fun φ ψ => do
    for i in [base:← Build.depth] do
      if φ == T i && ψ == U i then return some (← k true i)
      if φ == U i && ψ == T i then return some (← k false i)
    return none

def constLeaf (T U : Formula) (k : (fwd : Bool) → M Thm) : Leaf := fun φ ψ => do
  if φ == T && ψ == U then return some (← k true)
  if φ == U && ψ == T then return some (← k false)
  return none

/-! ### Conversions -/

def compose (f g : Thm) : M Thm := do
  let .imp φ _ := f.concl | throw "compile: compose"
  impI φ (← mp g (← mp f (← hyp φ)))

def pick (fwd : Bool) (iff : Thm) : M Thm := if fwd then andL iff else andR iff

/-- For `κ : t₁ ≡ t₂` and a name `y`, prove "`y` is the value of `t₁`" → "`y` is the value of `t₂`"
(or the converse if `fwd = false`). -/
partial def convImp (c : Ctx) (κ : TermConv) (fwd : Bool) (y : Nat) : M Thm := do
  let some (t₁, t₂, _) := inferConv [] c.tys κ | throw "compile: ill-typed conversion"
  let den (t : CoreTm) (y : Nat) := DenotesVal c.env t y
  let (φ, ψ) := if fwd then (den t₁ y, den t₂ y) else (den t₂ y, den t₁ y)
  if φ == ψ then return ← impI φ (← hyp φ)
  let base ← Build.depth
  let sub (κ : TermConv) : M Leaf := do
    let some (a, b, _) := inferConv [] c.tys κ | throw "compile: ill-typed conversion"
    return nameLeaf base (den a) (den b) (convImp c κ)
  match κ with
  | .cRefl _ => impI φ (← hyp φ)
  | .cSymm κ => convImp c κ (!fwd) y
  | .cTrans κ₁ κ₂ =>
    if fwd then compose (← convImp c κ₁ fwd y) (← convImp c κ₂ fwd y)
    else compose (← convImp c κ₂ fwd y) (← convImp c κ₁ fwd y)
  | .cCongEmptyElim _ κ => convImp c κ fwd y
  | .cCongApp κ₁ κ₂ => congrImp (firstLeaf [← sub κ₁, ← sub κ₂]) φ ψ
  | .cCongBoolIf _ κ₀ κ₁ κb => congrImp (firstLeaf [← sub κ₀, ← sub κ₁, ← sub κb]) φ ψ
  | .cCongLam A κ =>
    let some (a, b, _) := inferConv [] (A :: c.tys) κ | throw "compile: ill-typed conversion"
    -- the first new name `Y = base` is the domain, with `DenotesType A Y` and `x ∈ Y` as hypotheses
    let leaves (φ ψ : Formula) : M (Option Thm) := do
      let i ← c.ty A
      for x in [base + 1:← Build.depth] do
        let den (t : CoreTm) (y : Nat) := DenotesVal (cons x c.env) t y
        let k (fwd : Bool) (z : Nat) : M Thm := do
          let e ← mp (← allE i.uniq base) (← hyp (DenotesType A base))
          let mem ← eqSubst (.mem (x + 1) 0) base i.set e (← hyp (.mem x base))
          convImp (c.push A x mem) κ fwd z
        if let some t ← nameLeaf base (den a) (den b) k φ ψ then return some t
      return none
    congrImp leaves φ ψ
  | .cBeta A t u =>
    let i ← c.ty A
    let (_, hu) ← value c u
    openVal hu fun a isVal mem uniq => do
      let mid := DenotesVal (cons a c.env) t y
      let leaf := substLeaf c u a isVal (pure uniq)
      let h ← hyp φ
      let preds := [typePred A, bodyPred c t, valPred c u]
      let r ← if fwd then do
          congr leaf (← use "beta_fwd" preds [a, y] [uniq, h]) ψ
        else do
          let (.fn _ B, hL) ← value c (.lam A t) | throw "compile: beta"
          use "beta_bwd" preds [i.set, (← c.ty B).set, (← c.ty (.fn A B)).set, a, y]
            [hL, i.uniq, mem, isVal, ← bodyValue c A t, ← congr leaf h mid]
      impI φ r
  | .cIotaFalse C t₀ t₁ =>
    let (_, h) ← value c t₁
    pick fwd (← use "iota_false" [valPred c t₀, valPred c t₁] [(← c.ty C).set, y] [h])
  | .cIotaTrue C t₀ t₁ =>
    let (_, h) ← value c t₀
    pick fwd (← use "iota_true" [valPred c t₀, valPred c t₁] [(← c.ty C).set, y] [h])
  | .cCongSucc κ => do congrImp (← sub κ) φ ψ
  | .cCongNatRec _ κz κs κn => congrImp (firstLeaf [← sub κz, ← sub κs, ← sub κn]) φ ψ
  | .cIotaZero C z s =>
    let r ← recTypes c C
    pick fwd (← use "iota_zero" [valPred c z, valPred c s] (r.sets ++ [y])
      (r.shapes ++ [(← value c z).2, (← value c s).2]))
  | .cIotaSucc C z s n =>
    let r ← recTypes c C
    pick fwd (← use "iota_succ" [valPred c z, valPred c s, valPred c n] (r.sets ++ [y])
      (r.shapes ++ [(← value c z).2, (← value c s).2, (← value c n).2]))
  | .cDelta n => throw s!"compile: constant {n} was not unfolded"

/-- For `K : φ ≡ ψ`, prove `Truth φ → Truth ψ` (or the converse). -/
partial def propImp (c : Ctx) (K : PropConv) (fwd : Bool) : M Thm := do
  let some (a, b) := inferPConv [] c.tys K | throw "compile: ill-typed conversion"
  let (φ, ψ) := if fwd then (Truth c.env a, Truth c.env b) else (Truth c.env b, Truth c.env a)
  if φ == ψ then return ← impI φ (← hyp φ)
  let base ← Build.depth
  let sub (K : PropConv) : M Leaf := do
    let some (a, b) := inferPConv [] c.tys K | throw "compile: ill-typed conversion"
    return constLeaf (Truth c.env a) (Truth c.env b) (propImp c K)
  match K with
  | .fcRefl _ => impI φ (← hyp φ)
  | .fcSymm K => propImp c K (!fwd)
  | .fcTrans K₁ K₂ =>
    if fwd then compose (← propImp c K₁ fwd) (← propImp c K₂ fwd)
    else compose (← propImp c K₂ fwd) (← propImp c K₁ fwd)
  | .fcCongNot K => congrImp (← sub K) φ ψ
  | .fcCongBin _ K₁ K₂ => congrImp (firstLeaf [← sub K₁, ← sub K₂]) φ ψ
  | .fcCongQuant _ A K =>
    let some (a, b) := inferPConv [] (A :: c.tys) K | throw "compile: ill-typed conversion"
    let truth (φ : CoreProp) (x : Nat) := Truth (cons x c.env) φ
    congrImp (nameLeaf base (truth a) (truth b)
      (fun fwd x => withVar c A x fun c => propImp c K fwd)) φ ψ
  | .fcCongEq _ κ₁ κ₂ =>
    let leaf (κ : TermConv) : M Leaf := do
      let some (a, b, _) := inferConv [] c.tys κ | throw "compile: ill-typed conversion"
      return nameLeaf base (DenotesVal c.env a) (DenotesVal c.env b) (convImp c κ)
    congrImp (firstLeaf [← leaf κ₁, ← leaf κ₂]) φ ψ

/-! ### Derivations -/

/-- Types occurring in terms, propositions and derivations. -/
def CoreTm.types (Γ : List CoreTy) : CoreTm → List CoreTy
  | .var i => (Γ[i]?).toList
  | .emptyElim C t => .empty :: C :: t.types Γ
  | .unit => [.unit]
  | .bfalse => [.bool]
  | .btrue => [.bool]
  | .lam A t => ((inferTm [] (A :: Γ) t).map (CoreTy.fn A)).toList ++ A :: t.types (A :: Γ)
  | .app t u => t.types Γ ++ u.types Γ
  | .boolIf C a b c => .bool :: C :: a.types Γ ++ b.types Γ ++ c.types Γ
  | .const _ => []
  | .zero => [.nat]
  | .succ t => .nat :: t.types Γ
  | .natRec C z s n => .fn .nat (.fn C C) :: z.types Γ ++ s.types Γ ++ n.types Γ

def CoreProp.types (Γ : List CoreTy) : CoreProp → List CoreTy
  | .top => []
  | .bot => []
  | .not φ => φ.types Γ
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.types Γ ++ ψ.types Γ
  | .all A φ | .ex A φ => A :: φ.types (A :: Γ)
  | .eq A t u => A :: t.types Γ ++ u.types Γ

def TermConv.types (Γ : List CoreTy) : TermConv → List CoreTy
  | .cRefl t => t.types Γ
  | .cSymm κ => κ.types Γ
  | .cTrans κ₁ κ₂ => κ₁.types Γ ++ κ₂.types Γ
  | .cCongEmptyElim C κ => .empty :: C :: κ.types Γ
  | .cCongLam A κ =>
    ((inferConv [] (A :: Γ) κ).map fun r => CoreTy.fn A r.2.2).toList ++ A :: κ.types (A :: Γ)
  | .cCongApp κ₁ κ₂ => κ₁.types Γ ++ κ₂.types Γ
  | .cCongBoolIf C a b c => .bool :: C :: a.types Γ ++ b.types Γ ++ c.types Γ
  | .cBeta A t u => (CoreTm.app (.lam A t) u).types Γ ++ (t.subst0 u).types Γ
  | .cIotaFalse C a b | .cIotaTrue C a b => .bool :: C :: a.types Γ ++ b.types Γ
  | .cDelta _ => []
  | .cCongSucc κ => .nat :: κ.types Γ
  | .cCongNatRec C a b c => .fn .nat (.fn C C) :: a.types Γ ++ b.types Γ ++ c.types Γ
  | .cIotaZero C z s => .fn .nat (.fn C C) :: z.types Γ ++ s.types Γ
  | .cIotaSucc C z s n => .fn .nat (.fn C C) :: z.types Γ ++ s.types Γ ++ n.types Γ

def PropConv.types (Γ : List CoreTy) : PropConv → List CoreTy
  | .fcRefl φ => φ.types Γ
  | .fcSymm K | .fcCongNot K => K.types Γ
  | .fcTrans K₁ K₂ | .fcCongBin _ K₁ K₂ => K₁.types Γ ++ K₂.types Γ
  | .fcCongQuant _ A K => A :: K.types (A :: Γ)
  | .fcCongEq A κ₁ κ₂ => A :: κ₁.types Γ ++ κ₂.types Γ

def CoreDeriv.types (Γ : List CoreTy) : CoreDeriv → List CoreTy
  | .hyp _ | .trueIntro | .thmRef _ | .boolNe => []
  | .falseElim φ d | .orIntroL φ d | .orIntroR φ d | .impIntro φ d | .notIntro φ d =>
    φ.types Γ ++ d.types Γ
  | .andElimL d | .andElimR d => d.types Γ
  | .andIntro d e | .impElim d e | .iffIntro d e | .iffElimL d e | .iffElimR d e | .notElim d e
  | .existsElim d e => d.types Γ ++ e.types Γ
  | .orElim d a b => d.types Γ ++ a.types Γ ++ b.types Γ
  | .forallIntro A d => A :: d.types (A :: Γ)
  | .forallElim d t => d.types Γ ++ t.types Γ
  | .existsIntro A φ t d => A :: φ.types (A :: Γ) ++ t.types Γ ++ d.types Γ
  | .em φ => φ.types Γ
  | .emptyInd φ t => .empty :: φ.types Γ ++ t.types Γ
  | .boolInd φ a b t => .bool :: φ.types (.bool :: Γ) ++ a.types Γ ++ b.types Γ ++ t.types Γ
  | .natInd φ a b t => .nat :: φ.types (.nat :: Γ) ++ a.types Γ ++ b.types Γ ++ t.types Γ
  | .eqRefl A t => A :: t.types Γ
  | .eqSubst A t u φ d e =>
    A :: t.types Γ ++ u.types Γ ++ φ.types (A :: Γ) ++ d.types Γ ++ e.types Γ
  | .funext A B f g d => .fn A B :: f.types Γ ++ g.types Γ ++ d.types Γ
  | .conv K d => K.types Γ ++ d.types Γ

/-- `A` and its components, components first. -/
def CoreTy.closure : CoreTy → List CoreTy
  | .fin (n+1) => [.nat, .fin (n+1)]
  | .fn A B => A.closure ++ B.closure ++ [.fn A B]
  | A => [A]

/-- Open the unique value `a` of `u : A`; `k` also gets the substitution leaf for `u` and `a`. -/
def withValue (c : Ctx) (u : CoreTm) (k : (A : CoreTy) → (a : Nat) → (mem : Thm) → Leaf → M Thm) :
    M Thm := do
  let (A, hu) ← value c u
  openVal hu fun a isVal mem uniq => k A a mem (substLeaf c u a isVal (pure uniq))

/-- From `h : Truth φ[k]` for a constant `k`, prove `∀ x, x = k → Truth φ[x]`; the lemma `uniq`
says that `k` has at most one value. -/
def constCase (c : Ctx) (φ : CoreProp) (k : CoreTm) (uniq : String) (h : Thm) : M Thm :=
  allI fun x => do
    let den := DenotesVal c.env k x
    let isVal ← hyp den
    let u : M Thm := allI fun z => do
      let dz := DenotesVal c.env k z
      impI dz (← use uniq [] [x, z] [isVal, ← hyp dz])
    impI den (← labelled "congr" <| congr (substLeaf c k x isVal u) h (Truth (cons x c.env) φ))

/-- Returns the proposition proved and a proof of its translation. -/
partial def deriv (c : Ctx) (d : CoreDeriv) : M (CoreProp × Thm) := do
  let truth (φ : CoreProp) := Truth c.env φ
  let bad {α : Type} (s : String) : M α := throw s!"compile: malformed derivation ({s})"
  match d with
  | .hyp h =>
    let some φ := c.hyps[h]? | bad "hyp"
    return (φ, ← hyp (truth φ))
  | .trueIntro => return (.top, ← impI .bot (← hyp .bot))
  | .falseElim φ d => return (φ, ← exFalso (truth φ) (← deriv c d).2)
  | .andIntro d e =>
    let (φ, d) ← deriv c d
    let (ψ, e) ← deriv c e
    return (.and φ ψ, ← andI d e)
  | .andElimL d =>
    let (.and φ _, d) ← deriv c d | bad "andElimL"
    return (φ, ← andL d)
  | .andElimR d =>
    let (.and _ ψ, d) ← deriv c d | bad "andElimR"
    return (ψ, ← andR d)
  | .orIntroL ψ d =>
    let (φ, d) ← deriv c d
    return (.or φ ψ, ← orL d (truth ψ))
  | .orIntroR φ e =>
    let (ψ, e) ← deriv c e
    return (.or φ ψ, ← orR (truth φ) e)
  | .orElim d a b =>
    let (_, d) ← deriv c d
    let (.imp _ χ, a) ← deriv c a | bad "orElim"
    let (_, b) ← deriv c b
    return (χ, ← orE d (mp a) (mp b))
  | .impIntro φ d =>
    let (ψ, d) ← deriv { c with hyps := φ :: c.hyps } d
    return (.imp φ ψ, ← impI (truth φ) d)
  | .impElim d e =>
    let (.imp _ ψ, d) ← deriv c d | bad "impElim"
    return (ψ, ← mp d (← deriv c e).2)
  | .iffIntro d e =>
    let (.imp φ ψ, d) ← deriv c d | bad "iffIntro"
    return (.iff φ ψ, ← andI d (← deriv c e).2)
  | .iffElimL d e =>
    let (.iff _ ψ, d) ← deriv c d | bad "iffElimL"
    return (ψ, ← mp (← andL d) (← deriv c e).2)
  | .iffElimR d e =>
    let (.iff φ _, d) ← deriv c d | bad "iffElimR"
    return (φ, ← mp (← andR d) (← deriv c e).2)
  | .notIntro φ d =>
    let (_, d) ← deriv { c with hyps := φ :: c.hyps } d
    return (.not φ, ← impI (truth φ) d)
  | .notElim d e => return (.bot, ← mp (← deriv c d).2 (← deriv c e).2)
  | .forallIntro A d =>
    let some φ := goal c (.forallIntro A d) | bad "forallIntro"
    let t ← allI fun x => do
      impI (InType A x) (← withVar c A x fun c => return (← deriv c d).2)
    return (φ, t)
  | .forallElim d u =>
    let (.all _ φ, h) ← deriv c d | bad "forallElim"
    if let .var i := u then
      let some (A, x, mem) := c.vars[i]? | bad "forallElim variable"
      let guardProof ← mp (← andR (← guardAt c A x)) mem
      return (φ.subst0 u, ← mp (← allE h x) guardProof)
    let t ← withValue c u fun A a mem leaf => do
      let r ← mp (← allE h a) (← mp (← andR (← guardAt c A a)) mem)
      labelled "congr" <| congr leaf r (truth (φ.subst0 u))
    return (φ.subst0 u, t)
  | .existsIntro A φ u d =>
    let (_, h) ← deriv c d
    let t ← withValue c u fun _ a mem leaf => do
      let r ← labelled "congr" <| congr leaf h (Truth (cons a c.env) φ)
      exI (truth (.ex A φ)) [a] [← mp (← andR (← guardAt c A a)) mem, r]
    return (.ex A φ, t)
  | .existsElim d e =>
    let (_, h) ← deriv c d
    let (.all _ (.imp _ χ), g) ← deriv c e | bad "existsElim"
    let some χ := χ.lower? | bad "existsElim"
    return (χ, ← exE h fun x h => do mp (← mp (← allE g x) (← andL h)) (← andR h))
  | .em φ =>
    let n : Formula := .neg (truth φ)
    return (.or φ (.not φ), ← impI n (← hyp n))
  | .emptyInd φ u =>
    let t ← withValue c u fun A a mem _ => do
      exFalso (truth φ) (← mp (← allE (← c.ty A).shape a) mem)
    return (φ, t)
  | .boolInd φ d0 d1 u =>
    let (_, h0) ← deriv c d0
    let (_, h1) ← deriv c d1
    let i ← c.ty .bool
    let c0 ← constCase c φ .bfalse "empt_uniq" h0
    let c1 ← constCase c φ .btrue "one_uniq" h1
    let t ← withValue c u fun _ a mem leaf => do
      let r ← use "two_ind" [truthPred c φ] [i.set, a] [i.shape, mem, c0, c1]
      labelled "congr" <| congr leaf r (truth (φ.subst0 u))
    return (φ.subst0 u, t)
  | .boolNe =>
    let φ := truth (.eq .bool .bfalse .btrue)
    return (.not (.eq .bool .bfalse .btrue), ← impI φ (← use "two_ne" [] [] [← hyp φ]))
  | .natInd φ d0 dS u =>
    let (_, h0) ← deriv c d0
    let (_, hS) ← deriv c dS
    let i ← c.ty .nat
    let c0 ← constCase c φ .zero "empt_uniq" h0
    -- `∀ n ∈ N, φ[n] → ∀ s, s = n ∪ {n} → φ[s]`
    let cS ← allI fun n => do
      let mem ← hyp (.mem n i.set)
      let r ← mp (← mp (← allE hS n) (← mp (← andR (← guardAt c .nat n)) mem))
        (← hyp (Truth (cons n c.env) φ))
      let r ← allI fun s => do
        let isSucc ← hyp (.isSucc s n)
        -- `s` is the value of `succ (var 0)` where variable 0 is `n`
        let c' := c.push .nat n mem
        let t : CoreTm := .succ (.var 0)
        let isVal ← exI (DenotesVal c'.env t s) [n] [← eqRefl n, isSucc]
        let leaf := substLeaf c' t s isVal do
          use "val_uniq" [valPred c' t] [i.set, s] [(← value c' t).2, isVal]
        impI (.isSucc s n) (← labelled "congr" <| congr leaf r (Truth (cons s c.env) φ))
      impI (.mem n i.set) (← impI (Truth (cons n c.env) φ) r)
    let t ← withValue c u fun _ a mem leaf => do
      let r ← use "nat_ind" [truthPred c φ] [i.set, a] [i.shape, mem, c0, cS]
      labelled "congr" <| congr leaf r (truth (φ.subst0 u))
    return (φ.subst0 u, t)
  | .eqRefl A u =>
    let (_, hu) ← value c u
    let φ := truth (.eq A u u)
    return (.eq A u u, ← openVal hu fun a isVal _ _ => do exI φ [a] [isVal, isVal])
  | .eqSubst A u₁ u₂ φ d e =>
    let (_, hd) ← deriv c d
    let (_, he) ← deriv c e
    let Y := (← c.ty A).set
    let goal := truth (φ.subst0 u₂)
    let t ← exE hd fun y h => do
      let leaf (u : CoreTm) (isVal : Thm) : Leaf := substLeaf c u y isVal do
        use "val_uniq" [valPred c u] [Y, y] [(← value c u).2, isVal]
      let mid := Truth (cons y c.env) φ
      let r ← labelled "congr" <| congr (leaf u₁ (← andL h)) he mid
      labelled "congr" <| congr (leaf u₂ (← andR h)) r goal
    return (φ.subst0 u₂, t)
  | .funext A B f g d =>
    let F := CoreTy.fn A B
    let i ← c.ty F
    let t ← use "funext_val" [inTypePred A, valPred c f, valPred c g]
      [(← c.ty A).set, (← c.ty B).set, i.set]
      [i.shape, ← guardAll c A, (← value c f).2, (← value c g).2, (← deriv c d).2]
    return (.eq F f g, t)
  | .conv K d =>
    let (_, h) ← deriv c d
    let some (_, ψ) := inferPConv [] c.tys K | bad "conv"
    return (ψ, ← mp (← propImp c K true) h)
  | .thmRef n =>
    let some (φ, d) := c.thms.lookup n | bad s!"unknown theorem {n}"
    let key := "theorem " ++ n
    let t ← match (← get).closed[key]? with
      | some t => pure t
      | none =>
        let t ← atDepth 0 (closedDeriv c.thms φ d)
        modify fun s => { s with closed := s.closed.insert key t }
        pure t
    return (φ, t)
where
  /-- The proposition proved by `d`, needed only for the binder of `forallIntro`. -/
  goal (c : Ctx) (d : CoreDeriv) : Option CoreProp :=
    inferDeriv (c.thms.map fun (n, φ, d) => .thm ⟨n, φ, d⟩) c.tys c.hyps d
  /-- Prove a closed statement at depth 0. -/
  closedDeriv (thms : List (String × CoreProp × CoreDeriv)) (φ : CoreProp) (d : CoreDeriv) :
      M Thm := do
    let types := (φ.types [] ++ d.types []).flatMap CoreTy.closure
    withTypes { thms } types fun c => return (← deriv c d).2

/-! ### Entry points -/

/-- The derivation of `closeProp Γ Ξ φ` obtained from a derivation of `Γ; Ξ ⊢ φ`. -/
def closeDeriv (Γ : List CoreTy) (Ξ : List CoreProp) (d : CoreDeriv) : CoreDeriv :=
  Γ.foldl (fun d A => .forallIntro A d) (Ξ.foldl (fun d h => .impIntro h d) d)

structure Output where
  statement : Formula
  cert : ZFCCert

/-- Compile a derivation of `Γ; Ξ ⊢ φ` in `E`. The input should satisfy `checkCoreEnv` and
`checkCore`. The certificates produced so far never need the Axiom of Choice. -/
def compile (_policy : ChoicePolicy) (E : CoreEnv) (Γ : List CoreTy) (Ξ : List CoreProp)
    (d : CoreDeriv) (φ : CoreProp) : Except String Output := do
  let D := E.defs
  let thms := E.filterMap fun
    | .thm t => some (t.name, t.stmt.unfold D, t.proof.unfold D)
    | .const _ => none
  let ψ := (closeProp Γ Ξ φ).unfold D
  let (statement, cert) ← runClosed (deriv.closedDeriv thms ψ ((closeDeriv Γ Ξ d).unfold D))
  return { statement, cert }

/-- Compile and accept only what `checkZFC` confirms: the three conditions of
`docs/SPECIFICATION.md` §3.3. The statement is computed from the input, not taken from the
compiler. -/
def certify (policy : ChoicePolicy) (E : CoreEnv) (Γ : List CoreTy) (Ξ : List CoreProp)
    (d : CoreDeriv) (φ : CoreProp) : Except String Output := do
  unless checkCoreEnv E do throw "certify: the environment is not well-formed"
  unless checkCore E Γ Ξ d φ do throw "certify: the derivation does not prove the statement"
  let out ← compile policy E Γ Ξ d φ
  let statement := closeAllParams E Γ Ξ φ
  if checkZFC policy out.cert statement then return { statement, cert := out.cert }
  let reason := match checkZFCDiag policy out.cert statement with
    | .ok _ => ""
    | .error e => s!": {repr e}"
  throw s!"certify: the certificate was rejected{reason}"

/-- **What an accepted run means**: the translated statement is a theorem of `PureZF`
resp. `PureZFC`. The proof does not depend on `compile` being correct. -/
theorem certify_sound {policy : ChoicePolicy} {E : CoreEnv} {Γ : List CoreTy} {Ξ : List CoreProp}
    {d : CoreDeriv} {φ : CoreProp} {out : Output} (h : certify policy E Γ Ξ d φ = .ok out) :
    out.statement = closeAllParams E Γ Ξ φ ∧
      Derivable (theoryOf policy) (closeAllParams E Γ Ξ φ) := by
  unfold certify at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i hz
  cases h
  exact ⟨rfl, checkZFC_sound _ _ _ hz⟩

end Lean2ZFC.ZLeanCore
