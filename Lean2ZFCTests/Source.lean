import Lean2ZFC.Source.Command
import Lean2ZFCTests.Examples
import Lean2ZFCTests.PureZFC

/-! Source-to-ZF tests, including the roadmap rejection cases 4 and 5. -/

namespace Lean2ZFC.Source.Tests
open Lean ZLeanCore Examples

-- No theorem name dispatch. A different definition, and two type arguments to
-- the same universe-polymorphic helper in a single theorem.
def keep (b : Bool) : Bool := b
theorem specialized (b : Bool) (n : Nat) :
    keep (@id.{1} Bool b) = b ∧ @id.{1} Nat n = n := ⟨rfl, rfl⟩

theorem premise (x : Bool) (h : x = true) : x = true := h
theorem binders (x : Bool) (h : x = true) (_y : Unit) : true = x := Eq.symm h
theorem ex (x : Bool) : ∃ y : Bool, x = y := ⟨x, rfl⟩
theorem flip (a b : Bool) (h : a = b ∨ b = a) : b = a :=
  Or.elim h (fun u => u.symm) (fun u => u)
theorem pair (a : Bool) (h : True ∧ a = true) : a = true := h.right
theorem iffSelf (a : Bool) : a = true ↔ a = true := ⟨fun h => h, fun h => h⟩
theorem absurd (h : False) : false = true := False.elim h
theorem different : false ≠ true := Bool.false_ne_true
theorem unitEq : () = () := rfl
theorem select (a : Bool) : Bool.rec (motive := fun _ => Bool) a false false = a := rfl
theorem recZero (a : Nat) : Nat.rec (motive := fun _ => Nat) a (fun _ x => Nat.succ x) 0 = a := rfl
theorem otherAddition (x y : Nat) : @HAdd.hAdd Nat Nat Nat ⟨fun _ b => b⟩ x y = y := rfl
theorem otherProduct (x y : Nat) : @HMul.hMul Nat Nat Nat ⟨fun a _ => a⟩ x y = x := rfl
theorem rewriteForward (x y : Bool) (h : x = y) (hx : x = true) : y = true :=
  Eq.mp (congrArg (fun b => b = true) h) hx
theorem rewriteBackward (x y : Bool) (h : x = y) (hy : y = true) : x = true :=
  Eq.mpr (congrArg (fun b => b = true) h) hy
theorem viaLemma (n : Nat) : 0 + n = n := Nat.zero_add n
theorem contradiction (b : Bool) (h : ¬ (b = true)) (e : b = true) : False := h e
theorem specializeAll (h : ∀ b : Bool, b = true → True) : True := h true rfl
theorem useExists (h : ∃ b : Bool, b = true) : True :=
  Exists.elim h (fun _ _ => True.intro)
theorem useIff (a : Bool) (h : a = true ↔ True) : a = true := h.mpr True.intro
theorem boolCases (b : Bool) : b = false ∨ b = true :=
  Bool.rec (motive := fun t => t = false ∨ t = true) (.inl rfl) (.inr rfl) b
theorem excluded (b : Bool) : b = true ∨ ¬ (b = true) := Classical.em _

-- Unsupported sources, including dependencies in proofs of otherwise supported statements.
inductive PSet : Type 1 where
  | mk (A : Type) (f : A → PSet)

theorem large (x : PSet) : x = x := rfl
theorem extensionalProp : True = True := propext Iff.rfl
theorem indirect : True := Eq.mp extensionalProp True.intro
theorem native : (1 : Nat) = 1 := by native_decide

-- Older kernels used this primitive. The pinned kernel creates a local
-- axiom instead, exercised by the actual native_decide declaration above.
#guard forbidden `Lean.ofReduceBool
#guard forbidden `sorryAx

def grow : (n : Nat) → (A : Type) → A → Nat
  | 0, _, _ => 0
  | n+1, A, x => grow n (A × A) (x, x)

theorem growing (n : Nat) : grow n Bool true = grow n Bool true := rfl

private def positive (n : Name) : MetaM (SourceSnapshot × Lowered) := do
  match ← lower n with
  | .error e => throwError "expected to lower {n}, got {toString e}"
  | .ok (s, r) =>
    unless checkCorrespondence s n r.statement.env [] [] r.statement.conclusion do
      throwError "correspondence failed for {n}"
    return (s, r)

private def reject (n : Name) (limits : Limits := {}) (budget : Option String := none) :
    MetaM Unit := do
  match ← lower n limits with
  | .ok _ => throwError "unexpectedly lowered {n}"
  | .error (.resourceLimitReached k) =>
    if let some want := budget then
      unless k == want do throwError "expected {want} for {n}, got {k}"
  | .error (.unsupportedFeature why) =>
    if let some want := budget then throwError "expected {want} for {n}, got {why}"

#eval show MetaM Unit from do
  for n in [``specialized, ``binders, ``ex, ``flip, ``pair, ``iffSelf, ``absurd, ``contradiction,
            ``specializeAll, ``useExists, ``useIff, ``boolCases, ``excluded, ``rewriteForward, ``rewriteBackward,
            ``different, ``unitEq, ``select, ``recZero, ``viaLemma, ``Nat.add_zero, ``Nat.add_succ] do
    discard <| positive n
  let (_, other) ← positive ``otherAddition
  unless other.statement.conclusion ==
      .all .nat (.all .nat (.eq .nat (.var 0) (.var 0))) do
    throwError "addition instance was ignored"
  let (_, product) ← positive ``otherProduct
  unless product.statement.conclusion ==
      .all .nat (.all .nat (.eq .nat (.var 1) (.var 1))) do
    throwError "multiplication instance was ignored"
  -- The actual core declarations use fixed arguments to induction and
  -- nested equality rewrites. Keep their large certificate runs separate.
  for n in [``Nat.add_assoc, ``Nat.add_comm, ``Nat.succ_add, ``Nat.add_right_comm,
            ``Nat.mul_zero, ``Nat.mul_succ, ``Nat.zero_mul, ``Nat.succ_mul, ``Nat.mul_comm] do
    discard <| positive n
  let (_, mul) ← positive ``Nat.mul_succ
  let step : CoreTm := .lam .nat (.lam .nat (Showcase.add (.var 0) (.var 3)))
  let expected : CoreTm := .lam .nat (.lam .nat (.natRec .nat .zero step (.var 0)))
  unless (mul.statement.env.findConst "Nat.mul").map (·.body) == some expected do
    throwError "multiplication must add the fixed factor to the recursive result"
  -- Bind the statement and the actual recursive body, including its IH index.
  for n in [``zero_add, ``Nat.zero_add] do
    let (_, r) ← positive n
    unless r.statement.conclusion == Showcase.zeroAddStmt &&
        r.statement.env.defs == [("Nat.add", .lam .nat (.lam .nat Showcase.addBody))] do
      throwError "unexpected translation of {n}"

#eval show MetaM Unit from do
  let n := ``myNot_myNot
  let (s, r) ← positive n
  let E := r.statement.env
  let p := r.statement.conclusion
  let stmt := closeAllParams E [] [] p
  unless s.target.type.equal (← getConstInfo n).type &&
      s.definitions.any (·.name == ``myNot) && s.definitions.any (·.name == `Lean2ZFC.Examples.myNot.match_1) do
    throwError "missing target or transitive definition"
  -- A valid proof of ∃ x, x = x cannot certify this declaration.
  unless PureZFC.checkZFC .zfOnly PureZFC.Tests.existsSelfCert PureZFC.Tests.existsSelf &&
      !PureZFC.checkZFC .zfOnly PureZFC.Tests.existsSelfCert stmt do
    throwError "wrong target statement"
  let fake := E.map fun _ => EnvEntry.const ⟨(``myNot).toString, .fn .bool .bool, .lam .bool (.var 0)⟩
  unless checkCoreEnv fake && wfProp fake [] p do throwError "ill-typed negative control"
  if checkCorrespondence s n fake [] [] p || checkCorrespondence s n E [] [] .top ||
      checkCorrespondence s n E [.bool] [] p || checkCorrespondence s n E [] [.top] p ||
      checkCorrespondence s ``empty_fn_ext E [] [] p then
    throwError "spoofed name, context, conclusion or definition"
  -- True has an easy derivation. It should still be rejected before compilation.
  if (certifySource s n ⟨r.statement.defs, .top⟩ .trueIntro).toOption.isSome then
    throwError "accepted True for a different declaration"
  let (s, r) ← positive ``premise
  let .all a (.imp _ q) := r.statement.conclusion | throwError "bad premise test"
  if checkCorrespondence s ``premise r.statement.env [] [] (.all a q) then
    throwError "accepted a dropped premise"

#eval show MetaM Unit from do
  for n in [``large, ``extensionalProp, ``indirect, ``native, ``growing] do reject n
  for n in [``extensionalProp, ``indirect, ``native] do
    unless (snapshot (← getEnv) n matches .error (.unsupportedFeature _)) do
      throwError "expected dependency rejection during extraction of {n}"
  reject ``myNot_myNot {maxConvSteps := 0} (some "maxConvSteps")
  reject ``myNot_myNot {maxUnfoldDepth := 1} (some "maxUnfoldDepth")
  reject ``specialized {maxSpecializations := 2} (some "maxSpecializations")
  reject ``myNot_myNot {maxDeclarations := 0} (some "maxDeclarations")
  reject ``premise {maxNodes := 0} (some "maxNodes")

/-- error: UnsupportedFeature: forbidden dependency propext -/
#guard_msgs in
#zfc_certify indirect

#zfc_certify myNot_myNot
#zfc_certify empty_fn_ext
#zfc_certify zero_add

theorem applyRefl (f : Bool → Nat) (x : Bool) : f x = f x := rfl
theorem partialRec (n m : Nat) : n = n :=
  applyRefl (Bool.rec (motive := fun _ => Nat) n m) false

#zfc_certify partialRec

end Lean2ZFC.Source.Tests
