import Lean2ZFC.Source.Lists

/-! The first LeanZF experiment. The list laws are read from ordinary theorems
and compared with statements written by hand. -/
namespace Lean2ZFC.ListTests
open Lean Meta PureZFC PureZFC.Formula Lists

universe u v

/-! ## The signatures of the hol2lean pilot

Copied from `experiments/list-export/Signatures.lean` of that project. -/

def pilotAppendNil : Prop :=
  ∀ (α : Type u) [Nonempty α] (xs : List α), xs ++ [] = xs

def pilotAppendAssoc : Prop :=
  ∀ (α : Type u) [Nonempty α] (xs ys zs : List α),
    xs ++ (ys ++ zs) = (xs ++ ys) ++ zs

def pilotReverseAppend : Prop :=
  ∀ (α : Type u) [Nonempty α] (xs ys : List α),
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse

/-! ## Ordinary theorems -/

theorem append_nil (α : Type) (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem append_assoc (α : Type u) (xs ys zs : List α) : xs ++ (ys ++ zs) = (xs ++ ys) ++ zs :=
  (List.append_assoc xs ys zs).symm

theorem reverse_append (α : Type u) (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := List.reverse_append

theorem regroup (α : Type u) (xs ys zs : List α) :
    ((xs ++ ys) ++ (zs ++ [])).reverse = (zs.reverse ++ ys.reverse) ++ xs.reverse := by
  rw [append_nil_any, reverse_append, reverse_append, append_assoc]
where
  append_nil_any : zs ++ [] = zs := List.append_nil zs

theorem inhabited_append_nil (α : Type u) [Nonempty α] (xs : List α) : xs ++ [] = xs :=
  List.append_nil xs

theorem empty_reverse_append (α : Type u) (_ : α → False) (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := List.reverse_append

theorem flipped_assoc (α : Type) (a b c : List α) : (a ++ b) ++ c = a ++ (b ++ c) :=
  List.append_assoc a b c

theorem repeated (α : Type) (a b : List α) : a ++ (b ++ a) = (a ++ b) ++ a :=
  (List.append_assoc a b a).symm

#leanzf append_nil
#leanzf append_assoc
#leanzf reverse_append
#leanzf regroup
#leanzf inhabited_append_nil
#leanzf empty_reverse_append
#leanzf flipped_assoc
#leanzf repeated
#leanzf List.append_assoc

/-! ## What the statements say

The goals of the first three laws hold in a structure exactly when the closed
laws of `ZF/Lists.lean` do. With `statement_sat` this covers the formulas. -/

section
variable {M : Type} (E : M → M → Prop)

private def three (x y z : M) : Nat → M
  | 0 => x
  | 1 => y
  | _ => z

private theorem below_three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, i < 3 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2

example : Law.appendNil.goal.Holds E ↔ ZF.AppendNil E := by
  refine ⟨fun h N A xs hN hx => ?_, fun h N A ρ hN _ hl => ?_⟩
  · obtain ⟨w, ⟨_, e, rfl, he, hw⟩, k⟩ := h N A (fun _ => xs) hN trivial fun _ _ => hx
    exact ⟨w, ⟨e, he, hw⟩, k⟩
  · obtain ⟨w, ⟨e, he, hw⟩, k⟩ := h N A (ρ 0) hN (hl 0 (by decide))
    exact ⟨w, ⟨_, e, rfl, he, hw⟩, k⟩

example : Law.appendAssoc.goal.Holds E ↔ ZF.AppendAssoc E := by
  refine ⟨fun h N A xs ys zs hN hx hy hz => ?_, fun h N A ρ hN _ hl => ?_⟩
  · obtain ⟨w, ⟨_, u, rfl, ⟨_, _, rfl, rfl, hu⟩, hw⟩, v, _, ⟨_, _, rfl, rfl, hv⟩, rfl, k⟩ :=
      h N A (three xs ys zs) hN trivial (below_three hx hy hz)
    exact ⟨w, ⟨u, hu, hw⟩, v, hv, k⟩
  · obtain ⟨w, ⟨u, hu, hw⟩, v, hv, k⟩ := h N A (ρ 0) (ρ 1) (ρ 2) hN (hl 0 (by decide))
      (hl 1 (by decide)) (hl 2 (by decide))
    exact ⟨w, ⟨_, u, rfl, ⟨_, _, rfl, rfl, hu⟩, hw⟩, v, _, ⟨_, _, rfl, rfl, hv⟩, rfl, k⟩

example : Law.reverseAppend.goal.Holds E ↔ ZF.ReverseAppend E := by
  refine ⟨fun h N A xs ys hN hx hy => ?_, fun h N A ρ hN _ hl => ?_⟩
  · obtain ⟨w, ⟨u, ⟨_, _, rfl, rfl, hu⟩, hw⟩, a, b, ⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, k⟩ :=
      h N A (three xs ys ys) hN trivial fun i _ => (match i with
        | 0 => hx
        | 1 => hy
        | _+2 => hy : ZF.Sequence E N A (three xs ys ys i))
    exact ⟨w, ⟨u, hu, hw⟩, a, b, ha, hb, k⟩
  · obtain ⟨w, ⟨u, hu, hw⟩, a, b, ha, hb, k⟩ := h N A (ρ 0) (ρ 1) hN (hl 0 (by decide))
      (hl 1 (by decide))
    exact ⟨w, ⟨u, ⟨_, _, rfl, rfl, hu⟩, hw⟩, a, b, ⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, k⟩
end

/-! ## Comparison with the pilot, and controls -/

private def goalOf (n : Name) : MetaM (Except Failure Goal) :=
  return Source.ListReader.read (← getConstInfo n).type

private def expectFailure (n : Name) (text : String) : MetaM Unit := do
  let result : Except Failure Unit := match ← goalOf n with
    | .error e => .error e
    | .ok g => (certify g).map fun _ => ()
  match result with
  | .ok _ => throwError "{n} was accepted"
  | .error e => unless toString e == text do throwError "{n}: {toString e}"

-- HOL types have an element, so the pilot assumes one. The same theorem for
-- every set is stronger, and the two statements differ only in that premise.
#eval show MetaM Unit from do
  for (pilot, law) in [(``pilotAppendNil, Law.appendNil), (``pilotAppendAssoc, .appendAssoc),
      (``pilotReverseAppend, .reverseAppend)] do
    let some body := (← getConstInfo pilot).value? | throwError "missing definition"
    let .ok g := Source.ListReader.read body | throwError "{pilot} is unsupported"
    unless g == { law.goal with carrier := .nonempty } do throwError "{pilot}: {repr g}"
    let extra := g.premises.filter (!law.goal.premises.contains ·)
    unless extra == [exs 1 [.mem 0 (g.vars+1)]] && g.equation == law.goal.equation do
      throwError "{pilot} differs in more than the premise on the element type"
    let .ok (_, out) := certify g | throwError "{pilot} has no certificate"
    -- The weaker certificate must not pass for the law about every set.
    if checkZFC .zfOnly out.val law.goal.statement then throwError "{pilot}: lost premise"
  for (n, g) in [(``append_nil, Law.appendNil.goal), (``append_assoc, Law.appendAssoc.goal),
      (``reverse_append, Law.reverseAppend.goal), (``regroup, Law.regroup.goal),
      (``empty_reverse_append, { Law.reverseAppend.goal with carrier := .empty })] do
    let .ok h ← goalOf n | throwError "{n} is unsupported"
    unless h == g do throwError "{n}: {repr h}"

-- The fourth theorem needs each of the three laws, and says which one is absent.
#eval show MetaM Unit from do
  for l in Law.base do
    match certify Law.regroup.goal (Law.base.filter (· != l)) with
    | .ok _ => throwError "accepted without {l.name}"
    | .error e =>
      unless e == .missing s!"regroup requires the lemma {l.name}" do throwError toString e
  -- The library lemma behind it has the laws as premises. Alone it proves another statement.
  let .ok (stmt, cert) := Build.lemmaCert "law_regroup" | throwError "missing library lemma"
  unless checkZFC .zfOnly cert stmt do throwError "library lemma rejected"
  if checkZFC .zfOnly cert Law.regroup.goal.statement then throwError "open premises accepted"
  -- Its Lean proof does not repeat an induction on one of the laws.
  let mut todo := [``ZF.Lib.law_regroup]
  let mut seen : NameSet := {}
  for _ in [:10000] do
    let n :: rest := todo | break
    todo := rest
    unless seen.contains n || !(`Lean2ZFC).isPrefixOf n do
      seen := seen.insert n
      todo := (← getConstInfo n).getUsedConstantsAsSet.toList ++ todo
  unless todo.isEmpty && seen.contains ``ZF.Lib.append_val do throwError "incomplete search"
  for n in [``ZF.Lib.append_nil_right, ``ZF.Lib.append_assoc_val, ``ZF.Lib.reverse_append_val] do
    if seen.contains n then throwError "law_regroup uses {n} directly"

/-! Each of these is a true theorem outside the fragment, or one without a proof here. -/

theorem self_append (α : Type) (xs : List α) : xs ++ xs = xs ++ xs := rfl
theorem nil_append (α : Type) (xs : List α) : [] ++ xs = xs := rfl
theorem with_cons (α : Type) (x : α) (xs : List α) : [x] ++ xs = x :: xs := rfl
theorem literal (α : Type) (_ : α → List α) (xs : List α) : xs ++ [] = xs := List.append_nil xs
theorem numbers (xs : List Nat) : xs ++ [] = xs := List.append_nil xs
theorem two_types (α β : Type) (xs : List α) (_ : List β) : xs ++ [] = xs := List.append_nil xs
theorem lengths (α : Type) (xs : List α) : (xs ++ []).length = xs.length := by simp
theorem premise (α : Type) (xs ys : List α) (_ : xs = ys) : xs ++ [] = xs := List.append_nil xs
theorem late (α : Type) (xs : List α) [Nonempty α] : xs ++ [] = xs := List.append_nil xs
theorem any_sort (α : Sort u) (x : α) : x = x := rfl
theorem mapped (α : Type) (xs : List α) : xs.map id = xs := List.map_id xs
/-- `++` read through an instance that swaps the operands. -/
theorem other_instance (α : Type) (xs : List α) :
    @HAppend.hAppend _ _ _ ⟨fun a b : List α => b ++ a⟩ xs [] = xs := rfl
theorem too_many (α : Type) (a _b _c _d _e _f _g _h _i _j _k _l _m _n _o _p _q : List α) : a ++ [] = a :=
  List.append_nil a

#eval show MetaM Unit from do
  expectFailure ``self_append "missing proof: no law for this equation"
  expectFailure ``nil_append "missing proof: no law for this equation"
  expectFailure ``with_cons "unsupported feature: premise or variable of type a local variable"
  expectFailure ``literal
    "unsupported feature: premise or variable of type a quantifier or implication"
  expectFailure ``numbers "unsupported feature: first binder List instead of an element type"
  expectFailure ``two_types "unsupported feature: premise or variable of type a sort"
  expectFailure ``lengths "unsupported feature: equation in Nat"
  expectFailure ``premise "unsupported feature: premise or variable of type Eq"
  expectFailure ``late "unsupported feature: premise or variable of type Nonempty"
  expectFailure ``any_sort "unsupported feature: first binder a sort instead of an element type"
  expectFailure ``mapped "unsupported feature: list term List.map"
  expectFailure ``other_instance
    "unsupported feature: an append instance other than the one for lists"
  expectFailure ``too_many "resource limit: more than 16 list variables"
  -- A deep term, built here because nobody would write it.
  let type ← withLocalDeclD `α (.sort (.succ .zero)) fun α => do
    withLocalDeclD `xs (mkApp (mkConst ``List [.zero]) α) fun xs => do
      let deep := (List.range 100).foldl
        (fun t _ => mkApp2 (mkConst ``List.reverse [.zero]) α t) xs
      mkForallFVars #[α, xs] (← mkEq deep xs)
  unless Source.ListReader.read type matches .error (.limit _) do throwError "deep term"

-- A false equation finds no law. A certificate fits only its own statement.
#eval show MetaM Unit from do
  let commuted : Goal := ⟨.any, 2, .append (.var 0) (.var 1), .append (.var 1) (.var 0)⟩
  unless (certify commuted) matches .error (.missing _) do throwError "accepted commutativity"
  let g := Law.reverseAppend.goal
  let .ok (_, out) := certify g | throwError "missing certificate"
  let n := g.vars+2
  let changed : List (String × Formula) := [
    ("order of the operands", Goal.statement { g with
      rhs := .append (.reverse (.var 0)) (.reverse (.var 1)) }),
    ("premise on ω", alls n (g.premises.tail.foldr .imp g.equation)),
    ("premise on a list", alls n (g.premises.dropLast.foldr .imp g.equation)),
    ("element set", alls n ([isOmega 3, isList 3 3 1, isList 3 2 0].foldr .imp g.equation)),
    ("carrier", Goal.statement { g with carrier := .nonempty })]
  for (what, stmt) in changed do
    if checkZFC .zfOnly out.val stmt then throwError "accepted after changing the {what}"

/-- info: 'Lean2ZFC.Lists.Accepted.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.sound

end Lean2ZFC.ListTests
