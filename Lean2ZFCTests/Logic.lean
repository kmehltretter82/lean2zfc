import Lean2ZFC.Source.Command

namespace Lean2ZFC.Source.LogicTests
open Lean ND

theorem nnExcluded (P : Prop) : ¬¬(P ∨ ¬P) :=
  fun h => h (.inr (fun p => h (.inl p)))

-- When a statement already says “no counterexample”, double negation
-- can be removed even in minimal logic.
theorem stableNegation (C : Prop) : ¬¬(¬C) → ¬C :=
  fun h c => h (fun n => n c)

theorem nnExplosion (P : Prop) : ¬¬(False → P) :=
  fun h => h (fun f => False.elim f)

theorem contra (P : Prop) (h : P) (n : ¬P) : False := n h
theorem explode (P : Prop) (h : False) : P := False.elim h
theorem viaHelper (P : Prop) (h : False) : P := explode P h
theorem excluded (P : Prop) : P ∨ ¬P := Classical.em P
theorem swap (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  Or.elim h (fun p => Or.inr p) (fun q => Or.inl q)
theorem flip (P Q : Prop) (h : P ↔ Q) : Q ↔ P := ⟨h.mpr, h.mp⟩
theorem usePair (P Q : Prop) (h : (P → Q) ∧ P) : Q ∧ True :=
  ⟨h.left h.right, True.intro⟩
theorem identity (b : Bool) : b = b := rfl

theorem proj (P Q : Prop) : P ∧ Q → P := And.left
theorem split (P Q : Prop) : P → Q → P ∧ Q := And.intro
theorem partialPair (P Q : Prop) (h : P) : Q → P ∧ Q := And.intro h
theorem forward (P Q : Prop) : (P ↔ Q) → P → Q := Iff.mp
theorem equivalent (P Q : Prop) : (P → Q) → (Q → P) → (P ↔ Q) := Iff.intro
theorem branches (P Q R : Prop) : P ∨ Q → (P → R) → (Q → R) → R := Or.elim
theorem absurdFn (P : Prop) : False → P := False.elim

#zfc_certify proj using minimal
#zfc_certify split using minimal
#zfc_certify partialPair using minimal
#zfc_certify forward using minimal
#zfc_certify equivalent using minimal
#zfc_certify branches using minimal
#zfc_certify absurdFn using intuitionistic
/-- error: minimal logic forbids explosion -/
#guard_msgs in
#zfc_certify absurdFn using minimal

#zfc_certify not_not_intro using minimal
#zfc_certify and_comm using minimal
#zfc_certify or_comm using minimal
#zfc_certify nnExcluded using minimal
#zfc_certify stableNegation using minimal
#zfc_certify nnExplosion using intuitionistic
#zfc_certify contra using minimal with none
#zfc_certify swap using minimal
#zfc_certify flip using minimal
#zfc_certify usePair using minimal
#zfc_certify viaHelper using intuitionistic
#zfc_certify excluded using classical
#zfc_certify identity using classical with zf
#zfc_certify identity with zfc

/-- error: minimal logic forbids explosion -/
#guard_msgs in
#zfc_certify viaHelper using minimal

/-- error: excluded middle requires classical logic -/
#guard_msgs in
#zfc_certify excluded using intuitionistic

/-- error: excluded middle requires classical logic -/
#guard_msgs in
#zfc_certify excluded using minimal

/-- error: the ZF and ZFC backends require classical logic -/
#guard_msgs in
#zfc_certify identity using intuitionistic with zf

/-- error: the ZF and ZFC backends require classical logic -/
#guard_msgs in
#zfc_certify identity using minimal with zfc

#eval show MetaM Unit from do
  for (n, m) in [(``contra, Logic.minimal), (``swap, .minimal), (``usePair, .minimal),
                  (``viaHelper, .intuitionistic), (``excluded, .classical)] do
    let .ok s := snapshot (← getEnv) n | throwError "snapshot failed"
    let .ok (p, d) := Propositional.lower s | throwError "lowering failed"
    let .ok doc := Json.parse (document m p d).compress | throwError "invalid JSON"
    unless (checkDocument doc).toOption == some m do throwError "failed replay of {n}"
    if (checkDocument (document m .top d)).toOption.isSome then throwError "wrong target"
    if n == ``swap then
      unless p == .imp (.disj (.atom 0) (.atom 1)) (.disj (.atom 1) (.atom 0)) do
        throwError "atom order or disjunction changed"
  for m in [Logic.minimal, .intuitionistic, .classical] do
    if (ND.check m .bot (.hyp 0)).toOption.isSome then throwError "open hypothesis"
    if (ND.check m .bot (.explosion .bot .truth)).toOption.isSome then
      throwError "explosion without falsity"
    if (ND.check m .top (.mp (.intro .bot .truth) .truth)).toOption.isSome then
      throwError "mismatched premise"

end Lean2ZFC.Source.LogicTests
