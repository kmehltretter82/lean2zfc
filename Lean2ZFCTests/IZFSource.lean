import Lean2ZFC.IZF.Command
import Lean.Util.CollectAxioms

namespace Lean2ZFC.IZF.SourceTests
open Formula Source

/-! The encodings, with each statement spelled out by hand. -/

private def noMember (x : Nat) : Formula := .all (.imp (.mem 0 (x+1)) .bot)
private def unitSet (u : Nat) : Formula :=
  .all (.conj (.imp (.mem 0 (u+1)) (noMember 0)) (.imp (noMember 0) (.mem 0 (u+1))))

#guard Encoding.emptyExists.1 == .ex (noMember 0)
#guard Encoding.emptyUnique.1 == .all (.all (.imp (noMember 1) (.imp (noMember 0) (.eq 1 0))))
#guard Encoding.emptySubset.1 == .all (.all (.imp (noMember 0) (.all (.imp (.mem 0 1) (.mem 0 2)))))
#guard Encoding.unitExists.1 == .ex (unitSet 0)
#guard Encoding.unitUnique.1 == .all (.all (.imp (unitSet 1) (.imp (unitSet 0) (.eq 1 0))))
#guard Encoding.unitStar.1 == .all (.all (.imp (noMember 1) (.imp (unitSet 0) (.mem 1 0))))
#guard Encoding.unitSubset.1 == .all (.all (.all (.imp (noMember 1) (.imp (unitSet 0)
  (.imp (.mem 1 2) (.all (.imp (.mem 0 1) (.mem 0 3))))))))

#eval show IO Unit from do
  for (n, p, d) in Encoding.certificates do
    for t in [Theory.izf, .izfBrouwer] do
      unless (check t p d).isOk do throw (IO.userError s!"{n} rejected under {t.tag}")
  -- These two follow from the definitions alone. The others need set axioms.
  for (n, p, d) in Encoding.certificates do
    unless (check .logic p d).isOk == ["emptySubset", "unitStar"].contains n do
      throw (IO.userError s!"unexpected verdict for {n} in pure logic")

/-! A hand-written translation. The binders are e, u, A, P and then x. -/

private def guarded (p : Formula) : Formula :=
  .all (.imp (noMember 0) (.all (.imp (unitSet 0) p)))

#guard Examples.inhabited.goal.formula == guarded (.all (.all (.imp
  (.all (.imp (.mem 0 2) (.mem 0 1)))
  (.imp (.ex (.conj (.mem 0 2) (.eq 0 0))) (.ex (.conj (.mem 0 2) (.mem 0 1)))))))
-- The unit element is the empty set e, so P(star) says e ∈ P.
#guard Examples.unitInduction.goal.formula == guarded (.all (.imp (.mem 2 0)
  (.all (.imp (.mem 0 2) (.mem 0 1)))))
#guard Examples.emptyAll.goal.formula == guarded (.all (.all (.imp (.mem 0 3) (.mem 0 1))))

private def rejects (t : Source.Theorem) (expected : String) : Except String Unit := do
  match Source.certify t with
  | .error e => unless e == expected do throw s!"expected {expected}, got {e}"
  | .ok _ => throw s!"accepted, expected {expected}"

private def A := Ty.param 0
private def self : Stmt := .eq (.var 0) (.var 0)

#eval IO.ofExcept do
  for (n, t) in Examples.theorems do
    match Source.certify t with
    | .error e => throw s!"{n}: {e}"
    | .ok _ => pure ()
  -- A set parameter may be empty, so the unit element is no witness.
  rejects ⟨⟨[.set], .ex A self⟩, .exI A self .star (.eqRefl .star)⟩ "element has the wrong type"
  -- Equality compares elements of one type.
  rejects ⟨⟨[.set], .all A (.eq (.var 0) .star)⟩, .allI A (.eqRefl (.var 0))⟩
    "element has the wrong type"
  rejects ⟨⟨[], .all (.param 0) self⟩, .allI A (.eqRefl (.var 0))⟩ "unknown parameter 0"
  rejects ⟨⟨[.pred .unit], .all A self⟩, .allI A (.eqRefl (.var 0))⟩
    "parameter 0 is a predicate, expected a set"
  rejects ⟨⟨[.set], .holds 0 .star⟩, .hyp 0⟩ "parameter 0 is a set, expected a predicate"
  -- A predicate cannot refer to a later parameter, or to itself.
  rejects ⟨⟨[.pred (.param 1), .set], .bot⟩, .hyp 0⟩ "unknown parameter 1"
  rejects ⟨⟨[.pred (.param 0)], .bot⟩, .hyp 0⟩ "unknown parameter 0"
  rejects ⟨⟨[], .eq (.var 0) .star⟩, .eqRefl .star⟩ "unknown element 0"
  -- Elimination needs an element of the right type.
  rejects ⟨⟨[], .all .unit .bot⟩, .allI .unit (.emptyElim .bot (.var 0))⟩
    "element has the wrong type"
  rejects ⟨⟨[.set], .all A (.eq (.var 0) (.var 0))⟩,
    .allI A (.unitElim self (.var 0) (.eqRefl .star))⟩ "element has the wrong type"
  -- A true but different claim, and a witness that would escape.
  rejects { Examples.swap with goal := ⟨Examples.swap.goal.params, .imp .bot .bot⟩ }
    "source proof has a different conclusion"
  rejects ⟨⟨[.set, .pred A], .imp (.ex A (.holds 1 (.var 0))) (.all A (.holds 1 (.var 0)))⟩,
    .impI (.ex A (.holds 1 (.var 0))) (.allI A (.exE (.holds 1 (.var 0)) (.hyp 0) (.hyp 0)))⟩
    "existential branch must prove the shifted goal"

/-! Source files reject unsupported features before any translation. -/

#eval IO.ofExcept do
  for (n, t) in Examples.theorems do
    let g ← readSource (← Lean.Json.parse (sourceDocument t.goal).compress)
    unless g = t.goal do throw s!"{n} changed in the round trip"
  let doc := sourceDocument Examples.unitInhabited.goal
  let type := fun t => Lean.Json.mkObj [("all", .mkObj [("A", t), ("body", "bot")])]
  for (key, value) in
      [("body", type "nat"), ("body", type (.mkObj [("fn", .null)])), ("body", "choice"),
       ("body", .mkObj [("allSets", .mkObj [("body", "bot")])]), ("params", .arr #["universe"]),
       ("format", "lean2zfc.izf.v1"), ("proof", .null)] do
    if (readSource (doc.setObjVal! key value)).isOk then throw s!"accepted changed {key}"

#certify Examples.swap using izf
#certify Encoding.unitExists using izf

/-- error: element has the wrong type -/
#guard_msgs in
run_cmd certifyNamed "bad" .izf (⟨⟨[], .all .unit .bot⟩, .allI .unit (.emptyElim .bot (.var 0))⟩ :
  Source.Theorem) none

/-- error: only a source theorem has a source file -/
#guard_msgs in
#certify Encoding.unitExists using izf to "a" "b" "c"

/-- error: set axiom in pure logic -/
#guard_msgs in
run_cmd certifyNamed "logic" .logic Examples.unitInduction none

-- The same audit as for the calculus. No choice, no sorry.
run_cmd do
  for n in [``Encoding.emptyExists_derivation, ``Encoding.emptyUnique_derivation,
            ``Encoding.emptyElim_derivation, ``Encoding.unitExists_derivation,
            ``Encoding.unitUnique_derivation, ``Encoding.unitStar_derivation,
            ``Encoding.unitEta_derivation, ``Encoding.unitElim_derivation,
            ``Source.formula_sat, ``Accepted.derives, ``Accepted.sound] do
    for a in ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n) do
      unless [``propext, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"

end Lean2ZFC.IZF.SourceTests
