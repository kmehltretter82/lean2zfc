import Lean2ZFC.IZF
import Lean2ZFC.IZF.Examples
import Lean2ZFC.IZF.Command
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace Lean2ZFC.IZF.Tests
open Examples

/- A single object and two worlds. The membership relation starts empty
and gains one pair. This tests pure logic, with no set axioms assumed. -/
private def growing : Frame Bool Unit where
  next s r := s = true → r = true
  refl _ := id
  trans h k := fun e => k (h e)
  mem s _ _ := s = true
  persist h := h
  eq _ := Eq
  equiv _ := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  persistEq _ := id
  memCongr _ _ := Iff.rfl

/- Equality is undecided at the root and holds at the successor. This
rules out the backwards persistence forced by rigid identity. -/
private def merging : Frame Bool Bool where
  next := growing.next
  refl := growing.refl
  trans := growing.trans
  mem _ _ _ := False
  persist _ := id
  eq s x y := x = y ∨ s = true
  equiv _ := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm id,
    fun h k => h.elim (fun e => k.imp e.trans id) Or.inr⟩
  persistEq h e := e.imp id h
  memCongr _ _ := Iff.rfl

theorem noDecidableEquality :
    ¬ Derives .logic [] (.all (.all (.disj (.eq 1 0) (.neg (.eq 1 0))))) :=
  fun h =>
    let d := Derives.sound (t := .logic) (F := merging) (fun _ e => nomatch e) h false
      (fun _ => false) (fun _ e => nomatch e)
    Or.elim (d false id false false id true)
      (fun e => e.elim Bool.false_ne_true Bool.false_ne_true)
      (fun n => n true (fun _ => rfl) (Or.inr rfl))

private theorem atRoot {p : Formula} (h : Derives .logic [] p) :
    Sat growing false (fun _ => ()) p :=
  Derives.sound (t := .logic) (F := growing) (fun _ e => nomatch e) h false _ (fun _ h => nomatch h)

private def hasMember : Formula := .ex (.mem 0 1)
private def noMembers : Formula := .all (.neg (.mem 0 1))

private theorem noWitness : ¬ Sat growing false (extend () (fun _ => ())) hasMember :=
  fun h => Exists.elim h fun _ e => Bool.false_ne_true e

/-- At neither world can we establish that there are no members. -/
private theorem notEmpty : Sat growing false (extend () (fun _ => ())) noMembers.neg :=
  fun _ _ h => h true (fun _ => rfl) () true id rfl

theorem noClassicalExistential :
    ¬ Derives .logic [] (.all (.imp noMembers.neg hasMember)) :=
  fun h => noWitness (atRoot h false id () false id notEmpty)

theorem noExcludedMiddle :
    ¬ Derives .logic [] (.all (.disj hasMember hasMember.neg)) :=
  fun h => Or.elim (atRoot h false id ()) noWitness
    (fun neg => neg true (fun _ => rfl) ⟨(), rfl⟩)

theorem noDoubleNegationElimination :
    ¬ Derives .logic [] (.all (.imp hasMember.neg.neg hasMember)) :=
  fun h => noWitness (atRoot h false id () false id
    (fun _ _ neg => neg true (fun _ => rfl) ⟨(), rfl⟩))

/-- Refusing an unconditional decision does not refute the disjunction. -/
theorem doubleNegatedExcludedMiddle :
    Derives .logic [] (.all (.neg (.neg (.disj hasMember hasMember.neg)))) :=
  let refute := Proof.impI hasMember (.impE (.hyp 1) (.orL hasMember.neg (.hyp 0)))
  check_derives (d := .allI (.impI (.neg (.disj hasMember hasMember.neg))
    (.impE (.hyp 0) (.orR hasMember refute)))) rfl

/-- Once a decision is given, double negation can be eliminated. -/
theorem decidableDoubleNegation :
    Derives .logic [] (.all (.imp (.disj hasMember hasMember.neg)
      (.imp hasMember.neg.neg hasMember))) :=
  check_derives (d := .allI (.impI (.disj hasMember hasMember.neg)
    (.impI hasMember.neg.neg (.orE (.hyp 1) (.hyp 0)
      (.absurd hasMember (.impE (.hyp 1) (.hyp 0))))))) rfl

/-- The forward direction has a constructive proof. -/
private def witnessImpliesNotEmpty : Proof :=
  .allI (.impI hasMember (.impI noMembers
    (.exE .bot (.hyp 1) (.impE (.allE 0 (.hyp 1)) (.hyp 0)))))

example : Derives .logic [] (.all (.imp hasMember noMembers.neg)) :=
  check_derives (d := witnessImpliesNotEmpty) rfl

private def accept (t : Theory) (p : Formula) (d : Proof) : Except String Unit := do
  discard <| check t p d

private def reject (t : Theory) (p : Formula) (d : Proof) (expected : String) :
    Except String Unit := do
  match check t p d with
  | .error msg => unless msg == expected do throw s!"expected {expected}, got {msg}"
  | .ok _ => throw s!"accepted invalid certificate, expected {expected}"

/-- Each schema has an outer parameter. Check the inserted slot by hand
even under another quantifier in the supplied predicate. -/
private def schemas : Except String Unit := do
  let predicate := Formula.all (.imp (.mem 0 1) (.mem 0 3))
  let shifted := Formula.all (.imp (.mem 0 1) (.mem 0 4))
  accept .izf (.all (.all (.ex (.all (.iff (.mem 0 1) (.conj (.mem 0 2) shifted))))))
    (.allI (.ax (.separation predicate)))
  let r := Formula.conj (.mem 0 1) (.eq 2 3)
  let r' := Formula.conj (.mem 0 1) (.eq 3 4)
  let cover := Formula.all (.imp (.mem 0 1) (.ex r))
  let bounded := Formula.ex (.all (.imp (.mem 0 2) (.ex (.conj (.mem 0 2) r'))))
  accept .izf (.all (.all (.imp cover bounded))) (.allI (.ax (.collection r)))
  let step := Formula.all (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.mem 0 1))
  accept .izf (.all (.imp step (.all (.mem 0 1)))) (.allI (.ax (.setInduction (.mem 0 1))))
  -- An output-set reference at index 1 would yield unrestricted self-reference.
  let russell := Formula.all (.ex (.all
    (.iff (.mem 0 1) (.conj (.mem 0 2) (.neg (.mem 0 1))))))
  reject .izf russell (.ax (.separation (.neg (.mem 0 1))))
    "proof conclusion differs from expected statement"
  for a in [Axiom.separation (.mem 0 2), .collection (.mem 0 3), .setInduction (.mem 0 1)] do
    reject .izf .bot (.ax a) "formula has an unbound variable at depth 0"

private def rules : Except String Unit := do
  for (_,p,d) in certificates do
    accept .izf p d
    accept .izfBrouwer p d
    reject .logic p d "set axiom in pure logic"
  for a in [Axiom.extensionality, .empty, .pairing, .union, .powerset, .infinity] do
    accept .izf a.formula (.ax a)
    reject .logic a.formula (.ax a) "set axiom in pure logic"
  let p := Formula.ex (.eq 0 0)
  accept .logic p (.fresh p (.exI (.eq 0 0) 0 (.eqRefl 0)))
  accept .logic (.imp .bot p) (.impI .bot (.absurd p (.hyp 0)))
  accept .logic (.imp p (.disj .bot p)) (.impI p (.orR .bot (.hyp 0)))
  -- Leibniz substitution must leave the variable bound inside the template alone.
  let body := Formula.all (.mem 0 1)
  let subst := Proof.eqSubst body (.hyp 1) (.hyp 0)
  accept .logic (.all (.all (.imp (.eq 1 0) (.imp (.all (.mem 0 2)) (.all (.mem 0 1))))))
    (.allI (.allI (.impI (.eq 1 0) (.impI (.all (.mem 0 2)) subst))))
  reject .logic .bot (.allI (.allI (.impI (.eq 1 0) (.impI body subst))))
    "equality substitution premise mismatch"
  reject .logic (.eq 0 0) (.eqRefl 0) "formula has an unbound variable at depth 0"
  reject .logic .bot (.hyp 0) "unbound hypothesis"
  reject .logic p (.exI (.eq 0 0) 0 (.eqRefl 0)) "variable 0 is out of scope at depth 0"
  reject .logic .bot (.allI (.exI (.mem 0 1) 0 (.eqRefl 0)))
    "witness does not establish existential body"
  reject .logic .bot (.allI (.fresh (.eq 0 0) (.eqRefl 0)))
    "fresh parameter must not escape"
  reject .logic .bot (.allI (.impI hasMember (.exE (.mem 0 0) (.hyp 0) (.hyp 0))))
    "existential branch must prove the shifted goal"
  let h := Formula.mem 0 0
  let gen := Proof.allI (.impI h (.allI (.hyp 0)))
  accept .logic (.all (.imp h (.all (.mem 1 1)))) gen
  reject .logic (.all (.imp h (.all h))) gen "proof conclusion differs from expected statement"
  reject .logic .bot (.impI (.disj .bot p) (.orE (.hyp 0) (.hyp 0) (.hyp 0)))
    "case conclusions differ"

#eval IO.ofExcept schemas
#eval IO.ofExcept rules

open Brouwer

/-- Hand-code both occurrences of a relation mentioning n, the sequence,
ω and an external parameter under one more binder. -/
private def continuity : Except String Unit := do
  let r := Formula.all (.imp (.mem 0 1) (.conj (.mem 0 2) (.mem 3 4)))
  let total := Formula.all (.imp (sequence 0 1) (.ex (.conj (.mem 0 2) r)))
  let expected := fun (s : Formula) =>
    let tail := Formula.all (.imp (sequence 0 4) (.imp (agree 3 0 2) s))
    let localResult := Formula.all (.imp (sequence 0 1)
      (.ex (.conj (.mem 0 2) (.ex (.conj (.mem 0 3) tail)))))
    Formula.all (.all (.imp (omega 0) (.imp total localResult)))
  -- z,b,n,k,a,ω,parameter. In particular R must depend on b here.
  let atB := Formula.all (.imp (.mem 0 2) (.conj (.mem 0 1) (.mem 5 6)))
  let atA := Formula.all (.imp (.mem 0 2) (.conj (.mem 0 4) (.mem 5 6)))
  let captured := Formula.all (.imp (.mem 0 3) (.conj (.mem 0 1) (.mem 5 6)))
  let d := Proof.allI (.ax (.weakContinuity r))
  accept .izfBrouwer (expected atB) d
  for bad in [atA, captured] do
    reject .izfBrouwer (expected bad) d "proof conclusion differs from expected statement"
  reject .izfBrouwer .bot (.ax (.weakContinuity r)) "formula has an unbound variable at depth 0"
  reject .logic (expected atB) d "set axiom in pure logic"
  reject .izf (expected atB) d "weak continuity requires izf with brouwer"
  accept .izfBrouwer finiteInputStatement finiteInputProof
  reject .izf finiteInputStatement finiteInputProof "weak continuity requires izf with brouwer"

#eval IO.ofExcept continuity

#certify finiteInput using izf with brouwer

/-- error: weak continuity requires izf with brouwer -/
#guard_msgs in
#certify finiteInput using izf

/-- error: expected brouwer -/
#guard_msgs in
#certify finiteInput using izf with choice

/-- error: expected izf -/
#guard_msgs in
#certify finiteInput using classical with brouwer

private def interchange : Except String Unit := do
  for (_,p,d) in certificates do
    let doc ← Lean.Json.parse (document .izf p d).compress
    let expected ← readStatement (← Lean.Json.parse (Lean.toJson p).compress)
    discard <| checkDocument .izf expected doc
    if (checkDocument .logic expected doc).isOk then throw "ignored caller's theory"
    if (checkDocument .izf .bot doc).isOk then throw "ignored expected statement"
    if (checkDocument .izf expected (document .logic p d)).isOk then throw "ignored header"
    if (checkDocument .izf expected (document .izf p (.hyp 0))).isOk then
      throw "accepted an open proof"
  let doc := document .izf singleton singletonProof
  for (key,value) in [("logic", Lean.Json.str "classical"), ("theory", .str "zfc"),
                      ("format", .str "lean2zfc.pzfc.v0"), ("extra", .null),
                      ("proof", .mkObj [("dne", .null)])] do
    if (checkDocument .izf singleton (doc.setObjVal! key value)).isOk then
      throw s!"accepted tampered {key}"
  let simple := document .izf Axiom.empty.formula (.ax .empty)
  let bad := Lean.Json.mkObj [("ax", .mkObj [("a", "empty"), ("extra", .null)])]
  if (checkDocument .izf Axiom.empty.formula (simple.setObjVal! "proof" bad)).isOk then
    throw "accepted extra field within a proof"
  let logic := document .logic (.imp .bot .bot) (.impI .bot (.hyp 0))
  discard <| checkDocument .logic (.imp .bot .bot) logic
  let wc ← Lean.Json.parse (document .izfBrouwer finiteInputStatement finiteInputProof).compress
  discard <| checkDocument .izfBrouwer finiteInputStatement wc
  if (checkDocument .izf finiteInputStatement wc).isOk then throw "ignored Brouwer header"
  let relabeled := wc.setObjVal! "theory" "izf"
  if (checkDocument .izf finiteInputStatement relabeled).isOk then throw "accepted relabeled WC-N"
  if (checkDocument .izfBrouwer finiteInputStatement relabeled).isOk then throw "lost WC-N label"
  if (checkDocument .izfBrouwer singleton doc).isOk then throw "silently upgraded plain IZF"

#eval IO.ofExcept interchange

-- No classical choice or undeclared assumptions in the metatheory or examples.
run_cmd do
  for n in [``check_derives, ``check_sound, ``Derives.sound, ``noClassicalExistential, ``noDecidableEquality,
            ``noExcludedMiddle, ``noDoubleNegationElimination, ``doubleNegatedExcludedMiddle,
            ``decidableDoubleNegation, ``singleton_derivation, ``finiteInput_derivation,
            ``irreflexive_derivation, ``collectSingletons_derivation, ``outside_derivation] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"

end Lean2ZFC.IZF.Tests
