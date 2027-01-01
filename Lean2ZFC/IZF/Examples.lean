import Lean2ZFC.IZF.Check

/-! Small closed certificates over the membership language.
Statements are written independently of the schema expansions. -/

namespace Lean2ZFC.IZF.Examples

/-- ∀ x, ∃ y, ∀ z, z ∈ y ↔ z = x. -/
def singleton : Formula :=
  .all (.ex (.all (.iff (.mem 0 1) (.eq 0 2))))

/-- Apply pairing to x twice and use its witness y. In the proof of the
equivalence the variables are z, y, x and the pairing law is hypothesis 1
after introducing either direction's premise. -/
def singletonProof : Proof :=
  let law := Proof.allE 0 (.hyp 1)
  let forward := Proof.impI (.mem 0 1)
    (.orE (.impE (.andL law) (.hyp 0)) (.hyp 0) (.hyp 0))
  let backward := Proof.impI (.eq 0 2)
    (.impE (.andR law) (.orL (.eq 0 2) (.hyp 0)))
  let goal := Formula.ex (.all (.iff (.mem 0 1) (.eq 0 2)))
  .allI (.exE goal (.allE 0 (.allE 0 (.ax .pairing)))
    (.exI (.all (.iff (.mem 0 1) (.eq 0 3))) 0 (.allI (.andI forward backward))))

theorem singleton_derivation : Derives .izf [] singleton :=
  check_derives (d := singletonProof) rfl

/-- ∀ x, x ∉ x. -/
def irreflexive : Formula := .all (.neg (.mem 0 0))

/-- If x belonged to itself, the induction hypothesis applied to x would
give x ∉ x. This proof uses Set Induction alone. -/
def irreflexiveProof : Proof :=
  let p := Formula.neg (.mem 0 0)
  let ih := Formula.all (.imp (.mem 0 1) p)
  .impE (.ax (.setInduction p)) (.allI (.impI ih (.impI (.mem 0 0)
    (.impE (.impE (.allE 0 (.hyp 1)) (.hyp 0)) (.hyp 0)))))

theorem irreflexive_derivation : Derives .izf [] irreflexive :=
  check_derives (d := irreflexiveProof) rfl

/-- For every A there is a B containing a singleton of each x in A.
B is allowed to contain other sets. -/
def collectSingletons : Formula :=
  .all (.ex (.all (.imp (.mem 0 2)
    (.ex (.conj (.mem 0 2) (.all (.iff (.mem 0 1) (.eq 0 2))))))))

def collectSingletonsProof : Proof :=
  let relation := Formula.all (.iff (.mem 0 1) (.eq 0 2))
  .allI (.impE (.allE 0 (.ax (.collection relation)))
    (.allI (.impI (.mem 0 1) (.allE 0 singletonProof))))

theorem collectSingletons_derivation : Derives .izf [] collectSingletons :=
  check_derives (d := collectSingletonsProof) rfl

/-- ∀ A, ∃ B, B ∉ A. Separate the elements that do not contain themselves. -/
def outside : Formula := .all (.ex (.neg (.mem 0 1)))

def outsideProof : Proof :=
  let goal := Formula.ex (.neg (.mem 0 1))
  -- In the branch B, A, assume B ∈ A. The separation law at B now says
  -- B ∈ B ↔ B ∈ A ∧ B ∉ B.
  let law := Proof.allE 0 (.hyp 1)
  let notSelf := Proof.impI (.mem 0 0)
    (.impE (.andR (.impE (.andL (.allE 0 (.hyp 2))) (.hyp 0))) (.hyp 0))
  let self := Proof.impE (.andR law) (.andI (.hyp 0) notSelf)
  .allI (.exE goal (.allE 0 (.ax (.separation (.neg (.mem 0 0)))))
    (.exI (.neg (.mem 0 2)) 0 (.impI (.mem 0 1) (.impE notSelf self))))

theorem outside_derivation : Derives .izf [] outside :=
  check_derives (d := outsideProof) rfl

open Brouwer

/-- F contains (a,n) and any other output at a equals n. -/
private def uniqueAt (f a n : Nat) : Formula :=
  .conj (value f a n) (.all (.imp (value (f+1) (a+1) 0) (.eq 0 (n+1))))

private def total : Formula :=
  .all (.imp (sequence 0 1) (.ex (.conj (.mem 0 2) (value 3 1 0))))

private def singleValued : Formula :=
  .all (.imp (sequence 0 1) (.all (.imp (value 3 1 0)
    (.all (.imp (value 4 2 0) (.eq 0 1))))))

/-- A graph F with one numerical output per sequence is pointwise continuous.
For each a some k,n work for all b agreeing with a below k. -/
def finiteInputStatement : Formula :=
  -- The innermost context is b,n,k,a,ω,F.
  let localOutput := Formula.all (.imp (sequence 0 4)
    (.imp (agree 3 0 2) (uniqueAt 5 0 1)))
  let continuous := Formula.all (.imp (sequence 0 1)
    (.ex (.conj (.mem 0 2) (.ex (.conj (.mem 0 3) localOutput)))))
  .all (.all (.imp (omega 0) (.imp total (.imp singleValued continuous))))

def finiteInputProof : Proof :=
  -- In the branch n,a,ω,F use totality's witness and add uniqueness.
  let isValue := Proof.andR (.hyp 0)
  let unique := Proof.impE (.allE 0 (.impE (.allE 1 (.hyp 2)) (.hyp 1))) isValue
  let branch := Proof.exI (.conj (.mem 0 3) (uniqueAt 4 2 0)) 0
    (.andI (.andL (.hyp 0)) (.andI isValue unique))
  let goal := Formula.ex (.conj (.mem 0 2) (uniqueAt 3 1 0))
  let premise := Proof.allI (.impI (sequence 0 1)
    (.exE goal (.impE (.allE 0 (.hyp 2)) (.hyp 0)) branch))
  -- Before specializing WC-N to ω, its relation sees n,a,w,ω,F.
  let wc := Proof.allE 0 (.ax (.weakContinuity (uniqueAt 4 1 0)))
  .allI (.allI (.impI (omega 0) (.impI total (.impI singleValued
    (.impE (.impE wc (.hyp 2)) premise)))))

def finiteInput : Certificate := (finiteInputStatement, finiteInputProof)

theorem finiteInput_derivation : Derives .izfBrouwer [] finiteInputStatement :=
  check_derives (d := finiteInputProof) rfl

def certificates : List (String × Certificate) :=
  [("singleton", singleton, singletonProof),
   ("irreflexive", irreflexive, irreflexiveProof),
   ("collectSingletons", collectSingletons, collectSingletonsProof),
   ("outside", outside, outsideProof)]

end Lean2ZFC.IZF.Examples
