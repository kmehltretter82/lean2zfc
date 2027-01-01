import Lean2ZFC.Build.Library
import Lean2ZFC.PureZFC.Rel
import Lean2ZFC.PureZFC.Sound

/-! Indexed carriers and operations. Free variables are levels in the outer
telescope. In a predicate, slots 0 and 1 are its arguments and levels start
after the slots. The expected formula is computed separately from schema replay. -/
namespace Lean2ZFC.Family
open PureZFC Formula Build

/-- Bounded typing and computation obligations. A, B and N name sets,
n and m name ordinals. Functions and vectors are graphs. -/
inductive Op where
  | fin (N n : Nat)
  | piData (A B : Nat) (R : Formula)
  | lambda (A B : Nat) (R T : Formula)
  | apply (A B f x : Nat) (R : Formula)
  | stepFin (N n : Nat)
  | castType (n m x : Nat)
  | get (n A f i : Nat)
  | replicate (n A a i : Nat)
  | subtype (A x : Nat) (P : Formula)
  | list (N A : Nat)
  | lengthOfFn (N A n f : Nat)
  | quotient (A : Nat) (R : Formula)
  | quotSound (A x y : Nat) (R : Formula)
  | choice (F : Nat)
  deriving Repr, DecidableEq

structure Problem where
  vars : Nat
  premises : List Formula
  op : Op
  deriving Repr, DecidableEq

def unary (P : Formula) (k x : Nat) := P.ren fun i => if i == 0 then x else i - 1 + k

def binary (R : Formula) (k x y : Nat) := R.ren fun i =>
  if i == 0 then x else if i == 1 then y else i - 2 + k

def stepFiber : Formula := exs 1 [isSucc 0 1, .mem 2 0]

def piGuard (R : Formula) (k A B f : Nat) : Formula :=
  conj (isFun A B f) (alls 2 (.imp (.mem 1 (A+2))
    (.imp (isApp (f+2) 1 0) (binary R (k+2) 1 0))))

def sequenceOf (N A p : Nat) : Formula :=
  exs 2 [.mem 1 (N+2), isFun 1 (A+2) 0, isOPair (p+2) 1 0]

def classOf (R : Formula) (k A x C : Nat) : Formula :=
  .all (biimp (.mem 0 (C+1)) (conj (.mem 0 (A+1)) (binary R (k+1) (x+1) 0)))

def closure (A : Nat) (R : Formula) : Formula :=
  .all (.imp (alls 2 (.imp (.mem 1 (A+5)) (.imp (.mem 0 (A+5))
    (.imp (binary R 5 1 0) (biimp (.mem 1 2) (.mem 0 2)))))) (biimp (.mem 1 0) (.mem 2 0)))

/-- The extra conjunct in a cast is the explicit membership obligation.
The element itself is unchanged. -/
def Op.result : Op → Formula
  | .fin N n => exs 1 [.all (biimp (.mem 0 1) (conj (.mem 0 (N+2)) (.mem 0 (n+2))))]
  | .piData A B R => exs 1 [.all (biimp (.mem 0 1) (piGuard R 2 (A+2) (B+2) 0))]
  | .lambda A B R T => exs 1 [piGuard R 1 (A+1) (B+1) 0,
      .all (.imp (.mem 0 (A+2)) (exs 1 [binary T 3 1 0, isIs 2 1 0]))]
  | .apply _ B f x R => exs 1 [.mem 0 (B+1), binary R 1 (x+1) 0, isIs (f+1) (x+1) 0]
  | .stepFin N n => exs 1 [piGuard stepFiber 1 (N+1) (N+1) 0,
      .all (.imp (.mem 0 (N+2)) (isIs 1 0 0)), isIs 0 (n+1) (n+1)]
  | .castType _ m x => conj (.mem x m) (.eq x x)
  | .get _ A f i => exs 1 [.mem 0 (A+1), isIs (f+1) (i+1) 0]
  | .replicate n A a i => exs 1 [isFun (n+1) (A+1) 0,
      .all (.imp (.mem 0 (n+2)) (isIs 1 0 (a+2))), isIs 0 (i+1) (a+1)]
  | .subtype A x P => exs 1 [.all (biimp (.mem 0 1)
      (conj (.mem 0 (A+2)) (unary P 2 0))), .mem (x+1) 0, .eq (x+1) (x+1)]
  | .list N A => exs 1 [.all (biimp (.mem 0 1) (sequenceOf (N+2) (A+2) 0))]
  | .lengthOfFn N A n f => exs 1 [sequenceOf (N+1) (A+1) 0, isOPair 0 (n+1) (f+1),
      alls 2 (.imp (isOPair 2 1 0) (.eq 1 (n+3)))]
  | .quotient A R => exs 1 [.all (biimp (.mem 0 1)
      (exs 1 [.mem 0 (A+3), classOf (closure A R) 3 (A+3) 0 1]))]
  | .quotSound A x y R => exs 1 [classOf (closure A R) 1 (A+1) (x+1) 0,
      classOf (closure A R) 1 (A+1) (y+1) 0]
  | .choice F => exs 1 [isDom (F+1) 0,
      .all (.imp (.mem 0 (F+2)) (exs 1 [.mem 0 1, isIs 2 1 0]))]

def Problem.statement (p : Problem) : Formula :=
  alls p.vars ((p.premises.foldr Formula.imp p.op.result).toIndex p.vars)

private def Op.script : Op → M Thm
  | .fin N n => use "fin_ex" [] [N,n] []
  | .piData A B R => use "pi_ex" [(2,R)] [A,B] []
  | .lambda A B R T => use "pi_lambda" [(2,R),(2,T)] [A,B] []
  | .apply A B f x R => use "pi_apply" [(2,R)] [A,B,f,x] []
  | .stepFin N n => use "step_val" [] [N,n] []
  | .castType n m x => use "castType" [] [n,m,x] []
  | .get n A f i => use "vector_get" [] [n,A,f,i] []
  | .replicate n A a i => use "vector_const" [] [n,A,a,i] []
  | .subtype A x P => use "subtype_val" [(1,P)] [A,x] []
  | .list N A => use "list_ex" [] [N,A] []
  | .lengthOfFn N A n f => use "list_ofFn" [] [N,A,n,f] []
  | .quotient A R => use "quotient_ex" [(2,closure A R)] [A] []
  | .quotSound A x y R => use "quot_sound" [(2,R)] [A,x,y] []
  | .choice F => do
    let lemma ← use "bounded_choice" [] [F] []
    let .imp premise _ := lemma.concl | throw "missing choice premise"
    mp lemma (← dnConv (← axiom_ .choice) premise)

private def dischargeGoal (p : Problem) : M Thm := do
  let mut d ← p.op.script
  let goal := p.op.result
  -- Each application removes one implication. One hypothesis may prove
  -- several of its premises when the arguments coincide.
  for _ in [:d.concl.size] do
    if d.concl == goal then break
    let .imp a _ := d.concl | throw "unexpected family lemma"
    unless p.premises.contains a do throw "missing family premise"
    d ← mp d (← hyp a)
  unless d.concl == goal do throw "family result mismatch"
  p.premises.reverse.foldlM (fun t a => impI a t) d

private def close (p : Problem) : Nat → M Thm
  | 0 => dischargeGoal p
  | n+1 => allI fun _ => close p n

/-- Validate the original level layout *before* converting to de Bruijn
indices, since truncated subtraction could alias an unbound name. -/
def Problem.scoped (p : Problem) : Bool :=
  p.premises.all (·.wfAt p.vars) && p.op.result.wfAt p.vars &&
  match p.op with
  | .fin N n | .stepFin N n | .list N n => [N,n].all (· < p.vars)
  | .piData A B R => [A,B].all (· < p.vars) && R.wfAt (p.vars+2)
  | .lambda A B R T => [A,B].all (· < p.vars) && R.wfAt (p.vars+2) && T.wfAt (p.vars+2)
  | .apply A B f x R => [A,B,f,x].all (· < p.vars) && R.wfAt (p.vars+2)
  | .castType n m x => [n,m,x].all (· < p.vars)
  | .replicate n A a i | .get n A a i | .lengthOfFn n A a i => [n,A,a,i].all (· < p.vars)
  | .subtype A x P => [A,x].all (· < p.vars) && P.wfAt (p.vars+1)
  | .quotient A R => A < p.vars && R.wfAt (p.vars+2)
  | .quotSound A x y R => [A,x,y].all (· < p.vars) && R.wfAt (p.vars+2)
  | .choice F => decide (F < p.vars)

/-- A selector graph for every set-sized family of nonempty sets. -/
def boundedChoice : Problem :=
  ⟨1, [.all (.imp (.mem 0 1) (exs 1 [.mem 0 1]))], .choice 0⟩

def certify (policy : ChoicePolicy) (p : Problem) :
    Except String {c : ZFCCert // checkZFC policy c p.statement = true} := do
  unless p.scoped do throw "unbound family variable"
  if policy == .zfOnly && (p.op matches .choice _) then throw "bounded choice requires ZFC"
  let (_, c) ← runClosed (close p p.vars)
  if h : checkZFC policy c p.statement = true then return ⟨c, h⟩
  throw "family certificate failed replay"

theorem sound (policy : ChoicePolicy) (p : Problem)
    (out : {c : ZFCCert // checkZFC policy c p.statement = true}) :
    Derivable (theoryOf policy) p.statement :=
  checkZFC_sound policy out.val p.statement out.property

end Lean2ZFC.Family
