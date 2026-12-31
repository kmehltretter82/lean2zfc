import Lean2ZFC.PureZFC.Cert

/-!
# `checkZFC` (spec §1.2–1.3)

Pure, total, executable checker for `ZFCCert`. `checkZFCDiag` returns a diagnostic;
`checkZFC` is its Boolean projection.

Guarantee A (`checkZFC_sound`) is proved in `Lean2ZFC/PureZFC/Sound.lean`.
-/

namespace Lean2ZFC.PureZFC

inductive CheckError where
  | emptyCertificate
  | badPremise (step premise : Nat)        -- missing or forward reference
  | illFormedSequent (step : Nat)          -- some formula not `wfAt depth`
  | ruleMismatch (step : Nat) (rule : String)
  | escapedHypothesis (step : Nat)         -- `allIntro` eigenvariable condition violated
  | schemaSideCondition (step : Nat)       -- Separation/Replacement side condition
  | choiceForbidden (step : Nat)           -- `choice` under `.zfOnly`
  | statementNotClosed                     -- target statement not `wfAt 0`
  | rootMismatch                           -- last step ≠ (0, [], stmt)
  deriving DecidableEq, Repr

/-- Fail with `e` unless `b`. -/
def need (b : Bool) (e : CheckError) : Except CheckError Unit :=
  if b then pure () else throw e

/-- The sequent of the earlier step `p`, as seen from step `k`. -/
def premise (cert : ZFCCert) (k p : Nat) : Except CheckError Sequent :=
  if p < k then
    match cert[p]? with
    | some st => pure st.seq
    | none => throw (.badPremise k p)
  else throw (.badPremise k p)

/-- Every formula of `l` occurs in `l'`. -/
def subset (l l' : List Formula) : Bool := l.all (fun h => l'.contains h)

def checkStep (policy : ChoicePolicy) (cert : ZFCCert) (k : Nat) (st : CertStep) :
    Except CheckError Unit := do
  let s := st.seq
  need s.wf (.illFormedSequent k)
  let mm := fun (r : String) => CheckError.ruleMismatch k r
  match st.rule with
  | .hyp =>
    need (s.hyps == [s.concl]) (mm "hyp")
  | .weaken p =>
    let q ← premise cert k p
    need (q.depth == s.depth && q.concl == s.concl && subset q.hyps s.hyps)
      (mm "weaken")
  | .mp p r =>
    let q1 ← premise cert k p
    let q2 ← premise cert k r
    match q1.concl with
    | .imp a b =>
      need (q1.depth == s.depth && q2.depth == s.depth && subset q1.hyps s.hyps
        && subset q2.hyps s.hyps && q2.concl == a && s.concl == b) (mm "mp")
    | _ => throw (mm "mp")
  | .impIntro p φ =>
    let q ← premise cert k p
    need (q.depth == s.depth && s.hyps == q.hyps.filter (fun h => h != φ)
      && s.concl == .imp φ q.concl) (mm "impIntro")
  | .exFalso p =>
    let q ← premise cert k p
    need (q.depth == s.depth && q.hyps == s.hyps && q.concl == .bot) (mm "exFalso")
  | .dne p =>
    let q ← premise cert k p
    need (q.depth == s.depth && q.hyps == s.hyps && q.concl == .neg (.neg s.concl)) (mm "dne")
  | .allIntro p =>
    let q ← premise cert k p
    match s.concl with
    | .all φ =>
      need (q.depth == s.depth + 1 && q.concl == φ) (mm "allIntro")
      need (q.hyps == s.hyps.map (Formula.shift 0 1)) (.escapedHypothesis k)
    | _ => throw (mm "allIntro")
  | .allElim p v =>
    let q ← premise cert k p
    match q.concl with
    | .all φ =>
      need (q.depth == s.depth && q.hyps == s.hyps && v < s.depth && s.concl == φ.inst v)
        (mm "allElim")
    | _ => throw (mm "allElim")
  | .eqRefl =>
    match s.concl with
    | .eq i j => need (s.hyps.isEmpty && i == j) (mm "eqRefl")
    | _ => throw (mm "eqRefl")
  | .eqSubst φ i j =>
    need (s.hyps.isEmpty && i < s.depth && j < s.depth && φ.wfAt (s.depth + 1)
      && s.concl == .imp (.eq i j) (.imp (φ.inst i) (φ.inst j))) (mm "eqSubst")
  | .liftDepth p =>
    let q ← premise cert k p
    need (q.depth + 1 == s.depth && s.hyps == q.hyps.map (Formula.shift 0 1)
      && s.concl == q.concl.shift 0 1) (mm "liftDepth")
  | .dropDepth p =>
    let q ← premise cert k p
    need (q.depth == s.depth + 1 && q.hyps == s.hyps.map (Formula.shift 0 1)
      && q.concl == s.concl.shift 0 1) (mm "dropDepth")
  | .ax a =>
    need s.hyps.isEmpty (mm "axiom")
    if a.usesChoice && policy == .zfOnly then throw (.choiceForbidden k)
    need (a.sideOK s.depth) (.schemaSideCondition k)
    need (s.concl == a.formula) (mm "axiom")

/-- Check steps `k, k+1, …` in order (at most `fuel` many), reporting the earliest failure.
Tail-recursive, so that large certificates do not exhaust the stack. -/
def checkFrom (policy : ChoicePolicy) (cert : ZFCCert) : (fuel k : Nat) → Except CheckError Unit
  | 0, _ => pure ()
  | fuel + 1, k =>
    match cert[k]? with
    | none => pure ()
    | some st =>
      match checkStep policy cert k st with
      | .error e => throw e
      | .ok _ => checkFrom policy cert fuel (k + 1)

def checkZFCDiag (policy : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) :
    Except CheckError Unit := do
  need (stmt.wfAt 0) .statementNotClosed
  match cert.back? with
  | none => throw .emptyCertificate
  | some last =>
    checkFrom policy cert cert.size 0
    need (last.seq == ⟨0, [], stmt⟩) .rootMismatch

def checkZFC (policy : ChoicePolicy) (cert : ZFCCert) (stmt : Formula) : Bool :=
  match checkZFCDiag policy cert stmt with
  | .ok _ => true
  | .error _ => false

end Lean2ZFC.PureZFC
