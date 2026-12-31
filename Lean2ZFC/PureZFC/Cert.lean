import Lean2ZFC.PureZFC.Axioms

/-!
# Sequent-DAG certificates (spec §1.2)
-/

namespace Lean2ZFC.PureZFC

structure Sequent where
  depth : Nat
  hyps : List Formula
  concl : Formula
  deriving DecidableEq, Repr, Inhabited

namespace Sequent

/-- All hypotheses and the conclusion satisfy `wfAt depth`. -/
def wf (s : Sequent) : Bool :=
  s.concl.wfAt s.depth && s.hyps.all (fun h => h.wfAt s.depth)

end Sequent

/-- Inference rules. Premises are referenced by earlier step indices. The sequent of every step is
stated explicitly and recomputed/compared by the checker.

Besides the rules listed in the spec we include `liftDepth`/`dropDepth` (variable-context
weakening and strengthening); `dropDepth` is sound because first-order domains are non-empty
and is needed to derive e.g. `∃x, x = x` (see `docs/SPECIFICATION.md`, amendments). -/
inductive Rule where
  | hyp                              -- (d, [φ], φ)
  | weaken (p : Nat)                 -- hyps ⊆ hyps'
  | mp (p q : Nat)                   -- φ → ψ, φ ⊢ ψ (hyps of both premises ⊆ hyps)
  | impIntro (p : Nat) (φ : Formula) -- discharges every occurrence of φ
  | exFalso (p : Nat)                -- ⊥ ⊢ φ
  | dne (p : Nat)                    -- ¬¬φ ⊢ φ (classical)
  | allIntro (p : Nat)               -- eigenvariable condition on hyps
  | allElim (p : Nat) (v : Nat)      -- ∀φ ⊢ φ[x_v]
  | eqRefl                           -- ⊢ x_i = x_i
  | eqSubst (φ : Formula) (i j : Nat) -- ⊢ x_i = x_j → φ[x_i] → φ[x_j]
  | liftDepth (p : Nat)              -- add an unused variable
  | dropDepth (p : Nat)              -- remove an unused variable (non-empty domains)
  | ax (a : ZFAxiom)                 -- ZF(C) axiom / schema instance
  deriving DecidableEq, Repr, Inhabited

structure CertStep where
  rule : Rule
  seq : Sequent
  deriving DecidableEq, Repr, Inhabited

abbrev ZFCCert := Array CertStep

end Lean2ZFC.PureZFC
