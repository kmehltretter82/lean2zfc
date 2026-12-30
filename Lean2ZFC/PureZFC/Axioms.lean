import Lean2ZFC.PureZFC.Syntax

/-!
# ZF / ZFC axioms as `PureZFC` sentences (spec §1.3)

Every axiom is a formula in the core grammar. Index layouts are documented inline.
Schema instances (`separation`, `replacement`) may mention parameters: at certificate depth `d`
the parameters are the free variables `x_0 … x_{d-1}`.
-/

namespace Lean2ZFC.PureZFC

open Formula

inductive ChoicePolicy where
  | zfOnly
  | zfc
  deriving DecidableEq, Repr

inductive ZFAxiom where
  | ext | emptySet | pairing | union | powerset | infinity | regularity
  | choice
  | separation (φ : Formula)
  | replacement (ψ : Formula)
  deriving DecidableEq, Repr

namespace ZFAxiom

/-- ∀x ∀y (∀z (z∈x ↔ z∈y) → x = y).   Layout: y=0, x=1; inside ∀z: z=0, y=1, x=2. -/
def extF : Formula :=
  .all (.all (.imp (.all (biimp (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- ∃x ∀z ¬ z∈x. -/
def emptyF : Formula := ex (.all (neg (.mem 0 1)))

/-- ∀a ∀b ∃p ∀z (z∈p ↔ z=a ∨ z=b).   Innermost layout: z=0, p=1, b=2, a=3. -/
def pairingF : Formula :=
  .all (.all (ex (.all (biimp (.mem 0 1) (disj (.eq 0 3) (.eq 0 2))))))

/-- ∀F ∃U ∀z (z∈U ↔ ∃y (y∈F ∧ z∈y)).   Layout under ∃y: y=0, z=1, U=2, F=3. -/
def unionF : Formula :=
  .all (ex (.all (biimp (.mem 0 1) (ex (conj (.mem 0 3) (.mem 1 0))))))

/-- ∀x ∃P ∀z (z∈P ↔ ∀w (w∈z → w∈x)).   Layout under ∀w: w=0, z=1, P=2, x=3. -/
def powersetF : Formula :=
  .all (ex (.all (biimp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))

/-- ∃w (∅∈w ∧ ∀x (x∈w → x∪{x} ∈ w)), fully expanded over `{∈,=}`. -/
def infinityF : Formula :=
  ex (conj
    (ex (conj (.mem 0 1) (.all (neg (.mem 0 1)))))
    (.all (.imp (.mem 0 1)
      (ex (conj (.mem 0 2)
        (.all (biimp (.mem 0 1) (disj (.mem 0 2) (.eq 0 2)))))))))

/-- ∀x (∃y y∈x → ∃y (y∈x ∧ ∀z (z∈y → z∉x))). -/
def regularityF : Formula :=
  .all (.imp (ex (.mem 0 1))
    (ex (conj (.mem 0 1) (.all (.imp (.mem 0 1) (neg (.mem 0 2)))))))

/-- Disjoint-family Choice: for every family `F` of pairwise disjoint nonempty sets there is a set
`C` meeting each member of `F` in exactly one point. No pairing encoding is presupposed. -/
def choiceF : Formula :=
  .all (.imp
    (conj
      -- every member is nonempty
      (.all (.imp (.mem 0 1) (ex (.mem 0 1))))
      -- distinct members are disjoint
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
        (.imp (neg (.eq 1 0)) (neg (ex (conj (.mem 0 2) (.mem 0 1))))))))))
    (ex (.all (.imp (.mem 0 2) (exu (conj (.mem 0 1) (.mem 0 2)))))))

/-- Separation instance for `φ`.
`φ` lives in the layout `z=0, B=1, A=2`, parameters at `≥ 3`. Side condition: `B` (index 1)
does not occur free in `φ`. -/
def separationF (φ : Formula) : Formula :=
  .all (ex (.all (biimp (.mem 0 1) (conj (.mem 0 2) φ))))

/-- Replacement instance for `ψ`.
`ψ` lives in the layout `x=0, y=1, A=2, B=3`, parameters at `≥ 4`. Side condition: `B` (index 3)
does not occur free in `ψ`. The formula re-lays `ψ` out for the hypothesis part (`y=0,x=1,A=2`)
and for the conclusion part (`x=0,y=1,B=2,A=3`). -/
def replacementF (ψ : Formula) : Formula :=
  let ψ1 := ψ.ren (fun i => if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 2 else i - 1)
  let ψ2 := ψ.ren (fun i => if i = 2 then 3 else if i = 3 then 2 else i)
  .all (.imp
    (.all (.imp (.mem 0 1) (exu ψ1)))
    (ex (.all (biimp (.mem 0 1) (ex (conj (.mem 0 3) ψ2))))))

def formula : ZFAxiom → Formula
  | .ext => extF
  | .emptySet => emptyF
  | .pairing => pairingF
  | .union => unionF
  | .powerset => powersetF
  | .infinity => infinityF
  | .regularity => regularityF
  | .choice => choiceF
  | .separation φ => separationF φ
  | .replacement ψ => replacementF ψ

def usesChoice : ZFAxiom → Bool
  | .choice => true
  | _ => false

/-- Syntactic schema side conditions at certificate depth `d`. -/
def sideOK (d : Nat) : ZFAxiom → Bool
  | .separation φ => φ.wfAt (d + 3) && !φ.occursFree 1
  | .replacement ψ => ψ.wfAt (d + 4) && !ψ.occursFree 3
  | _ => true

def name : ZFAxiom → String
  | .ext => "ext" | .emptySet => "emptySet" | .pairing => "pairing" | .union => "union"
  | .powerset => "powerset" | .infinity => "infinity" | .regularity => "regularity"
  | .choice => "choice" | .separation _ => "separation" | .replacement _ => "replacement"

end ZFAxiom

end Lean2ZFC.PureZFC
