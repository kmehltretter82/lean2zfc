import Lean2ZFC.PureZFC.Rel
import Lean2ZFC.ZLeanCore.Check

/-!
# Relational interpretation of `ZLeanCore` (spec §3)

**Trusted reading of certified statements.** `closeAllParams` says which set-theoretic sentence a
`ZLeanCore` statement stands for; no proof can establish that this is the sentence one had in mind,
so this file is meant to be read. Everything else in `Lean2ZFC/Compile` is untrusted.

An environment `ρ : Nat → Nat` maps `ZLeanCore` variables to first-order variables. Going under `k`
first-order binders shifts its values by `k`.
-/

namespace Lean2ZFC.ZLeanCore

open PureZFC Formula

/-! ### Unfolding constants

Definitions are closed, so constants are replaced by their bodies before translation. -/

abbrev Defs := List (String × CoreTm)

def CoreTm.unfold (D : Defs) : CoreTm → CoreTm
  | .var i => .var i
  | .emptyElim C t => .emptyElim C (t.unfold D)
  | .unit => .unit
  | .bfalse => .bfalse
  | .btrue => .btrue
  | .lam A t => .lam A (t.unfold D)
  | .app t u => .app (t.unfold D) (u.unfold D)
  | .boolIf C a b c => .boolIf C (a.unfold D) (b.unfold D) (c.unfold D)
  | .const c => (D.lookup c).getD (.const c)
  | .zero => .zero
  | .succ t => .succ (t.unfold D)
  | .natRec C z s n => .natRec C (z.unfold D) (s.unfold D) (n.unfold D)

def CoreProp.unfold (D : Defs) : CoreProp → CoreProp
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.unfold D)
  | .and φ ψ => .and (φ.unfold D) (ψ.unfold D)
  | .or φ ψ => .or (φ.unfold D) (ψ.unfold D)
  | .imp φ ψ => .imp (φ.unfold D) (ψ.unfold D)
  | .iff φ ψ => .iff (φ.unfold D) (ψ.unfold D)
  | .all A φ => .all A (φ.unfold D)
  | .ex A φ => .ex A (φ.unfold D)
  | .eq A t u => .eq A (t.unfold D) (u.unfold D)

/-- Fully unfolded bodies of all constants of an environment (oldest first). -/
def CoreEnv.defs (E : CoreEnv) : Defs :=
  E.foldl (init := []) fun D e =>
    match e with
    | .const d => (d.name, d.body.unfold D) :: D
    | .thm _ => D

/-! ### Interpretation -/

/-- The von Neumann ordinal n itself is the carrier of Fin n. -/
def finSet : Nat → Nat → Formula
  | 0, y => isEmpty y
  | n + 1, y => exs 1 [finSet n 0, isSucc (y + 1) 0]

/-- `Y` is the set interpreting the type `A`. -/
def DenotesType : CoreTy → (Y : Nat) → Formula
  | .empty, Y => isEmpty Y
  | .unit, Y => isOne Y
  | .bool, Y => isTwo Y
  | .nat, Y => isOmega Y
  | .fin n, Y => finSet n Y
  | .fn A B, Y => exs 2 [DenotesType A 1, DenotesType B 0, isFunSp 1 0 (Y + 2)]

/-- `x` is an element of the set interpreting `A`. -/
def InType (A : CoreTy) (x : Nat) : Formula := exs 1 [DenotesType A 0, .mem (x + 1) 0]

/-- Environment after passing `k` binders. -/
def up (k : Nat) (ρ : Nat → Nat) : Nat → Nat := fun i => ρ i + k

/-- Extend an environment by a value for variable 0. -/
def cons (x : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => x
  | i + 1 => ρ i

/-- `y` is the value of the (constant-free) term. -/
def DenotesVal : (ρ : Nat → Nat) → CoreTm → (y : Nat) → Formula
  | ρ, .var i, y => .eq y (ρ i)
  | ρ, .emptyElim _ t, y => DenotesVal ρ t y
  | _, .unit, y => isEmpty y
  | _, .bfalse, y => isEmpty y
  | _, .btrue, y => isOne y
  -- `y` is a set of pairs with first components in `A`, and
  -- `∀ x ∈ A, ∃ z, z = t(x) ∧ z` is the only set with `⟨x, z⟩ ∈ y`
  | ρ, .lam A t, y =>
    exs 1 [DenotesType A 0, isDom 0 (y + 1),
      .all (.imp (.mem 0 1) (exs 1 [DenotesVal (cons 1 (up 3 ρ)) t 0, isIs (y + 3) 1 0]))]
  -- `∃ f a, f = t ∧ a = u ∧ ⟨a, y⟩ ∈ f`
  | ρ, .app t u, y =>
    exs 2 [DenotesVal (up 2 ρ) t 1, DenotesVal (up 2 ρ) u 0, isApp 1 0 (y + 2)]
  -- `∃ b u v, b = tb ∧ u = t0 ∧ v = t1 ∧ y = if b = ∅ then u else v`
  | ρ, .boolIf _ t0 t1 tb, y =>
    exs 3 [DenotesVal (up 3 ρ) tb 2, DenotesVal (up 3 ρ) t0 1, DenotesVal (up 3 ρ) t1 0,
      isIte 2 1 0 (y + 3)]
  | _, .zero, y => isEmpty y
  -- `∃ n, n = t ∧ y = n ∪ {n}`
  | ρ, .succ t, y => exs 1 [DenotesVal (up 1 ρ) t 0, isSucc (y + 1) 0]
  -- `∃ z s n, …`, and `y` is the value at `n` of the function defined by `z` and `s`
  | ρ, .natRec _ z s n, y =>
    exs 3 [DenotesVal (up 3 ρ) z 2, DenotesVal (up 3 ρ) s 1, DenotesVal (up 3 ρ) n 0,
      isRec 2 1 0 (y + 3)]
  -- not reached: constants have been unfolded
  | _, .const _, _ => .bot

/-- The first-order formula expressing a (constant-free) proposition. -/
def Truth : (ρ : Nat → Nat) → CoreProp → Formula
  | _, .top => .imp .bot .bot
  | _, .bot => .bot
  | ρ, .not φ => neg (Truth ρ φ)
  | ρ, .and φ ψ => conj (Truth ρ φ) (Truth ρ ψ)
  | ρ, .or φ ψ => disj (Truth ρ φ) (Truth ρ ψ)
  | ρ, .imp φ ψ => .imp (Truth ρ φ) (Truth ρ ψ)
  | ρ, .iff φ ψ => biimp (Truth ρ φ) (Truth ρ ψ)
  | ρ, .all A φ => .all (.imp (InType A 0) (Truth (cons 0 (up 1 ρ)) φ))
  | ρ, .ex A φ => exs 1 [InType A 0, Truth (cons 0 (up 1 ρ)) φ]
  -- both sides have a common value
  | ρ, .eq _ t u => exs 1 [DenotesVal (up 1 ρ) t 0, DenotesVal (up 1 ρ) u 0]

/-- `∀ Γ, Ξ → φ` as a closed proposition. -/
def closeProp (Γ : List CoreTy) (Ξ : List CoreProp) (φ : CoreProp) : CoreProp :=
  Γ.foldl (fun ψ A => .all A ψ) (Ξ.foldl (fun ψ h => .imp h ψ) φ)

/-- The sentence certified for `Γ; Ξ ⊢ φ` in the environment `E`: constants are unfolded, all
variables are quantified over the sets interpreting their types, and all hypotheses are premises. -/
def closeAllParams (E : CoreEnv) (Γ : List CoreTy) (Ξ : List CoreProp) (φ : CoreProp) : Formula :=
  Truth id ((closeProp Γ Ξ φ).unfold E.defs)

end Lean2ZFC.ZLeanCore
