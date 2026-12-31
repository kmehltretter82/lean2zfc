import Lean2ZFC.PureZFC.Derivable
import Lean2ZFC.ZF.Lib

/-!
# Relational definitions as `PureZFC` formulas (spec §3.1)

**Part of the trusted reading of certified statements.** Arguments are free variables. Inside a
binder every outer variable is one higher, hence the `+ 1`s.

Each definition is followed by a theorem saying that it holds in a structure `(M, E)` exactly when
the ordinary Lean definition of the same notion in `Lean2ZFC/ZF/Lib.lean` does. Reading those Lean
definitions is therefore enough to know what the formulas mean.
-/

namespace Lean2ZFC.PureZFC

open Formula

namespace Formula

/-- `∀ x₁ … x_k, φ` -/
def alls : Nat → Formula → Formula
  | 0, φ => φ
  | k + 1, φ => .all (alls k φ)

/-- `∃ x₁ … x_k, φ₁ ∧ … ∧ φ_n`, written as `¬ ∀ x₁ … x_k, φ₁ → … → φ_n → ⊥`. This avoids the double
negations of nested `ex` and `conj`, and with them many proof steps. -/
def exs (k : Nat) (φs : List Formula) : Formula := neg (alls k (φs.foldr .imp .bot))

def isEmpty (y : Nat) : Formula := .all (neg (.mem 0 (y + 1)))
def isOne (y : Nat) : Formula := .all (biimp (.mem 0 (y + 1)) (isEmpty 0))
def isTwo (y : Nat) : Formula := .all (biimp (.mem 0 (y + 1)) (disj (isEmpty 0) (isOne 0)))
/-- `p = {{a}, {a, b}}`: the elements of `p` are the subsets of `{a, b}` that contain `a`. The
equivalence with the usual definition is `sat_isOPair_kuratowski` below. -/
def isOPair (p a b : Nat) : Formula :=
  .all (biimp (.mem 0 (p + 1))
    (exs 0 [.mem (a + 1) 0, .all (.imp (.mem 0 1) (disj (.eq 0 (a + 2)) (.eq 0 (b + 2))))]))
def isApp (f a y : Nat) : Formula := exs 1 [isOPair 0 (a + 1) (y + 1), .mem 0 (f + 1)]
/-- `g` is a set of pairs whose first components lie in `Y` -/
def isDom (Y g : Nat) : Formula :=
  .all (.imp (.mem 0 (g + 1)) (exs 2 [.mem 1 (Y + 3), isOPair 2 1 0]))
/-- `y` is the only set with `⟨a, y⟩ ∈ f`, that is, `f a = y` -/
def isIs (f a y : Nat) : Formula :=
  exs 0 [isApp f a y, .all (.imp (isApp (f + 1) (a + 1) 0) (.eq 0 (y + 1)))]
def isFun (A B f : Nat) : Formula :=
  exs 0 [isDom A f, .all (.imp (.mem 0 (A + 1)) (exs 1 [.mem 0 (B + 2), isIs (f + 2) 1 0]))]
def isFunSp (A B F : Nat) : Formula := .all (biimp (.mem 0 (F + 1)) (isFun (A + 1) (B + 1) 0))
/-- `y = if b = ∅ then u else v` -/
def isIte (b u v y : Nat) : Formula :=
  exs 0 [.imp (isEmpty b) (.eq y u), .imp (neg (isEmpty b)) (.eq y v)]

/-- `s = n ∪ {n}` -/
def isSucc (s n : Nat) : Formula :=
  .all (biimp (.mem 0 (s + 1)) (disj (.mem 0 (n + 1)) (.eq 0 (n + 1))))
def isInduct (I : Nat) : Formula :=
  exs 0 [exs 1 [.mem 0 (I + 1), isEmpty 0],
    .all (.imp (.mem 0 (I + 1)) (exs 1 [.mem 0 (I + 2), isSucc 0 1]))]
def isOmega (N : Nat) : Formula :=
  .all (biimp (.mem 0 (N + 1)) (.all (.imp (isInduct 0) (.mem 1 0))))
def isRecClosed (z s R : Nat) : Formula :=
  exs 0 [.all (.imp (isEmpty 0) (isApp (R + 1) 0 (z + 1))),
    -- `∀ n v m g w`: the indices are 4, 3, 2, 1, 0
    alls 5 (.imp (isApp (R + 5) 4 3) (.imp (isSucc 2 4)
      (.imp (isApp (s + 5) 4 1) (.imp (isApp 1 3 0) (isApp (R + 5) 2 0)))))]
/-- `y` is the value at `n` of the function defined by recursion from `z` and `s` -/
def isRec (z s n y : Nat) : Formula :=
  .all (.imp (isRecClosed (z + 1) (s + 1) 0) (isApp 0 (n + 1) (y + 1)))

end Formula

section Meaning
variable {M : Type} (E : M → M → Prop) (v : Nat → M)

theorem sat_neg (φ : Formula) : Sat E v (neg φ) ↔ ¬ Sat E v φ := Iff.rfl
theorem sat_imp (φ ψ : Formula) : Sat E v (.imp φ ψ) ↔ (Sat E v φ → Sat E v ψ) := Iff.rfl
theorem sat_conj (φ ψ : Formula) : Sat E v (conj φ ψ) ↔ Sat E v φ ∧ Sat E v ψ := by
  simp [conj, neg, Sat]
theorem sat_disj (φ ψ : Formula) : Sat E v (disj φ ψ) ↔ Sat E v φ ∨ Sat E v ψ := by
  simp only [disj, neg, Sat]
  by_cases h : Sat E v φ <;> simp [h]
theorem sat_biimp (φ ψ : Formula) : Sat E v (biimp φ ψ) ↔ (Sat E v φ ↔ Sat E v ψ) := by
  simp only [biimp, sat_conj, Sat]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem sat_all (φ : Formula) : Sat E v (.all φ) ↔ ∀ x, Sat E (scons x v) φ := Iff.rfl
theorem sat_ex (φ : Formula) : Sat E v (ex φ) ↔ ∃ x, Sat E (scons x v) φ := by
  simp [ex, neg, Sat]
theorem sat_mem (i j : Nat) : Sat E v (.mem i j) ↔ E (v i) (v j) := Iff.rfl
theorem sat_eq (i j : Nat) : Sat E v (.eq i j) ↔ v i = v j := Iff.rfl
theorem sat_bot : Sat E v .bot ↔ False := Iff.rfl

theorem sat_exs_succ (k : Nat) (φs : List Formula) :
    Sat E v (exs (k + 1) φs) ↔ ∃ x, Sat E (scons x v) (exs k φs) := by
  simp [exs, alls, neg, Sat]
theorem sat_exs_cons (φ ψ : Formula) (φs : List Formula) :
    Sat E v (exs 0 (φ :: ψ :: φs)) ↔ Sat E v φ ∧ Sat E v (exs 0 (ψ :: φs)) := by
  simp [exs, alls, neg, Sat]
theorem sat_exs_one (φ : Formula) : Sat E v (exs 0 [φ]) ↔ Sat E v φ := by
  simp [exs, alls, neg, Sat]

theorem sat_isEmpty (y : Nat) : Sat E v (isEmpty y) ↔ ZF.Empt E (v y) := Iff.rfl

theorem sat_isOne (y : Nat) : Sat E v (isOne y) ↔ ZF.One E (v y) := by
  simp only [scons_zero, scons_succ, isOne, sat_all, sat_biimp, sat_mem, sat_isEmpty, ZF.One]

theorem sat_isTwo (y : Nat) : Sat E v (isTwo y) ↔ ZF.Two E (v y) := by
  simp only [scons_zero, scons_succ, isTwo, sat_all, sat_biimp, sat_disj, sat_mem, sat_isEmpty, sat_isOne, ZF.Two]

theorem sat_isOPair (p a b : Nat) : Sat E v (isOPair p a b) ↔ ZF.OPair E (v p) (v a) (v b) := by
  simp only [scons_zero, scons_succ, isOPair, sat_all, sat_biimp, sat_exs_cons, sat_exs_one, sat_imp, sat_disj,
    sat_mem, sat_eq, ZF.OPair]

theorem sat_isOPair_kuratowski (p a b : Nat) : Sat E v (isOPair p a b) ↔
    ∀ z, E z (v p) ↔ ZF.UPair E z (v a) (v a) ∨ ZF.UPair E z (v a) (v b) :=
  (sat_isOPair E v p a b).trans (ZF.opair_iff E _ _ _)

theorem sat_isApp (f a y : Nat) : Sat E v (isApp f a y) ↔ ZF.App E (v f) (v a) (v y) := by
  simp only [scons_zero, scons_succ, isApp, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_mem, sat_isOPair, ZF.App]

theorem sat_isDom (Y g : Nat) : Sat E v (isDom Y g) ↔ ZF.Dom E (v Y) (v g) := by
  simp only [scons_zero, scons_succ, isDom, sat_all, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_imp, sat_mem,
    sat_isOPair, ZF.Dom]

theorem sat_isIs (f a y : Nat) : Sat E v (isIs f a y) ↔ ZF.Is E (v f) (v a) (v y) := by
  simp only [scons_zero, scons_succ, isIs, sat_all, sat_exs_cons, sat_exs_one, sat_imp, sat_eq, sat_isApp, ZF.Is]

theorem sat_isFun (A B f : Nat) : Sat E v (isFun A B f) ↔ ZF.IsFun E (v A) (v B) (v f) := by
  simp only [scons_zero, scons_succ, isFun, sat_all, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_imp, sat_mem, sat_isDom,
    sat_isIs, ZF.IsFun]

theorem sat_isFunSp (A B F : Nat) : Sat E v (isFunSp A B F) ↔ ZF.FunSp E (v A) (v B) (v F) := by
  simp only [scons_zero, scons_succ, isFunSp, sat_all, sat_biimp, sat_mem, sat_isFun, ZF.FunSp]

theorem sat_isIte (b u w y : Nat) :
    Sat E v (isIte b u w y) ↔ ZF.Ite E (v b) (v u) (v w) (v y) := by
  simp only [isIte, sat_exs_cons, sat_exs_one, sat_imp, sat_neg, sat_eq, sat_isEmpty, ZF.Ite]

theorem sat_isSucc (s n : Nat) : Sat E v (isSucc s n) ↔ ZF.Succ E (v s) (v n) := by
  simp only [scons_zero, scons_succ, isSucc, sat_all, sat_biimp, sat_disj, sat_mem, sat_eq, ZF.Succ]

theorem sat_isInduct (I : Nat) : Sat E v (isInduct I) ↔ ZF.Induct E (v I) := by
  simp only [scons_zero, scons_succ, isInduct, sat_all, sat_exs_succ, sat_exs_cons, sat_exs_one, sat_imp, sat_mem,
    sat_isEmpty, sat_isSucc, ZF.Induct]

theorem sat_isOmega (N : Nat) : Sat E v (isOmega N) ↔ ZF.Omega E (v N) := by
  simp only [scons_zero, scons_succ, isOmega, sat_all, sat_biimp, sat_imp, sat_mem, sat_isInduct,
    ZF.Omega]

theorem sat_isRecClosed (z s R : Nat) :
    Sat E v (isRecClosed z s R) ↔ ZF.RecClosed E (v z) (v s) (v R) := by
  simp only [scons_zero, scons_succ, isRecClosed, alls, sat_all, sat_exs_cons, sat_exs_one, sat_imp, sat_isEmpty,
    sat_isApp, sat_isSucc, ZF.RecClosed]

theorem sat_isRec (z s n y : Nat) :
    Sat E v (isRec z s n y) ↔ ZF.Rec E (v z) (v s) (v n) (v y) := by
  simp only [scons_zero, scons_succ, isRec, sat_all, sat_imp, sat_isRecClosed, sat_isApp, ZF.Rec]

end Meaning

end Lean2ZFC.PureZFC
