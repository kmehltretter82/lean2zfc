import Lean2ZFC.IZF.Deduction

/-! Executable proof terms. The checker reconstructs a derivation in the
selected theory. Only the caller supplies the theory and expected statement. -/

namespace Lean2ZFC.IZF

inductive Proof where
  | hyp (index : Nat)
  | ax (a : Axiom)
  | absurd (goal : Formula) (d : Proof)
  | impI (premise : Formula) (body : Proof)
  | impE (f x : Proof)
  | andI (l r : Proof)
  | andL (d : Proof)
  | andR (d : Proof)
  | orL (right : Formula) (d : Proof)
  | orR (left : Formula) (d : Proof)
  | orE (d l r : Proof)
  | allI (body : Proof)
  | allE (i : Nat) (d : Proof)
  | exI (body : Formula) (witness : Nat) (d : Proof)
  | exE (goal : Formula) (existence branch : Proof)
  | eqRefl (i : Nat)
  | eqSubst (body : Formula) (e d : Proof)
  | fresh (goal : Formula) (d : Proof)
  deriving Repr

/-- A statement and a candidate proof. The caller supplies the theory. -/
abbrev Certificate := Formula × Proof

private def checkScope (depth : Nat) (p : Formula) : Except String Unit := do
  unless p.wfAt depth do throw s!"formula has an unbound variable at depth {depth}"

private def variableAt (depth i : Nat) : Except String Unit := do
  unless i < depth do throw s!"variable {i} is out of scope at depth {depth}"

/-- `depth` counts variables. The head of Γ is hypothesis zero. -/
def infer (t : Theory) (depth : Nat) (Γ : List Formula) (d : Proof) :
    Except String {p // Derives t Γ p} := do
  match d with
  | .hyp i =>
    if h : i < Γ.length then return ⟨Γ[i], .hyp (List.getElem_mem h)⟩
    throw "unbound hypothesis"
  | .ax a =>
    if h : t.allows a = true then
      checkScope depth a.formula
      return ⟨a.formula, .ax a h⟩
    if t == .logic then throw "set axiom in pure logic"
    throw "weak continuity requires izf with brouwer"
  | .absurd goal a =>
    checkScope depth goal
    let ⟨.bot, h⟩ ← infer t depth Γ a | throw "expected falsity"
    return ⟨goal, .absurd h⟩
  | .impI p a =>
    checkScope depth p
    let ⟨q, h⟩ ← infer t depth (p :: Γ) a
    return ⟨.imp p q, .impI h⟩
  | .impE f x =>
    let ⟨.imp p q, hf⟩ ← infer t depth Γ f | throw "expected implication"
    let ⟨r, hx⟩ ← infer t depth Γ x
    if e : r = p then return ⟨q, .impE hf (e ▸ hx)⟩
    throw "implication premise mismatch"
  | .andI a b =>
    let ⟨p, ha⟩ ← infer t depth Γ a
    let ⟨q, hb⟩ ← infer t depth Γ b
    return ⟨.conj p q, .andI ha hb⟩
  | .andL a =>
    let ⟨.conj p _, h⟩ ← infer t depth Γ a | throw "expected conjunction"
    return ⟨p, .andL h⟩
  | .andR a =>
    let ⟨.conj _ q, h⟩ ← infer t depth Γ a | throw "expected conjunction"
    return ⟨q, .andR h⟩
  | .orL q a =>
    checkScope depth q
    let ⟨p, h⟩ ← infer t depth Γ a
    return ⟨.disj p q, .orL h⟩
  | .orR p a =>
    checkScope depth p
    let ⟨q, h⟩ ← infer t depth Γ a
    return ⟨.disj p q, .orR h⟩
  | .orE a l r =>
    let ⟨.disj p q, h⟩ ← infer t depth Γ a | throw "expected disjunction"
    let ⟨u, hl⟩ ← infer t depth (p :: Γ) l
    let ⟨v, hr⟩ ← infer t depth (q :: Γ) r
    if e : v = u then return ⟨u, .orE h hl (e ▸ hr)⟩
    throw "case conclusions differ"
  | .allI a =>
    let ⟨p, h⟩ ← infer t (depth+1) (Γ.map Formula.shift) a
    return ⟨.all p, .allI h⟩
  | .allE i a =>
    variableAt depth i
    let ⟨.all p, h⟩ ← infer t depth Γ a | throw "expected universal quantifier"
    return ⟨p.inst i, .allE i h⟩
  | .exI p i a =>
    checkScope (depth+1) p
    variableAt depth i
    let ⟨q, h⟩ ← infer t depth Γ a
    if e : q = p.inst i then return ⟨.ex p, .exI i (e ▸ h)⟩
    throw "witness does not establish existential body"
  | .exE goal a b =>
    checkScope depth goal
    let ⟨.ex p, h⟩ ← infer t depth Γ a | throw "expected existential quantifier"
    let ⟨q, hb⟩ ← infer t (depth+1) (p :: Γ.map Formula.shift) b
    if e : q = goal.shift then return ⟨goal, .exE h (e ▸ hb)⟩
    throw "existential branch must prove the shifted goal"
  | .eqRefl i =>
    variableAt depth i
    return ⟨.eq i i, .eqRefl i⟩
  | .eqSubst p a b =>
    checkScope (depth+1) p
    let ⟨.eq i j, h⟩ ← infer t depth Γ a | throw "expected equality"
    let ⟨q, hb⟩ ← infer t depth Γ b
    if e : q = p.inst i then return ⟨p.inst j, .eqSubst p h (e ▸ hb)⟩
    throw "equality substitution premise mismatch"
  | .fresh goal a =>
    checkScope depth goal
    let ⟨p, h⟩ ← infer t (depth+1) (Γ.map Formula.shift) a
    if e : p = goal.shift then return ⟨goal, .fresh (e ▸ h)⟩
    throw "fresh parameter must not escape"

/-- Successful checking carries the closed derivation as evidence. -/
def check (t : Theory) (goal : Formula) (d : Proof) :
    Except String (PLift (Derives t [] goal)) := do
  checkScope 0 goal
  let ⟨p, h⟩ ← infer t 0 [] d
  if e : p = goal then return ⟨e ▸ h⟩
  throw "proof conclusion differs from expected statement"

private theorem ofSuccess {P : Prop} : ∀ r : Except String (PLift P), r.isOk → P
  | .ok h, _ => h.down
  | .error _, h => nomatch h

theorem check_derives {t : Theory} {p : Formula} {d : Proof} (ok : (check t p d).isOk) :
    Derives t [] p :=
  ofSuccess (check t p d) ok

end Lean2ZFC.IZF
