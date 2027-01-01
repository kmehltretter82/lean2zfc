import Lean.Data.Json

/-! Propositional natural deduction, independent of the set-theoretic calculus.
A successful inference carries a kernel proof of the corresponding judgement. -/

namespace Lean2ZFC.ND
open Lean

inductive Logic where
  | minimal | intuitionistic | classical
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Formula where
  | atom (i : Nat)
  | top | bot
  | imp (p q : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Proof where
  | hyp (i : Nat)
  | truth
  | intro (p : Formula) (d : Proof)
  | mp (f x : Proof)
  | pair (a b : Proof)
  | left (d : Proof)
  | right (d : Proof)
  | inl (q : Formula) (d : Proof)
  | inr (p : Formula) (d : Proof)
  | cases (d l r : Proof)
  | explosion (p : Formula) (d : Proof)
  | em (p : Formula)
  deriving Repr, ToJson, FromJson

inductive Derives (m : Logic) : List Formula → Formula → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives m Γ p
  | truth {Γ} : Derives m Γ .top
  | intro {Γ p q} : Derives m (p :: Γ) q → Derives m Γ (.imp p q)
  | mp {Γ p q} : Derives m Γ (.imp p q) → Derives m Γ p → Derives m Γ q
  | pair {Γ p q} : Derives m Γ p → Derives m Γ q → Derives m Γ (.conj p q)
  | left {Γ p q} : Derives m Γ (.conj p q) → Derives m Γ p
  | right {Γ p q} : Derives m Γ (.conj p q) → Derives m Γ q
  | inl {Γ p q} : Derives m Γ p → Derives m Γ (.disj p q)
  | inr {Γ p q} : Derives m Γ q → Derives m Γ (.disj p q)
  | cases {Γ p q r} : Derives m Γ (.disj p q) → Derives m Γ (.imp p r) →
      Derives m Γ (.imp q r) → Derives m Γ r
  | explosion {Γ p} : m ≠ .minimal → Derives m Γ .bot → Derives m Γ p
  | em {Γ p} : m = .classical → Derives m Γ (.disj p (.imp p .bot))

def infer (m : Logic) (Γ : List Formula) (d : Proof) :
    Except String {p // Derives m Γ p} := do
  match d with
  | .hyp i =>
    if h : i < Γ.length then return ⟨Γ[i], .hyp (List.getElem_mem h)⟩
    throw "unbound hypothesis"
  | .truth => return ⟨.top, .truth⟩
  | .intro p a =>
    let ⟨q, h⟩ ← infer m (p :: Γ) a
    return ⟨.imp p q, .intro h⟩
  | .mp f x =>
    let ⟨.imp p q, hf⟩ ← infer m Γ f | throw "expected implication"
    let ⟨r, hx⟩ ← infer m Γ x
    if e : r = p then return ⟨q, .mp hf (e ▸ hx)⟩
    throw "implication premise mismatch"
  | .pair a b =>
    let ⟨p, ha⟩ ← infer m Γ a
    let ⟨q, hb⟩ ← infer m Γ b
    return ⟨.conj p q, .pair ha hb⟩
  | .left a =>
    let ⟨.conj p _, h⟩ ← infer m Γ a | throw "expected conjunction"
    return ⟨p, .left h⟩
  | .right a =>
    let ⟨.conj _ q, h⟩ ← infer m Γ a | throw "expected conjunction"
    return ⟨q, .right h⟩
  | .inl q a =>
    let ⟨p, h⟩ ← infer m Γ a
    return ⟨.disj p q, .inl h⟩
  | .inr p a =>
    let ⟨q, h⟩ ← infer m Γ a
    return ⟨.disj p q, .inr h⟩
  | .cases a l r =>
    let ⟨.disj p q, h⟩ ← infer m Γ a | throw "expected disjunction"
    let ⟨.imp u v, hl⟩ ← infer m Γ l | throw "expected left branch"
    let ⟨.imp w z, hr⟩ ← infer m Γ r | throw "expected right branch"
    if el : Formula.imp u v = .imp p v then
      if er : Formula.imp w z = .imp q v then return ⟨v, .cases h (el ▸ hl) (er ▸ hr)⟩
    throw "case branches mismatch"
  | .explosion p a =>
    if hm : m ≠ .minimal then
      let ⟨.bot, h⟩ ← infer m Γ a | throw "expected falsity"
      return ⟨p, .explosion hm h⟩
    throw "minimal logic forbids explosion"
  | .em p =>
    if hm : m = .classical then return ⟨.disj p (.imp p .bot), .em hm⟩
    throw "excluded middle requires classical logic"

def check (m : Logic) (p : Formula) (d : Proof) : Except String (PLift (Derives m [] p)) := do
  let ⟨q, h⟩ ← infer m [] d
  if e : q = p then return ⟨e ▸ h⟩
  throw "proof conclusion differs from source statement"

def format := "lean2zfc.nd.v1"

def document (m : Logic) (p : Formula) (d : Proof) : Json :=
  Json.mkObj [("format", .str format), ("logic", toJson m), ("theory", .str "none"),
    ("statement", toJson p), ("proof", toJson d)]

def checkDocument (doc : Json) : Except String Logic := do
  let m ← doc.getObjValAs? Logic "logic"
  let p ← doc.getObjValAs? Formula "statement"
  let d ← doc.getObjValAs? Proof "proof"
  unless doc == document m p d do throw "malformed natural deduction certificate"
  discard <| check m p d
  return m

end Lean2ZFC.ND
