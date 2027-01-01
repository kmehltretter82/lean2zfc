import Lean2ZFC.Logic

/-! Gödel–Gentzen translation into the implication, conjunction and falsity
fragment of minimal natural deduction. The typed combinators below supply
both the preservation proof and the proof terms emitted by the compiler. -/
namespace Lean2ZFC.ND
open Lean

def Formula.neg (p : Formula) : Formula := .imp p .bot

def negative : Formula → Formula
  | .atom i => (.atom i : Formula).neg.neg
  | .top => .top
  | .bot => .bot
  | .imp a b => .imp (negative a) (negative b)
  | .conj a b => .conj (negative a) (negative b)
  | .disj a b => (Formula.conj (negative a).neg (negative b).neg).neg

namespace Negative
open Formula

/-- Only the seven constructors needed in the image of the translation. -/
inductive Term : List Formula → Formula → Type where
  | hyp {Γ : List Formula} {p} (i : Nat) : Γ[i]? = some p → Term Γ p
  | truth {Γ} : Term Γ .top
  | intro {Γ p q} : Term (p :: Γ) q → Term Γ (.imp p q)
  | mp {Γ p q} : Term Γ (.imp p q) → Term Γ p → Term Γ q
  | pair {Γ p q} : Term Γ p → Term Γ q → Term Γ (.conj p q)
  | left {Γ p q} : Term Γ (.conj p q) → Term Γ p
  | right {Γ p q} : Term Γ (.conj p q) → Term Γ q

def Term.erase {Γ : List Formula} {a : Formula} : Term Γ a → Proof
  | .hyp i _ => .hyp i
  | .truth => .truth
  | @Term.intro _ p _ d => .intro p d.erase
  | .mp f x => .mp f.erase x.erase
  | .pair x y => .pair x.erase y.erase
  | .left x => .left x.erase
  | .right x => .right x.erase

theorem Term.sound {Γ : List Formula} {a : Formula} {m : Logic} : Term Γ a → Derives m Γ a
  | .hyp _ h => .hyp (List.mem_of_getElem? h)
  | .truth => .truth
  | .intro d => .intro d.sound
  | .mp f x => .mp f.sound x.sound
  | .pair x y => .pair x.sound y.sound
  | .left x => .left x.sound
  | .right x => .right x.sound

private def stableNeg {Γ : List Formula} (p : Formula) : Term Γ (.imp p.neg.neg.neg p.neg) :=
  .intro (.intro (.mp (.hyp 1 rfl) (.intro (.mp (.hyp 0 rfl) (.hyp 1 rfl)))))

/-- Stability is structural. To refute a conjunction, refute either
projection. For an implication, hold its premise fixed. -/
def stability {Γ : List Formula} (p : Formula) : Term Γ (.imp (negative p).neg.neg (negative p)) :=
  match p with
  | .atom i => stableNeg (neg (.atom i))
  | .disj x y => stableNeg (.conj (negative x).neg (negative y).neg)
  | .bot => .intro (.mp (.hyp 0 rfl) (.intro (.hyp 0 rfl)))
  | .top => .intro .truth
  | .imp _ y =>
    .intro (.intro (.mp (stability y) (.intro
      (.mp (.hyp 2 rfl) (.intro (.mp (.hyp 1 rfl) (.mp (.hyp 0 rfl) (.hyp 2 rfl))))))))
  | .conj x y =>
    .intro (.pair
      (.mp (stability x) (.intro (.mp (.hyp 1 rfl)
        (.intro (.mp (.hyp 1 rfl) (.left (.hyp 0 rfl)))))))
      (.mp (stability y) (.intro (.mp (.hyp 1 rfl)
        (.intro (.mp (.hyp 1 rfl) (.right (.hyp 0 rfl))))))))

variable {Γ : List Formula}

private def byCases (x y z : Formula) :
    Term Γ (.imp (negative (.disj x y))
      (.imp (negative (.imp x z)) (.imp (negative (.imp y z)) (negative z)))) :=
  .intro (.intro (.intro (.mp (stability z) (.intro
    (.mp (.hyp 3 rfl) (.pair
      (.intro (.mp (.hyp 1 rfl) (.mp (.hyp 3 rfl) (.hyp 0 rfl))))
      (.intro (.mp (.hyp 1 rfl) (.mp (.hyp 2 rfl) (.hyp 0 rfl))))))))))

private def injectL (p q : Formula) : Term Γ (.imp (negative p) (negative (.disj p q))) :=
  .intro (.intro (.mp (.left (.hyp 0 rfl)) (.hyp 1 rfl)))

private def injectR (p q : Formula) : Term Γ (.imp (negative q) (negative (.disj p q))) :=
  .intro (.intro (.mp (.right (.hyp 0 rfl)) (.hyp 1 rfl)))

private def explode (p : Formula) : Term Γ (.imp .bot (negative p)) :=
  .intro (.mp (stability p) (.intro (.hyp 1 rfl)))

private def excluded (p : Formula) : Term Γ (negative (.disj p p.neg)) :=
  .intro (.mp (.right (.hyp 0 rfl)) (.left (.hyp 0 rfl)))


theorem stable (p : Formula) : Derives .minimal Γ (.imp (negative p).neg.neg (negative p)) :=
  (stability p).sound

/-- Open derivations keep their context order, with every hypothesis translated. -/
theorem preservation {Δ : List Formula} {p : Formula} :
    Derives .classical Δ p → Derives .minimal (Δ.map negative) (negative p)
  | .hyp h => .hyp (List.mem_map_of_mem h)
  | .truth => .truth
  | .intro d => .intro (preservation d)
  | .mp f x => .mp (preservation f) (preservation x)
  | .pair l r => .pair (preservation l) (preservation r)
  | .left x => .left (preservation x)
  | .right x => .right (preservation x)
  | @Derives.inl _ _ x y d => .mp (injectL x y).sound (preservation d)
  | @Derives.inr _ _ x y d => .mp (injectR x y).sound (preservation d)
  | @Derives.cases _ _ x y z d l r =>
    .mp (.mp (.mp (byCases x y z).sound (preservation d)) (preservation l)) (preservation r)
  | @Derives.explosion _ _ x _ d => .mp (explode x).sound (preservation d)
  | @Derives.em _ _ x _ => (excluded x).sound


/-- Expand the nonminimal rules using closed combinators. Applying a closed
term to each already translated argument avoids capture under new binders. -/
private def expand (ctx : List Formula) (d : Proof) : Except String Proof := do
  let goal (x : Proof) := (infer .classical ctx x).map (·.val)
  match d with
  | .hyp i => return .hyp i
  | .truth => return .truth
  | .intro p x => return .intro (negative p) (← expand (p :: ctx) x)
  | .mp f x => return .mp (← expand ctx f) (← expand ctx x)
  | .pair l r => return .pair (← expand ctx l) (← expand ctx r)
  | .left x => return .left (← expand ctx x)
  | .right x => return .right (← expand ctx x)
  | .inl q x => return .mp (injectL (Γ := []) (← goal x) q).erase (← expand ctx x)
  | .inr p x => return .mp (injectR (Γ := []) p (← goal x)).erase (← expand ctx x)
  | .cases x l r =>
    let .disj p q ← goal x | throw "expected disjunction"
    let .imp _ z ← goal l | throw "expected implication"
    let elim := (byCases (Γ := []) p q z).erase
    return .mp (.mp (.mp elim (← expand ctx x)) (← expand ctx l)) (← expand ctx r)
  | .explosion p x => return .mp (explode (Γ := []) p).erase (← expand ctx x)
  | .em p => return (excluded (Γ := []) p).erase

def translate (ctx : List Formula) (p : Formula) (d : Proof) : Except String Proof := do
  let ⟨q, _⟩ ← infer .classical ctx d
  unless q == p do throw "classical proof differs from source statement"
  let result ← expand ctx d
  for m in [Logic.minimal, .intuitionistic] do
    let ⟨r, _⟩ ← infer m (ctx.map negative) result
    unless r == negative p do throw "incorrect translated conclusion"
  return result

def format := "lean2zfc.nd.gg.v1"

/-- The certificate is a minimal proof. The original formula is metadata
checked by recomputing its translation, never a new assumption. -/
def document (p : Formula) (d : Proof) : Json :=
  Json.mkObj [("format", .str format), ("logic", .str "minimal"), ("theory", .str "none"),
    ("source", toJson p), ("statement", toJson (negative p)), ("proof", toJson d)]

def checkDocument (doc : Json) : Except String Unit := do
  let p ← doc.getObjValAs? Formula "source"
  let d ← doc.getObjValAs? Proof "proof"
  unless doc == document p d do throw "malformed certificate or incorrect negative translation"
  discard <| check .minimal (negative p) d
  discard <| check .intuitionistic (negative p) d

end Negative
end Lean2ZFC.ND
