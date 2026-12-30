import Lean2ZFC.PureZFC.Builder

namespace Lean2ZFC.PureZFC

open Formula
open Builder

def charAt (k : Nat) (Q : Formula) : Formula :=
  .all (.biimp (.mem 0 (k + 1)) Q)

def char (Q : Formula) : Formula :=
  charAt 0 Q

namespace Builder

def exOfEx (p : Proof) (hyps : List Formula) (ψ : Formula)
    (convert : Proof → Builder Proof) : Builder Proof := do
  match p.seq.concl with
  | .imp (.all (.imp φ .bot)) .bot =>
    let d := p.seq.depth
    let h₀ ← hyp (d + 1) φ
    let h ← weakenTo h₀ (hyps.map (Formula.shift 0 1) ++ [φ])
    let converted ← convert h
    let shifted ← exIntro converted (ψ.shift 1 1) 0
    let q ← impIntro shifted φ
    exElim p q hyps (.ex ψ)
  | _ => throw "exOfEx premise is not an existence"

def exuOfEx (p : Proof) (hyps : List Formula) (φ : Formula)
    (makeUnique : Proof → Builder Proof) : Builder Proof := do
  let d := p.seq.depth
  let h₀ ← hyp (d + 1) φ
  let h ← weakenTo h₀ (hyps.map (Formula.shift 0 1) ++ [φ])
  let result ← makeUnique h
  let q ← impIntro result φ
  exElim p q hyps (.exu φ)

def uniquenessOfExt (h : Proof) (_hyps : List Formula) : Builder Proof := do
  let φ := h.seq.concl
  let d₁ := h.seq.depth
  let d := d₁ - 1
  let C₁ := h.seq.hyps
  let C₂ := C₁.map (Formula.shift 0 1)
  let current ← liftDepth h
  let otherFormula := φ.shift 1 1
  let other₀ ← hyp (d + 2) otherFormula
  let other ← weakenTo other₀ (C₂ ++ [otherFormula])
  let ext₀ ← ax (d + 2) .ext
  let ext₁ ← allElim ext₀ 0
  let ext₂ ← allElim ext₁ 1
  let C₃ := (C₂ ++ [otherFormula]).map (Formula.shift 0 1)
  let currentZ₀ ← liftDepth current
  let currentZ ← weakenTo currentZ₀ C₃
  let otherZ₀ ← liftDepth other
  let otherZ ← weakenTo otherZ₀ C₃
  let hx ← allElim currentZ 0
  let hy ← allElim otherZ 0
  let zy ← hyp (d + 3) (.mem 0 1)
  let hyForward ← iffElimL hy
  let q₁ ← mp hyForward zy
  let hxBackward ← iffElimR hx
  let zx ← mp hxBackward q₁
  let forward ← impIntro zx (.mem 0 1)
  let xz ← hyp (d + 3) (.mem 0 2)
  let hxForward ← iffElimL hx
  let q₂ ← mp hxForward xz
  let hyBackward ← iffElimR hy
  let zy' ← mp hyBackward q₂
  let backward ← impIntro zy' (.mem 0 2)
  let members ← iffIntro forward backward
  let allMembers ← allIntro members (d + 2) (C₂ ++ [otherFormula])
  let equality ← mp ext₂ allMembers
  let implication ← impIntro equality otherFormula
  allIntro implication d₁ C₁

def uniqueExistsOfExt (p : Proof) (hyps : List Formula) (Q : Formula) : Builder Proof := do
  let φ := char Q
  exuOfEx p hyps φ (fun h => do
    let unique ← uniquenessOfExt h hyps
    exuIntro h unique (φ.shift 1 1) 0)

def emptyCharacterization (h : Proof) : Builder Proof := do
  let C₁ := h.seq.hyps
  let lifted ← liftDepth h
  let notMem ← allElim lifted 0
  let hz ← hyp (h.seq.depth + 1) (.mem 0 1)
  let contradiction ← mp notMem hz
  let forward ← impIntro contradiction (.mem 0 1)
  let bottom ← hyp (h.seq.depth + 1) .bot
  let mem ← exFalso bottom (.mem 0 1)
  let backward ← impIntro mem .bot
  let iff ← iffIntro forward backward
  allIntro iff h.seq.depth C₁

def emptyExists : Builder Proof := do
  let empty ← ax 0 .emptySet
  exOfEx empty [] (char .bot) emptyCharacterization

def emptyUnique : Builder Proof := do
  let exProof ← emptyExists
  uniqueExistsOfExt exProof [] .bot

def infinityEmptyConsequence : Builder Proof := do
  let infinity ← ax 0 .infinity
  exOfEx infinity [] (.ex (.conj (.mem 0 1) (.all (.neg (.mem 0 1))))) (fun h => andElimL h)

def infinitySuccessorConsequence : Builder Proof := do
  let infinity ← ax 0 .infinity
  exOfEx infinity [] (.all (.imp (.mem 0 1)
    (.ex (.conj (.mem 0 2) (.all (.biimp (.mem 0 1) (.disj (.mem 0 2) (.eq 0 2)))))))) (fun h => andElimR h)

def pairingUniqueAt : Builder Proof := do
  let pairing ← ax 2 .pairing
  let outer ← allElim pairing 1
  let exProof ← allElim outer 0
  uniqueExistsOfExt exProof [] (.disj (.eq 0 3) (.eq 0 2))

def pairingUnique : Builder Proof := do
  let p ← pairingUniqueAt
  let inner ← allIntro p 1 []
  allIntro inner 0 []

def unionUniqueAt : Builder Proof := do
  let union ← ax 1 .union
  let exProof ← allElim union 0
  uniqueExistsOfExt exProof [] (.ex (.conj (.mem 0 3) (.mem 1 0)))

def unionUnique : Builder Proof := do
  let p ← unionUniqueAt
  allIntro p 0 []

def powersetUniqueAt : Builder Proof := do
  let powerset ← ax 1 .powerset
  let exProof ← allElim powerset 0
  uniqueExistsOfExt exProof [] (.all (.imp (.mem 0 1) (.mem 0 3)))

def powersetUnique : Builder Proof := do
  let p ← powersetUniqueAt
  allIntro p 0 []

def unitCharacterization (h : Proof) : Builder Proof := do
  let lifted ← liftDepth h
  let iff ← allElim lifted 0
  let hz ← hyp (h.seq.depth + 1) (.mem 0 1)
  let forwardIff ← iffElimL iff
  let disjunction ← mp forwardIff hz
  let left ← idImp (h.seq.depth + 1) (.eq 0 2)
  let right ← idImp (h.seq.depth + 1) (.eq 0 2)
  let equality ← orElim disjunction left right
  let forward ← impIntro equality (.mem 0 1)
  let equality' ← hyp (h.seq.depth + 1) (.eq 0 2)
  let disjunction' ← orIntroL equality' (.eq 0 2)
  let backwardIff ← iffElimR iff
  let mem ← mp backwardIff disjunction'
  let backward ← impIntro mem (.eq 0 2)
  let result ← iffIntro forward backward
  allIntro result h.seq.depth h.seq.hyps

def unitUniqueAt : Builder Proof := do
  let pairing ← ax 1 .pairing
  let outer ← allElim pairing 0
  let exProof ← allElim outer 0
  let converted ← exOfEx exProof [] (char (.eq 0 2)) unitCharacterization
  uniqueExistsOfExt converted [] (.eq 0 2)

def unitUnique : Builder Proof := do
  let p ← unitUniqueAt
  let implication ← impIntro p (char .bot)
  allIntro implication 0 []

def boolUniqueAt : Builder Proof := do
  let pairing ← ax 2 .pairing
  let outer ← allElim pairing 1
  let exProof ← allElim outer 0
  uniqueExistsOfExt exProof [] (.disj (.eq 0 3) (.eq 0 2))

def boolUnique : Builder Proof := do
  let p ← boolUniqueAt
  let unit ← impIntro p (charAt 0 (.eq 0 2))
  let empty ← impIntro unit (charAt 1 .bot)
  let inner ← allIntro empty 1 []
  allIntro inner 0 []

def kuratowskiUniqueAt : Builder Proof := do
  let pairing ← ax 4 .pairing
  let outer ← allElim pairing 1
  let exProof ← allElim outer 0
  uniqueExistsOfExt exProof [] (.disj (.eq 0 3) (.eq 0 2))

def kuratowskiUnique : Builder Proof := do
  let p ← kuratowskiUniqueAt
  let pair ← impIntro p (charAt 0 (.disj (.eq 0 4) (.eq 0 3)))
  let singleton ← impIntro pair (charAt 1 (.eq 0 4))
  let t ← allIntro singleton 3 []
  let s ← allIntro t 2 []
  let y ← allIntro s 1 []
  allIntro y 0 []

end Builder

end Lean2ZFC.PureZFC
