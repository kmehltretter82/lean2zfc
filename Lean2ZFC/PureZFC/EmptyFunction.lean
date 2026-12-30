import Lean2ZFC.PureZFC.Function

namespace Lean2ZFC.PureZFC

open Formula
open Builder

namespace Builder

def fnToEmpty (hFn hEmptyDomain : Proof) (_B _A : Nat) : Builder Proof := do
  let C := hFn.seq.hyps
  let subset ← andElimL hFn
  let subsetLifted ← liftDepth subset
  let subsetInst ← allElim subsetLifted 0
  let hz₀ ← hyp (hFn.seq.depth + 1) (.mem 0 1)
  let hz ← weakenTo hz₀ (C.map (Formula.shift 0 1) ++ [.mem 0 1])
  let subsetInst' ← weakenTo subsetInst hz.seq.hyps
  let product ← mp subsetInst' hz
  let contradiction ← elimEx product product.seq.hyps .bot (fun hx => do
    elimEx hx hx.seq.hyps .bot (fun hxy => do
      let hxA ← andElimL hxy
      let emptyDomain ← liftBy 3 hEmptyDomain
      let emptyInst ← allElim emptyDomain 1
      let forward ← iffElimL emptyInst
      mp forward hxA))
  let forward ← impIntro contradiction (.mem 0 1)
  let bottom ← hyp (hFn.seq.depth + 1) .bot
  let mem ← exFalso bottom (.mem 0 1)
  let backward ← impIntro mem .bot
  let result ← iffIntro forward backward
  allIntro result hFn.seq.depth C

def emptyToFn (hEmpty hEmptyDomain : Proof) (B A : Nat) : Builder Proof := do
  let C := hEmpty.seq.hyps
  let C' := C.map (Formula.shift 0 1)
  let hw₀ ← hyp (hEmpty.seq.depth + 1) (.mem 0 1)
  let hw ← weakenTo hw₀ (C' ++ [.mem 0 1])
  let emptyLifted₀ ← liftDepth hEmpty
  let emptyLifted ← weakenTo emptyLifted₀ hw.seq.hyps
  let emptyInst ← allElim emptyLifted 0
  let emptyForward ← iffElimL emptyInst
  let contradiction ← mp emptyForward hw
  let product ← exFalso contradiction (productPair (B + 1) (A + 1))
  let subsetImp ← impIntro product (.mem 0 1)
  let subset ← allIntro subsetImp hEmpty.seq.depth C
  let hx₀ ← hyp (hEmpty.seq.depth + 1) (.mem 0 (A + 1))
  let hx ← weakenTo hx₀ (C' ++ [.mem 0 (A + 1)])
  let emptyDomainLifted₀ ← liftDepth hEmptyDomain
  let emptyDomainLifted ← weakenTo emptyDomainLifted₀ hx.seq.hyps
  let emptyDomainInst ← allElim emptyDomainLifted 0
  let emptyDomainForward ← iffElimL emptyDomainInst
  let contradiction' ← mp emptyDomainForward hx
  let unique ← exFalso contradiction'
    (.exu (.conj (.mem 0 (B + 2)) (pairMembership 2 1 0)))
  let functionImp ← impIntro unique (.mem 0 (A + 1))
  let functionProof ← allIntro functionImp hEmpty.seq.depth C
  andIntro subset functionProof

def emptyFnCharacterization : Builder Proof := do
  let emptyDomain₀ ← hyp 3 (charAt 2 .bot)
  let fn₀ ← hyp 3 (fnQ 1 2)
  let empty₀ ← hyp 3 (charAt 0 .bot)
  let H := [charAt 2 .bot]
  let emptyDomain ← weakenTo emptyDomain₀ (H ++ [fnQ 1 2])
  let fn ← weakenTo fn₀ (H ++ [fnQ 1 2])
  let forward₀ ← fnToEmpty fn emptyDomain 1 2
  let forward ← impIntro forward₀ (fnQ 1 2)
  let emptyDomain' ← weakenTo emptyDomain₀ (H ++ [charAt 0 .bot])
  let empty ← weakenTo empty₀ (H ++ [charAt 0 .bot])
  let backward₀ ← emptyToFn empty emptyDomain' 1 2
  let backward ← impIntro backward₀ (charAt 0 .bot)
  let iff ← iffIntro forward backward
  let implication ← impIntro iff (charAt 2 .bot)
  let f ← allIntro implication 2 []
  let B ← allIntro f 1 []
  allIntro B 0 []

def emptyFnSetCharacterization (h hEmptyDomain : Proof) : Builder Proof := do
  let C := h.seq.hyps
  let lifted ← liftDepth h
  let instantiated ← allElim lifted 0
  let hz₀ ← hyp (h.seq.depth + 1) (.mem 0 1)
  let hz ← weakenTo hz₀ (C.map (Formula.shift 0 1) ++ [.mem 0 1])
  let forwardIff ← iffElimL instantiated
  let fn ← mp forwardIff hz
  let emptyDomain₀ ← liftBy 2 hEmptyDomain
  let emptyDomain ← weakenTo emptyDomain₀ hz.seq.hyps
  let empty ← fnToEmpty fn emptyDomain 2 3
  let forward ← impIntro empty (.mem 0 1)
  let empty₀ ← hyp (h.seq.depth + 1) (charAt 0 .bot)
  let emptyHyp ← weakenTo empty₀ (C.map (Formula.shift 0 1) ++ [charAt 0 .bot])
  let emptyDomain'₀ ← liftBy 2 hEmptyDomain
  let emptyDomain' ← weakenTo emptyDomain'₀ emptyHyp.seq.hyps
  let fn' ← emptyToFn emptyHyp emptyDomain' 2 3
  let backwardIff ← iffElimR instantiated
  let mem ← mp backwardIff fn'
  let backward ← impIntro mem (charAt 0 .bot)
  let result ← iffIntro forward backward
  allIntro result h.seq.depth C

def emptyFnUnique : Builder Proof := do
  let unique ← fnUniqueAt
  let existence ← exOfExu unique [] (char (fnQ 2 3))
  let emptyDomain₀ ← hyp 2 (charAt 1 .bot)
  let H := [charAt 1 .bot]
  let emptyDomain ← weakenTo emptyDomain₀ H
  elimEx existence H (.exu (char (charAt 0 .bot))) (fun h => do
    let converted ← emptyFnSetCharacterization h emptyDomain
    let unique ← uniquenessOfExt converted H
    exuIntro converted unique ((char (charAt 0 .bot)).shift 1 1) 0)

def emptyFnUniqueClosed : Builder Proof := do
  let p ← emptyFnUnique
  let implication ← impIntro p (charAt 1 .bot)
  let inner ← allIntro implication 1 []
  allIntro inner 0 []

end Builder

end Lean2ZFC.PureZFC
