import Lean2ZFC.PureZFC.Product

namespace Lean2ZFC.PureZFC

open Formula
open Builder

def singletonAt (w x : Nat) : Formula :=
  .all (.biimp (.mem 0 (w + 1)) (.eq 0 (x + 1)))

def pairAt (w x y : Nat) : Formula :=
  .all (.biimp (.mem 0 (w + 1)) (.disj (.eq 0 (x + 1)) (.eq 0 (y + 1))))

def kuratowskiAt (p x y : Nat) : Formula :=
  .all (.biimp (.mem 0 (p + 1))
    (.disj (singletonAt 0 (x + 1)) (pairAt 0 (x + 1) (y + 1))))

def pairMembership (f x y : Nat) : Formula :=
  .ex (.conj (.mem 0 (f + 1)) (kuratowskiAt 0 (x + 1) (y + 1)))

def functionOn (B A : Nat) : Formula :=
  .all (.imp (.mem 0 (A + 1))
    (.exu (.conj (.mem 0 (B + 2)) (pairMembership 2 1 0))))

def subsetProduct (B A : Nat) : Formula :=
  .all (.imp (.mem 0 1) (productPair (B + 1) (A + 1)))

def fnQ (B A : Nat) : Formula :=
  .conj (subsetProduct B A) (functionOn B A)

namespace Builder

def exOfExu (p : Proof) (hyps : List Formula) (φ : Formula) : Builder Proof := do
  let d := p.seq.depth
  let h₀ ← hyp (d + 1) (exuBody φ)
  let h ← weakenTo h₀ (hyps.map (Formula.shift 0 1) ++ [exuBody φ])
  let body ← andElimL h
  let shifted ← exIntro body (φ.shift 1 1) 0
  let q ← impIntro shifted (exuBody φ)
  exElim p q hyps (.ex φ)

def graphCharacterization (h hProduct : Proof) (R : Formula) : Builder Proof := do
  let C := h.seq.hyps
  let lifted ← liftDepth h
  let instantiated ← allElim lifted 0
  let hz₀ ← hyp (h.seq.depth + 1) (.mem 0 1)
  let hz ← weakenTo hz₀ (C.map (Formula.shift 0 1) ++ [.mem 0 1])
  let forwardIff ← iffElimL instantiated
  let separated ← mp forwardIff hz
  let memProduct ← andElimL separated
  let relation ← andElimR separated
  let hProduct'₀ ← liftBy 2 hProduct
  let hProduct' ← weakenTo hProduct'₀ hz.seq.hyps
  let productInst ← allElim hProduct' 0
  let productForward ← iffElimL productInst
  let product ← mp productForward memProduct
  let graph ← andIntro product relation
  let forward ← impIntro graph (.mem 0 1)
  let graph₀ ← hyp (h.seq.depth + 1) (.conj (productPair 3 4) R)
  let graphHyp ← weakenTo graph₀ (C.map (Formula.shift 0 1) ++ [.conj (productPair 3 4) R])
  let product' ← andElimL graphHyp
  let relation' ← andElimR graphHyp
  let hProduct''₀ ← liftBy 2 hProduct
  let hProduct'' ← weakenTo hProduct''₀ graphHyp.seq.hyps
  let productInst' ← allElim hProduct'' 0
  let productBackward ← iffElimR productInst'
  let memProduct' ← mp productBackward product'
  let separated' ← andIntro memProduct' relation'
  let backwardIff ← iffElimR instantiated
  let mem ← mp backwardIff separated'
  let backward ← impIntro mem (.conj (productPair 3 4) R)
  let result ← iffIntro forward backward
  allIntro result h.seq.depth C

def graphUniqueAt (R : Formula) : Builder Proof := do
  let unique ← productUnique
  let product ← exOfExu unique [] (char (productPair 2 3))
  elimEx product [] (.exu (char (.conj (productPair 2 3) R))) (fun hProduct => do
    let R' := R.shift 2 1
    let separation ← ax 3 (.separation (R.shift 2 2))
    let separationInst ← allElim separation 0
    let converted ← exOfEx separationInst hProduct.seq.hyps
      (char (.conj (productPair 3 4) R')) (fun h => graphCharacterization h hProduct R')
    uniqueExistsOfExt converted hProduct.seq.hyps (.conj (productPair 3 4) R'))

def graphUnique (R : Formula) : Builder Proof := do
  let p ← graphUniqueAt R
  let inner ← allIntro p 1 []
  allIntro inner 0 []

def fnCharacterization (h hProduct hPowerset : Proof) : Builder Proof := do
  let C := h.seq.hyps
  let lifted ← liftDepth h
  let instantiated ← allElim lifted 0
  let hz ← hyp (h.seq.depth + 1) (.mem 0 1)
  let forwardIff ← iffElimL instantiated
  let separated ← mp forwardIff hz
  let memPowerset ← andElimL separated
  let functionProof ← andElimR separated
  let hPowerset'₀ ← liftBy 2 hPowerset
  let hPowerset' ← weakenTo hPowerset'₀ memPowerset.seq.hyps
  let powersetInst ← allElim hPowerset' 0
  let powersetForward ← iffElimL powersetInst
  let subsetMem ← mp powersetForward memPowerset
  let CC := subsetMem.seq.hyps
  let hwf₀ ← hyp (h.seq.depth + 2) (.mem 0 1)
  let hwf ← weakenTo hwf₀ (CC.map (Formula.shift 0 1) ++ [.mem 0 1])
  let subsetMemLifted₀ ← liftDepth subsetMem
  let subsetMemLifted ← weakenTo subsetMemLifted₀ hwf.seq.hyps
  let subsetInst ← allElim subsetMemLifted 0
  let memProduct ← mp subsetInst hwf
  let hProduct'₀ ← liftBy 4 hProduct
  let hProduct' ← weakenTo hProduct'₀ hwf.seq.hyps
  let productInst ← allElim hProduct' 0
  let productForward ← iffElimL productInst
  let product ← mp productForward memProduct
  let implication ← impIntro product (.mem 0 1)
  let subset ← allIntro implication subsetMem.seq.depth CC
  let fnForward ← andIntro subset functionProof
  let forward ← impIntro fnForward (.mem 0 1)
  let graph₀ ← hyp (h.seq.depth + 1) (fnQ 4 5)
  let graphHyp ← weakenTo graph₀ (C.map (Formula.shift 0 1) ++ [fnQ 4 5])
  let subsetProductProof ← andElimL graphHyp
  let functionProof' ← andElimR graphHyp
  let CC' := subsetProductProof.seq.hyps
  let hwf'₀ ← hyp (h.seq.depth + 2) (.mem 0 1)
  let hwf' ← weakenTo hwf'₀ (CC'.map (Formula.shift 0 1) ++ [.mem 0 1])
  let subsetProductLifted₀ ← liftDepth subsetProductProof
  let subsetProductLifted ← weakenTo subsetProductLifted₀ hwf'.seq.hyps
  let subsetProductInst ← allElim subsetProductLifted 0
  let product' ← mp subsetProductInst hwf'
  let hProduct''₀ ← liftBy 4 hProduct
  let hProduct'' ← weakenTo hProduct''₀ hwf'.seq.hyps
  let productInst' ← allElim hProduct'' 0
  let productBackward ← iffElimR productInst'
  let memProduct' ← mp productBackward product'
  let implication' ← impIntro memProduct' (.mem 0 1)
  let subsetMem' ← allIntro implication' subsetProductProof.seq.depth CC'
  let hPowerset''₀ ← liftBy 2 hPowerset
  let hPowerset'' ← weakenTo hPowerset''₀ subsetMem'.seq.hyps
  let powersetInst' ← allElim hPowerset'' 0
  let powersetBackward ← iffElimR powersetInst'
  let memPowerset' ← mp powersetBackward subsetMem'
  let separated' ← andIntro memPowerset' functionProof'
  let backwardIff ← iffElimR instantiated
  let mem ← mp backwardIff separated'
  let backward ← impIntro mem (fnQ 4 5)
  let result ← iffIntro forward backward
  allIntro result h.seq.depth C

def fnUniqueAt : Builder Proof := do
  let unique ← productUnique
  let product ← exOfExu unique [] (char (productPair 2 3))
  elimEx product [] (.exu (char (fnQ 2 3))) (fun hProduct => do
    let powerset ← ax 3 .powerset
    let powersetInst ← allElim powerset 0
    elimEx powersetInst hProduct.seq.hyps (.exu (char (fnQ 3 4))) (fun hPowerset => do
      let separation ← ax 4 (.separation (functionOn 5 6))
      let separationInst ← allElim separation 0
      let converted ← exOfEx separationInst hPowerset.seq.hyps
        (char (fnQ 4 5)) (fun h => fnCharacterization h hProduct hPowerset)
      uniqueExistsOfExt converted hPowerset.seq.hyps (fnQ 4 5)))

def fnUnique : Builder Proof := do
  let p ← fnUniqueAt
  let inner ← allIntro p 1 []
  allIntro inner 0 []

end Builder

end Lean2ZFC.PureZFC
