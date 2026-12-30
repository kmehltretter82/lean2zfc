import Lean2ZFC.PureZFC.Combinators

namespace Lean2ZFC.PureZFC

open Formula
open Builder

def singletonW : Formula :=
  .all (.biimp (.mem 0 1) (.eq 0 3))

def pairW : Formula :=
  .all (.biimp (.mem 0 1) (.disj (.eq 0 3) (.eq 0 2)))

def pairCharacterizationW : Formula :=
  .all (.biimp (.mem 0 3) (.disj singletonW pairW))

def productPair (B A : Nat) : Formula :=
  .ex (.ex (.conj (.mem 1 (A + 2)) (.conj (.mem 0 (B + 2)) pairCharacterizationW)))

def iffParts : Formula → Option (Formula × Formula)
  | .imp (.imp (.imp a b) (.imp (.imp b' a') .bot)) .bot =>
    if a == a' && b == b' then some (a, b) else none
  | _ => none

def exBody? : Formula → Option Formula
  | .imp (.all (.imp body .bot)) .bot => some body
  | _ => none

namespace Builder

def liftBy : Nat → Proof → Builder Proof
  | 0, p => pure p
  | n + 1, p => do
    let p' ← liftDepth p
    liftBy n p'

def elimEx (p : Proof) (hyps : List Formula) (χ : Formula)
    (convert : Proof → Builder Proof) : Builder Proof := do
  match p.seq.concl with
  | .imp (.all (.imp φ .bot)) .bot =>
    let d := p.seq.depth
    let h₀ ← hyp (d + 1) φ
    let h ← weakenTo h₀ (hyps.map (Formula.shift 0 1) ++ [φ])
    let converted ← convert h
    let q ← impIntro converted φ
    exElim p q hyps χ
  | _ => throw "elimEx premise is not an existence"

def familyMemLeft (hF : Proof) (A B : Nat) : Builder Proof := do
  let instantiated ← allElim hF A
  match iffParts instantiated.seq.concl with
  | some _ =>
    let refl ← eqRefl hF.seq.depth A
    let disjunction ← orIntroL refl (.eq A B)
    let backward ← iffElimR instantiated
    mp backward disjunction
  | none => throw "familyMemLeft characterization mismatch"

def familyMemRight (hF : Proof) (A B : Nat) : Builder Proof := do
  let instantiated ← allElim hF B
  match iffParts instantiated.seq.concl with
  | some _ =>
    let refl ← eqRefl hF.seq.depth B
    let disjunction ← orIntroR refl (.eq B A)
    let backward ← iffElimR instantiated
    mp backward disjunction
  | none => throw "familyMemRight characterization mismatch"

def memUnionLeft (hU hF hxA : Proof) (x A B : Nat) : Builder Proof := do
  let hxF ← familyMemLeft hF A B
  let instantiated ← allElim hU x
  match iffParts instantiated.seq.concl with
  | some (_, unionQ) =>
    match exBody? unionQ with
    | some body =>
      let witness ← andIntro hxF hxA
      let existence ← exIntro witness body A
      let backward ← iffElimR instantiated
      mp backward existence
    | none => throw "memUnionLeft characterization mismatch"
  | none => throw "memUnionLeft characterization mismatch"

def memUnionRight (hU hF hyB : Proof) (y A B : Nat) : Builder Proof := do
  let hyF ← familyMemRight hF A B
  let instantiated ← allElim hU y
  match iffParts instantiated.seq.concl with
  | some (_, unionQ) =>
    match exBody? unionQ with
    | some body =>
      let witness ← andIntro hyF hyB
      let existence ← exIntro witness body B
      let backward ← iffElimR instantiated
      mp backward existence
    | none => throw "memUnionRight characterization mismatch"
  | none => throw "memUnionRight characterization mismatch"

def singletonMemPowerset (hSingleton hPowerset hxU : Proof) : Builder Proof := do
  let C := hSingleton.seq.hyps
  let instantiated₀ ← allElim hPowerset 0
  let instantiated ← weakenTo instantiated₀ C
  let C' := C.map (Formula.shift 0 1)
  let hu₀ ← hyp (hSingleton.seq.depth + 1) (.mem 0 1)
  let hu ← weakenTo hu₀ (C' ++ [.mem 0 1])
  let singletonLifted₀ ← liftDepth hSingleton
  let singletonLifted ← weakenTo singletonLifted₀ (C' ++ [.mem 0 1])
  let singletonInst ← allElim singletonLifted 0
  let forward ← iffElimL singletonInst
  let equality ← mp forward hu
  let equalitySymm ← symm equality
  let hxULifted₀ ← liftDepth hxU
  let hxULifted ← weakenTo hxULifted₀ (C' ++ [.mem 0 1])
  let huU ← congMemL equalitySymm hxULifted 8
  let implication ← impIntro huU (.mem 0 1)
  let subset ← allIntro implication hSingleton.seq.depth C
  let backward ← iffElimR instantiated
  mp backward subset

def pairMemPowerset (hPair hPowerset hxU hyU : Proof) : Builder Proof := do
  let C := hPair.seq.hyps
  let instantiated₀ ← allElim hPowerset 0
  let instantiated ← weakenTo instantiated₀ C
  let C' := C.map (Formula.shift 0 1)
  let hu₀ ← hyp (hPair.seq.depth + 1) (.mem 0 1)
  let hu ← weakenTo hu₀ (C' ++ [.mem 0 1])
  let pairLifted₀ ← liftDepth hPair
  let pairLifted ← weakenTo pairLifted₀ (C' ++ [.mem 0 1])
  let pairInst ← allElim pairLifted 0
  let forward ← iffElimL pairInst
  let disjunction ← mp forward hu
  let hxULifted₀ ← liftDepth hxU
  let hxULifted ← weakenTo hxULifted₀ (C' ++ [.mem 0 1])
  let hyULifted₀ ← liftDepth hyU
  let hyULifted ← weakenTo hyULifted₀ (C' ++ [.mem 0 1])
  let left₀ ← hyp (hPair.seq.depth + 1) (.eq 0 3)
  let leftSymm ← symm left₀
  let leftMem ← congMemL leftSymm hxULifted 8
  let left ← impIntro leftMem (.eq 0 3)
  let right₀ ← hyp (hPair.seq.depth + 1) (.eq 0 2)
  let rightSymm ← symm right₀
  let rightMem ← congMemL rightSymm hyULifted 8
  let right ← impIntro rightMem (.eq 0 2)
  let huU ← orElim disjunction left right
  let implication ← impIntro huU (.mem 0 1)
  let subset ← allIntro implication hPair.seq.depth C
  let backward ← iffElimR instantiated
  mp backward subset

def pairMemSuperset (h hF hU hPowerset hPowersetPowerset : Proof) : Builder Proof := do
  let C := h.seq.hyps
  let hxA ← andElimL h
  let rest ← andElimR h
  let hyB ← andElimL rest
  let pairChar ← andElimR rest
  let hxU ← memUnionLeft hU hF hxA 1 9 8
  let hyU ← memUnionRight hU hF hyB 0 9 8
  let C' := C.map (Formula.shift 0 1)
  let pairLifted₀ ← liftDepth pairChar
  let pairLifted ← weakenTo pairLifted₀ (C' ++ [.mem 0 3])
  let pairInst ← allElim pairLifted 0
  let hwz₀ ← hyp (h.seq.depth + 1) (.mem 0 3)
  let hwz ← weakenTo hwz₀ (C' ++ [.mem 0 3])
  let pairInst' ← weakenTo pairInst (C' ++ [.mem 0 3])
  let forward ← iffElimL pairInst'
  let disjunction ← mp forward hwz
  let hPowersetLifted₀ ← liftDepth hPowerset
  let hxULifted₀ ← liftDepth hxU
  let hyULifted₀ ← liftDepth hyU
  let singleton₀ ← hyp (h.seq.depth + 1) singletonW
  let singleton ← weakenTo singleton₀ (C' ++ [.mem 0 3, singletonW])
  let hPowersetSingleton ← weakenTo hPowersetLifted₀ singleton.seq.hyps
  let hxUSingleton ← weakenTo hxULifted₀ singleton.seq.hyps
  let singletonMem ← singletonMemPowerset singleton hPowersetSingleton hxUSingleton
  let singletonImp ← impIntro singletonMem singletonW
  let pair₀ ← hyp (h.seq.depth + 1) pairW
  let pair ← weakenTo pair₀ (C' ++ [.mem 0 3, pairW])
  let hPowersetPair ← weakenTo hPowersetLifted₀ pair.seq.hyps
  let hxUPair ← weakenTo hxULifted₀ pair.seq.hyps
  let hyUPair ← weakenTo hyULifted₀ pair.seq.hyps
  let pairMem ← pairMemPowerset pair hPowersetPair hxUPair hyUPair
  let pairImp ← impIntro pairMem pairW
  let member ← orElim disjunction singletonImp pairImp
  let implication ← impIntro member (.mem 0 3)
  let subset ← allIntro implication h.seq.depth C
  let instantiated₀ ← allElim hPowersetPowerset 2
  let instantiated ← weakenTo instantiated₀ C
  let backward ← iffElimR instantiated
  mp backward subset

def productMemSuperset (hProduct hF hU hPowerset hPowersetPowerset : Proof) : Builder Proof := do
  elimEx hProduct hProduct.seq.hyps (.mem 0 2) (fun hx => do
    elimEx hx hx.seq.hyps (.mem 1 3) (fun h => do
      let hF' ← liftBy 2 hF
      let hU' ← liftBy 2 hU
      let hPowerset' ← liftBy 2 hPowerset
      let hPowersetPowerset' ← liftBy 2 hPowersetPowerset
      pairMemSuperset h hF' hU' hPowerset' hPowersetPowerset'))

def productCharacterization (h hF hU hPowerset hPowersetPowerset : Proof) : Builder Proof := do
  let C := h.seq.hyps
  let lifted ← liftDepth h
  let instantiated ← allElim lifted 0
  let hz ← hyp (h.seq.depth + 1) (.mem 0 1)
  let forwardIff ← iffElimL instantiated
  let separated ← mp forwardIff hz
  let product ← andElimR separated
  let forward ← impIntro product (.mem 0 1)
  let product₀ ← hyp (h.seq.depth + 1) (productPair 6 7)
  let productHyp ← weakenTo product₀ (C.map (Formula.shift 0 1) ++ [productPair 6 7])
  let hF'₀ ← liftBy 5 hF
  let hU'₀ ← liftBy 4 hU
  let hPowerset'₀ ← liftBy 3 hPowerset
  let hPowersetPowerset'₀ ← liftBy 2 hPowersetPowerset
  let hF' ← weakenTo hF'₀ productHyp.seq.hyps
  let hU' ← weakenTo hU'₀ productHyp.seq.hyps
  let hPowerset' ← weakenTo hPowerset'₀ productHyp.seq.hyps
  let hPowersetPowerset' ← weakenTo hPowersetPowerset'₀ productHyp.seq.hyps
  let member ← productMemSuperset productHyp hF' hU' hPowerset' hPowersetPowerset'
  let separated' ← andIntro member productHyp
  let backwardIff ← iffElimR instantiated
  let mem ← mp backwardIff separated'
  let backward ← impIntro mem (productPair 6 7)
  let result ← iffIntro forward backward
  allIntro result h.seq.depth C

def productUnique : Builder Proof := do
  let pairing ← ax 2 .pairing
  let outer ← allElim pairing 1
  let family ← allElim outer 0
  elimEx family [] (.exu (char (productPair 2 3))) (fun hF => do
    let union ← ax 3 .union
    let unionInst ← allElim union 0
    elimEx unionInst hF.seq.hyps (.exu (char (productPair 3 4))) (fun hU => do
      let powerset ← ax 4 .powerset
      let powersetInst ← allElim powerset 0
      elimEx powersetInst hU.seq.hyps (.exu (char (productPair 4 5))) (fun hPowerset => do
        let powersetPowerset ← ax 5 .powerset
        let powersetPowersetInst ← allElim powersetPowerset 0
        elimEx powersetPowersetInst hPowerset.seq.hyps (.exu (char (productPair 5 6))) (fun hPowersetPowerset => do
          let separation ← ax 6 (.separation (productPair 7 8))
          let separationInst ← allElim separation 0
          let converted ← exOfEx separationInst hPowersetPowerset.seq.hyps
            (char (productPair 6 7)) (fun h => productCharacterization h hF hU hPowerset hPowersetPowerset)
          uniqueExistsOfExt converted hPowersetPowerset.seq.hyps (productPair 6 7)))))

def productUniqueClosed : Builder Proof := do
  let p ← productUnique
  let inner ← allIntro p 1 []
  allIntro inner 0 []

end Builder

end Lean2ZFC.PureZFC
