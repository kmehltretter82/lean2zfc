import Lean2ZFC.PureZFC.Check

namespace Lean2ZFC.PureZFC

open Formula

structure Proof where
  index : Nat
  seq : Sequent
  deriving Repr

abbrev Builder := StateT ZFCCert (Except String)

namespace Builder

def emit (rule : Rule) (seq : Sequent) : Builder Proof := do
  let cert ← get
  let index := cert.size
  set (cert.push ⟨rule, seq⟩)
  pure ⟨index, seq⟩

def hyp (d : Nat) (φ : Formula) : Builder Proof :=
  emit .hyp ⟨d, [φ], φ⟩

def ax (d : Nat) (a : ZFAxiom) : Builder Proof :=
  emit (.ax a) ⟨d, [], a.formula⟩

def eqRefl (d i : Nat) : Builder Proof :=
  emit .eqRefl ⟨d, [], .eq i i⟩

def eqSubst (d : Nat) (φ : Formula) (i j : Nat) : Builder Proof :=
  emit (.eqSubst φ i j) ⟨d, [], .imp (.eq i j) (.imp (φ.inst i) (φ.inst j))⟩

def weakenTo (p : Proof) (hyps : List Formula) : Builder Proof :=
  if p.seq.hyps == hyps then
    pure p
  else
    emit (.weaken p.index) ⟨p.seq.depth, hyps, p.seq.concl⟩

def unionHyps (h₁ h₂ : List Formula) : List Formula :=
  h₁ ++ h₂.filter (fun φ => !h₁.contains φ)

def align (p q : Proof) : Builder (Proof × Proof) := do
  let hyps := unionHyps p.seq.hyps q.seq.hyps
  let p' ← weakenTo p hyps
  let q' ← weakenTo q hyps
  pure (p', q')

def mp (p q : Proof) : Builder Proof := do
  let (p', q') ← align p q
  match p'.seq.concl with
  | .imp a b =>
    if q'.seq.concl == a then
      emit (.mp p'.index q'.index) ⟨p'.seq.depth, p'.seq.hyps, b⟩
    else
      throw ("mp antecedent mismatch at " ++ toString p'.index ++ " and " ++ toString q'.index ++
        ": expected " ++ reprStr a ++ " but got " ++ reprStr q'.seq.concl)
  | _ => throw "mp premise is not an implication"

def impIntro (p : Proof) (φ : Formula) : Builder Proof :=
  emit (.impIntro p.index φ)
    ⟨p.seq.depth, p.seq.hyps.filter (fun η => η != φ), .imp φ p.seq.concl⟩

def exFalso (p : Proof) (φ : Formula) : Builder Proof :=
  emit (.exFalso p.index) ⟨p.seq.depth, p.seq.hyps, φ⟩

def dne (p : Proof) : Builder Proof := do
  match p.seq.concl with
  | .imp (.imp φ .bot) .bot =>
    emit (.dne p.index) ⟨p.seq.depth, p.seq.hyps, φ⟩
  | _ => throw "dne premise is not a double negation"

def allIntro (p : Proof) (d : Nat) (hyps : List Formula) : Builder Proof :=
  emit (.allIntro p.index) ⟨d, hyps, .all p.seq.concl⟩

def allElim (p : Proof) (v : Nat) : Builder Proof := do
  match p.seq.concl with
  | .all φ =>
    emit (.allElim p.index v) ⟨p.seq.depth, p.seq.hyps, φ.inst v⟩
  | _ => throw "allElim premise is not universal"

def liftDepth (p : Proof) : Builder Proof :=
  emit (.liftDepth p.index)
    ⟨p.seq.depth + 1, p.seq.hyps.map (Formula.shift 0 1), p.seq.concl.shift 0 1⟩

def dropDepth (p : Proof) (target : Sequent) : Builder Proof :=
  emit (.dropDepth p.index) target

def idImp (d : Nat) (φ : Formula) : Builder Proof := do
  let h ← hyp d φ
  impIntro h φ

def cut (p q : Proof) (φ : Formula) : Builder Proof := do
  let implication ← impIntro q φ
  mp implication p

def cast (equality premise : Proof) (φ : Formula) (i j : Nat) : Builder Proof := do
  let substitution ← eqSubst equality.seq.depth φ i j
  let first ← mp substitution equality
  mp first premise

def symm (p : Proof) : Builder Proof := do
  match p.seq.concl with
  | .eq i j =>
    let refl ← eqRefl p.seq.depth i
    cast p refl (.eq 0 (i + 1)) i j
  | _ => throw "symm premise is not an equality"

def trans (p q : Proof) : Builder Proof := do
  match p.seq.concl, q.seq.concl with
  | .eq i j, .eq j' k =>
    if j == j' then
      cast q p (.eq (i + 1) 0) j k
    else
      throw "trans equality mismatch"
  | _, _ => throw "trans premises are not equalities"

def congMemL (equality premise : Proof) (k : Nat) : Builder Proof := do
  match equality.seq.concl, premise.seq.concl with
  | .eq i j, .mem i' k' =>
    if i == i' && k == k' then
      cast equality premise (.mem 0 (k + 1)) i j
    else
      throw "congMemL mismatch"
  | _, _ => throw "congMemL expects equality and membership"

def congMemR (equality premise : Proof) (k : Nat) : Builder Proof := do
  match equality.seq.concl, premise.seq.concl with
  | .eq i j, .mem k' i' =>
    if i == i' && k == k' then
      cast equality premise (.mem (k + 1) 0) i j
    else
      throw "congMemR mismatch"
  | _, _ => throw "congMemR expects equality and membership"

def congEqL (equality premise : Proof) (k : Nat) : Builder Proof := do
  match equality.seq.concl, premise.seq.concl with
  | .eq i j, .eq i' k' =>
    if i == i' && k == k' then
      cast equality premise (.eq 0 (k + 1)) i j
    else
      throw "congEqL mismatch"
  | _, _ => throw "congEqL expects two equalities"

def congEqR (equality premise : Proof) (k : Nat) : Builder Proof := do
  match equality.seq.concl, premise.seq.concl with
  | .eq i j, .eq k' i' =>
    if i == i' && k == k' then
      cast equality premise (.eq (k + 1) 0) i j
    else
      throw "congEqR mismatch"
  | _, _ => throw "congEqR expects two equalities"

def andIntro (p q : Proof) : Builder Proof := do
  let φ := p.seq.concl
  let ψ := q.seq.concl
  let h ← hyp p.seq.depth (.imp φ (.neg ψ))
  let first ← mp h p
  let contradiction ← mp first q
  impIntro contradiction (.imp φ (.neg ψ))

def andElimL (p : Proof) : Builder Proof := do
  match p.seq.concl with
  | .imp (.imp φ (.imp ψ .bot)) .bot =>
    let notφ ← hyp p.seq.depth (.neg φ)
    let hφ ← hyp p.seq.depth φ
    let contradiction ← mp notφ hφ
    let notψ ← exFalso contradiction (.neg ψ)
    let implication ← impIntro notψ φ
    let contradiction' ← mp p implication
    let doubleNeg ← impIntro contradiction' (.neg φ)
    dne doubleNeg
  | _ => throw "andElimL premise is not a conjunction"

def andElimR (p : Proof) : Builder Proof := do
  match p.seq.concl with
  | .imp (.imp φ (.imp ψ .bot)) .bot =>
    let notψ ← hyp p.seq.depth (.neg ψ)
    let implication ← impIntro notψ φ
    let contradiction ← mp p implication
    let doubleNeg ← impIntro contradiction (.neg ψ)
    dne doubleNeg
  | _ => throw "andElimR premise is not a conjunction"

def orIntroL (p : Proof) (ψ : Formula) : Builder Proof := do
  let φ := p.seq.concl
  let notφ ← hyp p.seq.depth (.neg φ)
  let contradiction ← mp notφ p
  let result ← exFalso contradiction ψ
  impIntro result (.neg φ)

def orIntroR (p : Proof) (φ : Formula) : Builder Proof :=
  impIntro p (.neg φ)

def orElim (p q₁ q₂ : Proof) : Builder Proof := do
  match p.seq.concl, q₁.seq.concl, q₂.seq.concl with
  | .imp (.imp φ .bot) ψ, .imp φ' χ, .imp ψ' χ' =>
    if φ == φ' && ψ == ψ' && χ == χ' then
      let notχ ← hyp p.seq.depth (.neg χ)
      let hφ ← hyp p.seq.depth φ
      let χ₁ ← mp q₁ hφ
      let contradiction₁ ← mp notχ χ₁
      let notφ ← impIntro contradiction₁ φ
      let hψ ← mp p notφ
      let χ₂ ← mp q₂ hψ
      let contradiction₂ ← mp notχ χ₂
      let doubleNeg ← impIntro contradiction₂ (.neg χ)
      dne doubleNeg
    else
      throw "orElim formula mismatch"
  | _, _, _ => throw "orElim premise mismatch"

def iffIntro (p q : Proof) : Builder Proof :=
  andIntro p q

def iffElimL (p : Proof) : Builder Proof :=
  andElimL p

def iffElimR (p : Proof) : Builder Proof :=
  andElimR p

def exIntro (p : Proof) (φ : Formula) (v : Nat) : Builder Proof := do
  let h ← hyp p.seq.depth (.all (.neg φ))
  let notφ ← allElim h v
  let contradiction ← mp notφ p
  impIntro contradiction (.all (.neg φ))

def exElim (p q : Proof) (hyps : List Formula) (χ : Formula) : Builder Proof := do
  match p.seq.concl, q.seq.concl with
  | .imp (.all (.imp φ .bot)) .bot, .imp φ' χq =>
    if φ == φ' && χq == χ.shift 0 1 then
      let d := p.seq.depth
      let p' ← weakenTo p hyps
      let notχ₀ ← hyp d (.neg χ)
      let allHyps := hyps ++ [.neg χ]
      let notχ ← weakenTo notχ₀ allHyps
      let q' ← weakenTo q (allHyps.map (Formula.shift 0 1))
      let notχLifted ← liftDepth notχ
      let hφ ← hyp (d + 1) φ
      let shiftedχ ← mp q' hφ
      let contradiction ← mp notχLifted shiftedχ
      let notφ ← impIntro contradiction φ
      let allNotφ ← allIntro notφ d allHyps
      let contradiction' ← mp p' allNotφ
      let doubleNeg ← impIntro contradiction' (.neg χ)
      dne doubleNeg
    else
      throw "exElim witness formula mismatch"
  | _, _ => throw "exElim premise mismatch"

def exuBody (φ : Formula) : Formula :=
  .conj φ (.all (.imp (.shift 1 1 φ) (.eq 0 1)))

def exuIntro (p q : Proof) (φ : Formula) (v : Nat) : Builder Proof := do
  let body ← andIntro p q
  exIntro body (exuBody φ) v

def exuElim (p q : Proof) (φ : Formula) (hyps : List Formula) (χ : Formula) : Builder Proof := do
  if p.seq.concl == .ex (exuBody φ) then
    exElim p q hyps χ
  else
    throw "exuElim premise is not a unique existence"

def finish (p : Proof) (stmt : Formula) : Builder ZFCCert := do
  if p.seq == ⟨0, [], stmt⟩ then
    get
  else
    throw "root sequent mismatch"

end Builder

end Lean2ZFC.PureZFC
