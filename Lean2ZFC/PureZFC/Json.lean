import Lean.Data.Json
import Lean2ZFC.PureZFC.Check

/-!
# Frozen JSON serialization of `ZFCCert` (see `docs/CERTIFICATE_SCHEMA.md`)

Hand-written so the wire format is independent of `deriving ToJson` conventions.
-/

namespace Lean2ZFC.PureZFC

open Lean

def Formula.toJson : Formula → Json
  | .mem i j => Json.mkObj [("k", "mem"), ("i", i), ("j", j)]
  | .eq i j => Json.mkObj [("k", "eq"), ("i", i), ("j", j)]
  | .bot => Json.mkObj [("k", "bot")]
  | .imp φ ψ => Json.mkObj [("k", "imp"), ("l", φ.toJson), ("r", ψ.toJson)]
  | .all φ => Json.mkObj [("k", "all"), ("body", φ.toJson)]

def ZFAxiom.toJson (a : ZFAxiom) : Json :=
  match a with
  | .separation φ => Json.mkObj [("name", a.name), ("phi", φ.toJson)]
  | .replacement ψ => Json.mkObj [("name", a.name), ("psi", ψ.toJson)]
  | _ => Json.mkObj [("name", a.name)]

def Rule.toJson : Rule → Json
  | .hyp => Json.mkObj [("op", "hyp")]
  | .weaken p => Json.mkObj [("op", "weaken"), ("p", p)]
  | .mp p q => Json.mkObj [("op", "mp"), ("p", p), ("q", q)]
  | .impIntro p φ => Json.mkObj [("op", "impIntro"), ("p", p), ("phi", φ.toJson)]
  | .exFalso p => Json.mkObj [("op", "exFalso"), ("p", p)]
  | .dne p => Json.mkObj [("op", "dne"), ("p", p)]
  | .allIntro p => Json.mkObj [("op", "allIntro"), ("p", p)]
  | .allElim p v => Json.mkObj [("op", "allElim"), ("p", p), ("v", v)]
  | .eqRefl => Json.mkObj [("op", "eqRefl")]
  | .eqSubst φ i j => Json.mkObj [("op", "eqSubst"), ("phi", φ.toJson), ("i", i), ("j", j)]
  | .liftDepth p => Json.mkObj [("op", "liftDepth"), ("p", p)]
  | .dropDepth p => Json.mkObj [("op", "dropDepth"), ("p", p)]
  | .ax a => Json.mkObj [("op", "axiom"), ("axiom", a.toJson)]

def Sequent.toJson (s : Sequent) : Json :=
  Json.mkObj [("depth", s.depth), ("hyps", Json.arr (s.hyps.map Formula.toJson).toArray),
    ("concl", s.concl.toJson)]

def CertStep.toJson (st : CertStep) : Json :=
  Json.mkObj [("rule", st.rule.toJson), ("seq", st.seq.toJson)]

def ChoicePolicy.toJson : ChoicePolicy → Json
  | .zfOnly => "zfOnly"
  | .zfc => "zfc"

/-- Top-level certificate document. -/
def certToJson (policy : ChoicePolicy) (stmt : Formula) (cert : ZFCCert) : Json :=
  Json.mkObj [("format", "lean2zfc.pzfc.v0"), ("policy", policy.toJson),
    ("statement", stmt.toJson), ("steps", Json.arr (cert.map CertStep.toJson))]

/-! ### Direct writer

`certToJson` builds a tree with one map per formula node, which is too much for large certificates.
`writeCert` appends the same document (up to key order) to a string. -/

def Formula.write : Formula → String → String
  | .mem i j, s => s ++ "{\"k\":\"mem\",\"i\":" ++ toString i ++ ",\"j\":" ++ toString j ++ "}"
  | .eq i j, s => s ++ "{\"k\":\"eq\",\"i\":" ++ toString i ++ ",\"j\":" ++ toString j ++ "}"
  | .bot, s => s ++ "{\"k\":\"bot\"}"
  | .imp φ ψ, s => ψ.write (φ.write (s ++ "{\"k\":\"imp\",\"l\":") ++ ",\"r\":") ++ "}"
  | .all φ, s => φ.write (s ++ "{\"k\":\"all\",\"body\":") ++ "}"

/-- One step of a certificate. -/
def CertStep.write (st : CertStep) (s : String) : String := Id.run do
  let mut s := s ++ "{\"rule\":"
  match st.rule with
  | .impIntro p φ => s := φ.write (s ++ "{\"op\":\"impIntro\",\"p\":" ++ toString p ++ ",\"phi\":") ++ "}"
  | .eqSubst φ i j =>
    s := φ.write (s ++ "{\"op\":\"eqSubst\",\"i\":" ++ toString i ++ ",\"j\":" ++ toString j
      ++ ",\"phi\":") ++ "}"
  | .ax (.separation φ) =>
    s := φ.write (s ++ "{\"op\":\"axiom\",\"axiom\":{\"name\":\"separation\",\"phi\":") ++ "}}"
  | .ax (.replacement ψ) =>
    s := ψ.write (s ++ "{\"op\":\"axiom\",\"axiom\":{\"name\":\"replacement\",\"psi\":") ++ "}}"
  | r => s := s ++ r.toJson.compress
  s := s ++ ",\"seq\":{\"depth\":" ++ toString st.seq.depth ++ ",\"hyps\":["
  let mut first := true
  for φ in st.seq.hyps do
    unless first do s := s ++ ","
    first := false
    s := φ.write s
  return st.seq.concl.write (s ++ "],\"concl\":") ++ "}}"

/-- Write a certificate document in pieces to `emit`. -/
def writeCert {m : Type → Type} [Monad m] (emit : String → m Unit) (policy : ChoicePolicy)
    (stmt : Formula) (cert : ZFCCert) : m Unit := do
  emit (stmt.write ("{\"format\":\"lean2zfc.pzfc.v0\",\"policy\":" ++ policy.toJson.compress
    ++ ",\"statement\":") ++ ",\"steps\":[\n")
  let mut first := true
  for st in cert do
    emit (st.write (if first then "" else ",\n"))
    first := false
  emit "\n]}\n"

/-! ### Reading certificates back -/

section Parse

private def fields (j : Json) (names : List String) : Except String Unit := do
  let o ← j.getObj?
  unless o.toList.map (·.1) == names.mergeSort do
    throw s!"expected exactly the fields {names}"

partial def Formula.fromJson (j : Json) : Except String Formula := do
  match ← j.getObjValAs? String "k" with
  | "mem" => fields j ["i", "j", "k"]; return .mem (← j.getObjValAs? Nat "i") (← j.getObjValAs? Nat "j")
  | "eq" => fields j ["i", "j", "k"]; return .eq (← j.getObjValAs? Nat "i") (← j.getObjValAs? Nat "j")
  | "bot" => fields j ["k"]; return .bot
  | "imp" => fields j ["k", "l", "r"]; return .imp (← fromJson (← j.getObjVal? "l")) (← fromJson (← j.getObjVal? "r"))
  | "all" => fields j ["body", "k"]; return .all (← fromJson (← j.getObjVal? "body"))
  | k => throw s!"unknown formula kind {k}"

def ZFAxiom.decode (read : Json → Except String Formula) (j : Json) : Except String ZFAxiom := do
  let name ← j.getObjValAs? String "name"
  match name with
  | "separation" => fields j ["name", "phi"]; return .separation (← read (← j.getObjVal? "phi"))
  | "replacement" => fields j ["name", "psi"]; return .replacement (← read (← j.getObjVal? "psi"))
  | _ =>
    fields j ["name"]
    let closed : List ZFAxiom := [.ext, .emptySet, .pairing, .union, .powerset, .infinity,
      .regularity, .choice]
    match closed.find? (·.name == name) with
    | some a => return a
    | none => throw s!"unknown axiom {name}"

def Rule.decode (read : Json → Except String Formula) (j : Json) : Except String Rule := do
  let nat (k : String) : Except String Nat := j.getObjValAs? Nat k
  let formula (k : String) : Except String Formula := do read (← j.getObjVal? k)
  match ← j.getObjValAs? String "op" with
  | "hyp" => fields j ["op"]; return .hyp
  | "weaken" => fields j ["op", "p"]; return .weaken (← nat "p")
  | "mp" => fields j ["op", "p", "q"]; return .mp (← nat "p") (← nat "q")
  | "impIntro" => fields j ["op", "p", "phi"]; return .impIntro (← nat "p") (← formula "phi")
  | "exFalso" => fields j ["op", "p"]; return .exFalso (← nat "p")
  | "dne" => fields j ["op", "p"]; return .dne (← nat "p")
  | "allIntro" => fields j ["op", "p"]; return .allIntro (← nat "p")
  | "allElim" => fields j ["op", "p", "v"]; return .allElim (← nat "p") (← nat "v")
  | "eqRefl" => fields j ["op"]; return .eqRefl
  | "eqSubst" => fields j ["i", "j", "op", "phi"]; return .eqSubst (← formula "phi") (← nat "i") (← nat "j")
  | "liftDepth" => fields j ["op", "p"]; return .liftDepth (← nat "p")
  | "dropDepth" => fields j ["op", "p"]; return .dropDepth (← nat "p")
  | "axiom" => fields j ["axiom", "op"]; return .ax (← ZFAxiom.decode read (← j.getObjVal? "axiom"))
  | op => throw s!"unknown rule {op}"

def CertStep.decode (read : Json → Except String Formula) (j : Json) : Except String CertStep := do
  fields j ["rule", "seq"]
  let seq ← j.getObjVal? "seq"
  fields seq ["concl", "depth", "hyps"]
  let hyps ← (← (← seq.getObjVal? "hyps").getArr?).mapM read
  return {
    rule := ← Rule.decode read (← j.getObjVal? "rule")
    seq := ⟨← seq.getObjValAs? Nat "depth", hyps.toList, ← read (← seq.getObjVal? "concl")⟩ }

def ZFAxiom.fromJson := ZFAxiom.decode Formula.fromJson
def Rule.fromJson := Rule.decode Formula.fromJson
def CertStep.fromJson := CertStep.decode Formula.fromJson

/-- Parse a certificate document: policy, statement, steps. -/
def certFromJson (j : Json) : Except String (ChoicePolicy × Formula × ZFCCert) := do
  fields j ["format", "policy", "statement", "steps"]
  unless (← j.getObjValAs? String "format") == "lean2zfc.pzfc.v0" do throw "unknown format"
  let policy ← match ← j.getObjValAs? String "policy" with
    | "zfOnly" => pure ChoicePolicy.zfOnly
    | "zfc" => pure ChoicePolicy.zfc
    | p => throw s!"unknown policy {p}"
  return (policy, ← Formula.fromJson (← j.getObjVal? "statement"),
    ← (← (← j.getObjVal? "steps").getArr?).mapM CertStep.fromJson)

end Parse

end Lean2ZFC.PureZFC
