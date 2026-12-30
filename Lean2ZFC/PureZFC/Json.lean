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

end Lean2ZFC.PureZFC
