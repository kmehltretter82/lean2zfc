import Lean2ZFC.Build.Extract
import Lean2ZFC.ZF.Families

/-!
# The extracted schema library (untrusted)
-/

namespace Lean2ZFC.Build

open PureZFC

extract_schemas library from Lean2ZFC.ZF.Lib

def libraryMap : Std.HashMap String Schema := .ofList library

def lookup (name : String) : Option Schema := libraryMap[name]?

/-- Use a library schema: instantiate predicates and variables and supply the first premises. -/
def use (name : String) (preds : List (Nat × Formula)) (vars : List Nat) (prems : List Thm) :
    M Thm := labelled name do
  let some s := lookup name | throw s!"unknown lemma {name}"
  unless s.preds == preds.length && s.vars == vars.length do
    throw s!"lemma {name}: expected {s.preds} predicates and {s.vars} variables"
  if s.preds == 0 then
    Pf.run lookup { names := vars.toArray } (.call name [] (List.range vars.length)) prems
  else do
    let preds ← preds.mapM fun (ar, β) => return (ar, ← share β)
    let key := (name, ← depth, preds, vars, prems.map (·.idx))
    if let some proof := (← get).instances[key]? then return proof
    let proof ← Pf.run lookup { preds := preds.toArray, names := vars.toArray } s.pf prems
    modify fun st => { st with instances := st.instances.insert key proof }
    return proof

/-- The certificate of a library lemma without predicate parameters. -/
def lemmaCert (name : String) : Except String (Formula × ZFCCert) :=
  runClosed do
    let some s := lookup name | throw s!"unknown lemma {name}"
    unless s.preds == 0 do throw s!"lemma {name} has predicate parameters"
    Pf.run lookup {} (.call name [] [])

/-- Names of the library lemmas without predicate parameters. -/
def closedLemmas : List String := (library.filter (·.2.preds == 0)).map (·.1)

end Lean2ZFC.Build
