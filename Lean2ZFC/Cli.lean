import Lean2ZFC.Negative
import Lean2ZFC.Output
import Lean2ZFC.IZF.Cli
import Lean2ZFC.Compile.Family
import Lean2ZFC.PureZFC.Dag
import Lean2ZFC.Compile.Compile
import Lean2ZFC.Compile.Showcase

/-!
# Command line tool

Run it with `scripts/lean2zfc ARGS…`:

    lean2zfc choice zfc OUT.json STMT.json   construct and check a bounded selector graph
    lean2zfc izf [with brouwer] emit NAME OUT.json STMT.json   write a checked IZF example
    lean2zfc izf [with brouwer] check CERT.json STMT.json      replay against a separate statement
    lean2zfc izf source emit NAME OUT.json STMT.json SRC.json  compile a source theorem and check it
    lean2zfc izf source check CERT.json SRC.json               translate the source claim, then replay
    lean2zfc list                          names of the built-in showcase theorems
    lean2zfc emit NAME OUT.json [STMT.json]  certify a showcase theorem and write its certificate
    lean2zfc lemma (NAME OUT.json)…        certificates of set-theory library lemmas
    lean2zfc check CERT.json…              run the Lean checker on certificate files
    lean2zfc suite DIR                     write small certificates that must be accepted (ok-*)
                                           or rejected (bad-*), for testing other checkers

`emit` writes a certificate only after `certify` has accepted it. STMT.json receives the statement
computed from the input by `closeAllParams`, for `zfc_check.py --expect-statement`.
-/

namespace Lean2ZFC.Cli

open PureZFC ZLeanCore

def nodes (cert : ZFCCert) : Nat :=
  cert.foldl (fun n st => n + st.seq.concl.size + (st.seq.hyps.map Formula.size).sum) 0

def writeFile (path : String) (stmt : Formula) (cert : ZFCCert)
    (policy : ChoicePolicy := .zfOnly) (expected : Option (String × Formula) := none) : IO Unit := do
  let dag ← if path.endsWith ".dag.json" then
      some <$> IO.ofExcept (Dag.encode policy stmt cert)
    else pure none
  if let some (other, _) := expected then Output.prepare [path, other]
  if let some doc := dag then
    IO.FS.writeFile path (doc.compress ++ "\n")
  else
    let h ← IO.FS.Handle.mk path .write
    writeCert h.putStr policy stmt cert
    h.flush
  if let some (other, goal) := expected then
    IO.FS.writeFile other (goal.write "" ++ "\n")

def report (name : String) (stmt : Formula) (cert : ZFCCert) (ms : Nat) : IO Unit :=
  IO.println s!"{name}: steps={cert.size} formula_nodes={nodes cert} statement_nodes={stmt.size} time_ms={ms}"

def checkFile (path : String) : IO String := do
  let doc ← match Lean.Json.parse (← IO.FS.readFile path) with
    | .error e => return s!"REJECTED: {e}"
    | .ok doc => pure doc
  let fmt := (doc.getObjValAs? String "format").toOption
  if fmt == some IZF.format then
    return "REJECTED: use izf check CERT STMT or izf with brouwer check CERT STMT"
  if fmt == some ND.Negative.format then
    match ND.Negative.checkDocument doc with
    | .error e => return s!"REJECTED: {e}"
    | .ok _ => return "ACCEPTED logic=minimal theory=none translation=goedel-gentzen"
  if fmt == some ND.format then
    match ND.checkDocument doc with
    | .error e => return s!"REJECTED: {e}"
    | .ok m => return s!"ACCEPTED logic={(Lean.toJson m).compress} theory=none"
  match (if fmt == some Dag.format then Dag.decode doc else certFromJson doc) with
  | .error e => return s!"REJECTED: {e}"
  | .ok (policy, stmt, cert) =>
    match checkZFCDiag policy cert stmt with
    | .error e => return s!"REJECTED: {(repr e).pretty 1000}"
    | .ok _ => return s!"ACCEPTED steps={cert.size}"

open Formula in
/-- Small certificates covering every axiom, and items 1–3 of the mandatory rejection suite. -/
def suite : List (String × ChoicePolicy × Formula × ZFCCert) :=
  let mk (rule : Rule) (depth : Nat) (hyps : List Formula) (concl : Formula) : CertStep :=
    ⟨rule, ⟨depth, hyps, concl⟩⟩
  let single (name : String) (p : ChoicePolicy) (a : ZFAxiom) :=
    (name, p, a.formula, (#[mk (.ax a) 0 [] a.formula] : ZFCCert))
  -- `A` closed under one more quantifier: the schema instance has the parameter `x_0`
  let param (name : String) (a : ZFAxiom) :=
    (name, ChoicePolicy.zfOnly, Formula.all a.formula,
      (#[mk (.ax a) 1 [] a.formula, mk (.allIntro 0) 0 [] (.all a.formula)] : ZFCCert))
  let closed : List ZFAxiom :=
    [.ext, .emptySet, .pairing, .union, .powerset, .infinity, .regularity]
  closed.map (fun a => single s!"ok-{a.name}" .zfOnly a) ++ [
    single "ok-choice" .zfc .choice,
    single "ok-separation" .zfOnly (.separation (.mem 0 2)),
    single "ok-replacement" .zfOnly (.replacement (.imp (.mem 0 2) (ex (.eq 0 2)))),
    param "ok-separation-parameter" (.separation (.mem 3 0)),
    param "ok-replacement-parameter" (.replacement (.all (.imp (.mem 1 5) (.eq 2 0)))),
    -- 1. escaped hypotheses and invalid generalization
    ("bad-generalized-hypothesis", .zfOnly, .all (.imp (.eq 0 0) (.eq 0 0)),
      #[mk .hyp 1 [.eq 0 0] (.eq 0 0), mk (.allIntro 0) 0 [] (.all (.eq 0 0)),
        mk (.weaken 1) 0 [] (.all (.imp (.eq 0 0) (.eq 0 0)))]),
    ("bad-hypothesis-at-root", .zfOnly, .bot, #[mk .hyp 0 [.bot] .bot]),
    ("bad-dropped-hypothesis", .zfOnly, .bot, #[mk .hyp 0 [.bot] .bot, mk (.weaken 0) 0 [] .bot]),
    ("bad-mp-dropped-hypothesis", .zfOnly, .bot,
      #[mk .hyp 0 [neg .bot] (neg .bot), mk .hyp 0 [.bot] .bot, mk (.mp 0 1) 0 [] .bot]),
    ("bad-open-statement", .zfOnly, .eq 0 0, #[mk .eqRefl 1 [] (.eq 0 0)]),
    -- 2. schema side conditions
    single "bad-separation-witness" .zfOnly (.separation (.mem 0 1)),
    single "bad-russell" .zfOnly (.separation (neg (.mem 0 1))),
    single "bad-replacement-witness" .zfOnly (.replacement (.mem 0 3)),
    single "bad-separation-scope" .zfOnly (.separation (.mem 0 3)),
    -- 3. Choice under `zfOnly`
    single "bad-choice-policy" .zfOnly .choice,
    -- structure
    ("bad-self-reference", .zfOnly, .bot, #[mk (.mp 0 0) 0 [] .bot]),
    ("bad-other-statement", .zfOnly, .bot, #[mk (.ax .ext) 0 [] ZFAxiom.extF]),
    ("bad-empty", .zfOnly, .bot, #[])]

def run (args : List String) : IO UInt32 := do
  match args with
  | "izf" :: rest => IZF.Cli.run rest
  | ["choice", "zfc", path, expected] =>
    if path == expected then IO.eprintln "expected two distinct paths"; return 2
    let p := Family.boundedChoice
    let t₀ ← IO.monoMsNow
    match Family.certify .zfc p with
    | .error e => IO.eprintln (e.take 500).toString; return 1
    | .ok result =>
      let ms := (← IO.monoMsNow) - t₀
      writeFile path p.statement result.val .zfc (some (expected, p.statement))
      report "bounded_choice" p.statement result.val ms
      return 0
  | ["list"] =>
    for e in Showcase.showcaseEnv do
      if let .thm t := e then IO.println t.name
    return 0
  | "emit" :: name :: out :: rest =>
    if rest.length > 1 then IO.eprintln "expected at most one statement path"; return 2
    let E := Showcase.showcaseEnv
    let some t := E.findThm name | IO.eprintln s!"unknown theorem {name}"; return 2
    let t0 ← IO.monoMsNow
    match certify .zfOnly E [] [] (.thmRef name) t.stmt with
    | .error e => IO.eprintln (e.take 2000).toString; return 1
    | .ok o =>
      let ms := (← IO.monoMsNow) - t0
      let expected := rest.head?.map fun path => (path, closeAllParams E [] [] t.stmt)
      writeFile out o.statement o.cert (expected := expected)
      report name o.statement o.cert ms
      return 0
  | "lemma" :: rest =>
    if rest.isEmpty || rest.length % 2 != 0 then IO.eprintln "expected NAME OUT pairs"; return 2
    for i in [0:rest.length:2] do
      let name := rest[i]!
      match Build.lemmaCert name with
      | .error e => IO.eprintln (e.take 2000).toString; return 1
      | .ok (stmt, cert) =>
        unless checkZFC .zfOnly cert stmt do IO.eprintln "rejected"; return 1
        writeFile rest[i+1]! stmt cert
        report name stmt cert 0
    return 0
  | ["lemmas"] => for n in Build.closedLemmas do IO.println n
                  return 0
  | "check" :: paths =>
    let mut code := 0
    for path in paths do
      let verdict ← checkFile path
      IO.println s!"{path}: {verdict}"
      unless verdict.startsWith "ACCEPTED" do code := 1
    return code
  | ["suite", dir] =>
    for (name, policy, stmt, cert) in suite do
      let h ← IO.FS.Handle.mk s!"{dir}/{name}.json" .write
      writeCert h.putStr policy stmt cert
      h.flush
      let ok := checkZFC policy cert stmt
      unless ok == name.startsWith "ok-" do IO.eprintln s!"{name}: unexpected verdict {ok}"; return 1
    IO.println s!"{suite.length} certificates"
    return 0
  | _ =>
    IO.eprintln "usage: lean2zfc list | izf … | choice zfc OUT STMT | emit NAME OUT [STMT] | lemma NAME OUT | lemmas | check CERT… | suite DIR"
    return 2

end Lean2ZFC.Cli
