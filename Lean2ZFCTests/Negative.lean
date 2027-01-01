import Lean2ZFCTests.Logic

namespace Lean2ZFC.Source.LogicTests
open Lean ND

theorem peirce (P Q : Prop) : ((P → Q) → P) → P :=
  fun f => Or.elim (Classical.em P) (fun p => p) (fun n => f (fun p => False.elim (n p)))

#zfc_negative peirce
#zfc_negative excluded
#zfc_negative explode
#zfc_negative or_comm
#zfc_negative usePair

private def checkOpen : Except String Unit := do
  let p := Formula.atom 0
  let q := Formula.atom 1
  let a := Formula.disj p q
  let ctx := [a, .imp p (.conj p p), .imp q (.conj p p)]
  let d ← Negative.translate ctx (.conj p p) (.cases (.hyp 0) (.hyp 1) (.hyp 2))
  let ⟨r, _⟩ ← ND.infer .minimal (ctx.map negative) d
  unless r == .conj p.neg.neg p.neg.neg do throw "incorrect translated hypotheses"
  if (ND.infer .minimal ctx d).toOption.isSome then throw "untranslated hypotheses"
  if (Negative.translate [] p .truth).toOption.isSome then throw "wrong input statement"
  unless negative (.imp .bot p) == .imp .bot p.neg.neg do throw "translated explosion"
  let d ← Negative.translate [] (.imp .bot p) (.intro .bot (.explosion p (.hyp 0)))
  Negative.checkDocument (Negative.document (.imp .bot p) d)
  if (Negative.checkDocument (Negative.document (.imp .bot q) d)).toOption.isSome then
    throw "wrong translated goal"

#guard checkOpen.toOption.isSome

end Lean2ZFC.Source.LogicTests
