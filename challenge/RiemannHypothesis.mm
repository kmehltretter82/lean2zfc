$( The Riemann Hypothesis as a challenge: the statement, without a proof.

   Every zero s of the zeta function other than -2, -4, -6, ... has real part
   1/2.  The pole s = 1 is excluded.  This is written by hand in the notation
   of set.mm, following Mathlib's `RiemannHypothesis`.  It was NOT produced by
   lean2zfc, and nothing here proves that the two statements are equivalent.
   In particular set.mm and Mathlib define the zeta function differently.

   Place this file next to the pinned set.mm (see docs/METAMATH.md). $)

$[ set.mm $]

${
  $d n s $.
  $( The statement is a well-formed formula.  This proof is complete. $)
  riemannhypwff $p wff
    A. s e. ( CC \ { 1 } ) ( ( ( zeta ` s ) = 0 /\ -. E. n e. NN s = ( -u 2 x. n ) )
      -> ( Re ` s ) = ( 1 / 2 ) ) $=
    vs cv czeta cfv cc0 wceq vs cv c2 cneg vn cv cmul co wceq vn cn wrex wn wa vs cv cre cfv c1 c2 cdiv co wceq wi vs cc c1 csn cdif wral $.

  $( The challenge itself.  A question mark is an unknown proof, which the
     verifier reports as incomplete.  Never turn this into an axiom. $)
  riemannhyp $p |-
    A. s e. ( CC \ { 1 } ) ( ( ( zeta ` s ) = 0 /\ -. E. n e. NN s = ( -u 2 x. n ) )
      -> ( Re ` s ) = ( 1 / 2 ) ) $=
    ? $.
$}
