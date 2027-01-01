# Verifying lean2zfc certificates with Metamath

[validator/zfc2mm.py](../validator/zfc2mm.py) accepts expanded or shared PureZFC JSON and
produces a compressed Metamath proof of its closed first-order statement. Python
3.9 or later and the standard library suffice for conversion. You can run a
[Metamath verifier](https://github.com/metamath/metamath-exe) on the result
without Lean or the converter.

| Option | File contents | What a verifier checks |
| --- | --- | --- |
| `--standalone OUT.mm` | Fixed syntax, inference rules and set schemas, then one theorem | The proof follows from the bundled basis. Review the basis separately. |
| `--setmm OUT.mm` | An include of `set.mm`, local variables, distinctness declarations and one theorem | The proof follows from existing library results. The exporter adds no axioms or essential hypotheses. |

For an independent check against an established foundation, use the library
version. For a small proof file that can travel alone, use the standalone one.

## Run both

Start with the [README example](../README.md#try-a-named-theorem). Fetch the
[pinned public-domain database](https://github.com/metamath/set.mm/blob/62ea0aa218114d9cfba5e13a3ab4063b3d6338ae/set.mm)
once, in the same directory as the library output.

```sh
mkdir -p artifacts/mm
curl -fL https://raw.githubusercontent.com/metamath/set.mm/62ea0aa218114d9cfba5e13a3ab4063b3d6338ae/set.mm -o artifacts/mm/set.mm
python3 validator/zfc2mm.py artifacts/empty.cert.json \
  --expect-statement artifacts/empty.stmt.json --name empty \
  --standalone artifacts/mm/empty-standalone.mm --setmm artifacts/mm/empty-set.mm
```

Omit either output option to produce only the other file. Only the library
option reads `set.mm`. The output label is `l2zfc.` followed by the name.
Supply your own trusted `--expect-statement` for correspondence with a particular
claim. Otherwise the validator checks the certificate's own claim.

With the reference executable on your path, run these commands from the output
directory so the include resolves to the same file. Check the verifier's log
for success, as it can report a proof error and still exit with status zero.

```sh
cd artifacts/mm
metamath 'read empty-standalone.mm' 'verify proof *' 'exit'
metamath 'read empty-set.mm' 'verify proof *' 'show trace_back l2zfc.empty /axioms' 'exit'
```

The first command verifies the bundled proof. The second verifies the entire
library as well. If the pinned database is already verified, `verify proof l2zfc.*`
selects just the generated theorem. To verify a standalone file using
[mmverify.py](https://github.com/david-a-wheeler/mmverify.py), run
`python3 mmverify.py empty-standalone.mm -v 1`.

[RiemannHypothesis.mm](../challenge/RiemannHypothesis.mm) states the Riemann
Hypothesis in the notation of `set.mm`, with an unknown proof `?`. It was written by
hand and is independent of the exporter. Its equivalence to Mathlib's statement is unproved.

## ZF and ZFC

The default is `zfOnly`. Choice is permitted only when the input policy is
`zfc` **and** the caller passes `--policy zfc`. This is permission to use Choice.
An unused axiom step does not create a dependency in the emitted proof.
The validator checks every input step, including unused ones. The report
describes the dependencies reachable from the output theorem.

Try the disjoint-family form of the Axiom of Choice itself. Run from the
repository root, after the database download and Leap build.

```sh
mkdir -p artifacts/suite
scripts/lean2zfc suite artifacts/suite
python3 validator/zfc2mm.py artifacts/suite/ok-choice.json --policy zfc --name choice \
  --standalone artifacts/mm/choice-standalone.mm --setmm artifacts/mm/choice-set.mm
cd artifacts/mm
metamath 'read choice-set.mm' 'verify proof *' 'show trace_back l2zfc.choice /axioms' 'exit'
```

Omitting `--policy zfc` rejects this certificate. The standalone basis includes
[choice.mm](../validator/metamath/choice.mm) only for a proof using its
`z-choice` rule. The library version derives the same formula from
[`ac8`](https://us.metamath.org/mpeuni/ac8.html). On this revision it depends on
`ax-ac2`. This test exercises an actual Choice step. The Lean source command
`#zfc_certify` defaults to ZF. Adding `with zfc` permits Choice, although the
compiler currently produces proofs without it. Lowering arbitrary Lean uses of
`Classical.choice` is outside the current fragment.

## What to trust

1. The input passes [zfc_check.py](../validator/zfc_check.py) before export.
   [logic.py](../validator/metamath/logic.py) translates a sequent to an
   implication from a conjunction of its hypotheses. Stable variable levels
   represent free indices. Bound names follow quantifier nesting height.
   Congruence proofs justify substitutions and bound-variable changes. The
   Metamath verifier enforces `$d` restrictions.
2. The [standalone basis](../validator/metamath/standalone.mm) is fixed across
   inputs. Its inference schemas include derived rules from classical logic.
   In particular the converter cannot add an arbitrary certificate conclusion
   as a new axiom. The standard library route derives the set-theory formulas
   via [axioms.py](../validator/metamath/axioms.py). For example, Replacement
   uses `axrep5` after deriving single-valuedness from unique existence.
3. [library.py](../validator/metamath/library.py) checks the SHA-256 digest
   `36f7e40d61227f1acaf7d8f06e6733e1727fd951379971c6b415a29e68040942`.
   It traverses dependencies of referenced theorems, conservatively including
   every label in each compressed proof's table. It accepts syntax and
   definitions in this pinned database and restricts the remaining assertion
   axioms to logic and ZF. ZFC additionally permits `ax-ac`, `ax-ac2`, `ax-cc`
   and `ax-dc`. Both modes exclude `ax-groth`. The include is resolved again
   at verification time. Keep that copy pinned and inspect the actual trace.
4. Metamath checks the theorem written in the file. The exporter and the
   correspondence between that theorem and the input are outside the Lean
   soundness proof. The tests independently read the emitted proposition back
   into de Bruijn syntax and compare it with the expected sentence. For
   `Nat.zero_add`, that sentence is the expanded graph-and-recursion translation.
   Equivalence to a textbook statement using the library's arithmetic notation
   would require a further proof.

## Measurements and tests

The measured sizes are bytes. The library column excludes the shared
52,353,185-byte `set.mm`. The standalone column includes the inference basis.

| Input | JSON | Standalone | Library proof | Choice used |
| --- | ---: | ---: | ---: | --- |
| `myNot_myNot` | 18,692,373 | 689,142 | 685,679 | No |
| `empty_fn_ext` | 7,766,418 | 333,479 | 329,947 | No |
| `Nat.zero_add` | 185,962,182 | 2,384,811 | 2,388,951 | No |
| Choice axiom | 2,915 | 10,485 | 6,545 | Yes |

The arithmetic theorems start from [shared JSON](CERTIFICATE_SCHEMA.md#shared-formulas).
The reference verifier accepted both outputs for the first four. None uses Choice.

| Input | Shared JSON | Standalone | Library proof | Verified by Metamath |
| --- | ---: | ---: | ---: | --- |
| `Nat.add_assoc` | 1,489,413 | 4,288,449 | 4,285,470 | Yes |
| `Nat.add_comm` | 2,378,109 | 7,352,882 | 7,351,976 | Yes |
| `Nat.mul_zero` | 985,503 | 2,594,162 | 2,590,635 | Yes |
| `Nat.mul_succ` | 1,399,605 | 4,004,108 | 4,001,705 | Yes |
| `Nat.mul_comm` | 7,794,642 | 26,774,445 | not measured | **No**, out of memory |

`Nat.mul_comm` has been checked by Lean and by `zfc_check.py` only. The reference
verifier stores the expanded formula of every proof step. On the standalone file it
reached 37.8 GB and was killed by the operating system, without reporting a proof
error. Splitting the export into separately verified lemmas should avoid this.

The proof writer reuses syntax and proof subtrees through Metamath's compressed
proof references. These sizes leave the cost of generating and reading the
original JSON unchanged.

The [reference verifier](https://github.com/metamath/metamath-exe/tree/580b4bd5ae6f2a0d746398b0033cddccba1b418b)
accepted all 48,701 proofs in a combined run with the pinned database and the
four exported theorems. The standalone files also passed `mmverify.py`.

Run `python3 tests/test_metamath.py -v` for the basic tests. To include library
auditing and external verification, set `SET_MM` and `METAMATH`. For the larger
examples, also set `ZFC_EXAMPLES` to a directory containing the three pairs of
`NAME.cert.json` and `NAME.stmt.json`. To generate them, create
`artifacts/source` and run the following file through `~/.local/bin/leap lean`.

```lean
import Lean2ZFC
import Lean2ZFCTests.Examples

open Lean2ZFC.Examples
#zfc_certify myNot_myNot to "artifacts/source/myNot_myNot.cert.json" "artifacts/source/myNot_myNot.stmt.json"
#zfc_certify empty_fn_ext to "artifacts/source/empty_fn_ext.cert.json" "artifacts/source/empty_fn_ext.stmt.json"
#zfc_certify Nat.zero_add to "artifacts/source/Nat.zero_add.cert.json" "artifacts/source/Nat.zero_add.stmt.json"
```

```sh
METAMATH="$(command -v metamath)" SET_MM=artifacts/mm/set.mm ZFC_EXAMPLES=artifacts/source \
  python3 tests/test_metamath.py -v
```

For the shared arithmetic examples, generate them with
[arithmetic.lean](../scripts/arithmetic.lean) and set `ZFC_DAG=artifacts/dag`.
`Nat.mul_comm` also needs `ZFC_LARGE=1` and more than 37.8 GB of memory.
