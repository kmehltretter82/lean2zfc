# Certificate formats

The classical first-order format `lean2zfc.pzfc.v0` is unchanged.
See [propositional natural deduction](#propositional-natural-deduction) for
propositional proofs and [IZF replay](IZF.md#certificate-replay) for the
experimental intuitionistic first-order format.

Machine-readable schema: [`schema/pzfc-v0.schema.json`](../schema/pzfc-v0.schema.json).
Lean serializer: `Lean2ZFC/PureZFC/Json.lean` (`certToJson`). The standalone validator
`validator/zfc_check.py` (Milestone 2) must implement exactly the checking rules below.

## Document

```json
{ "format": "lean2zfc.pzfc.v0", "policy": "zfOnly" | "zfc",
  "statement": <Formula>, "steps": [ <Step>, ... ] }
```

A certificate is **accepted** iff `statement` is `wfAt 0`, `steps` is non-empty, every step passes
its rule check (premise indices are strictly smaller than the step's own index), and the last
step's sequent is exactly `{depth: 0, hyps: [], concl: statement}`.

## Formula (De Bruijn, `all` binds index 0)

| JSON | Meaning |
| :--- | :--- |
| `{"k":"mem","i":i,"j":j}` | `x_i ∈ x_j` |
| `{"k":"eq","i":i,"j":j}` | `x_i = x_j` |
| `{"k":"bot"}` | `⊥` |
| `{"k":"imp","l":φ,"r":ψ}` | `φ → ψ` |
| `{"k":"all","body":φ}` | `∀x. φ` |

Derived (never serialized): `¬φ := φ → ⊥`, `φ∧ψ := ¬(φ → ¬ψ)`, `φ∨ψ := ¬φ → ψ`,
`φ↔ψ := (φ→ψ) ∧ (ψ→φ)`, `∃φ := ¬∀¬φ`, `∃!φ := ∃(φ ∧ ∀(φ[0↦new] → new = 0))`.

Helper operations: `shift c k φ` adds `k` to free indices `≥ c`; `inst φ v` substitutes free variable
`v` for bound index 0 of `φ` and lowers other free indices by one; `wfAt d φ` iff all free indices `< d`.

## Step

`{"rule": <Rule>, "seq": {"depth": d, "hyps": [φ...], "concl": φ}}` — all formulas must be `wfAt d`.
Let `Pₚ` denote the sequent of step `p`.

| `op` | Fields | Accepted iff |
| :--- | :--- | :--- |
| `hyp` | – | `hyps = [concl]` |
| `weaken` | `p` | same depth/concl as `Pₚ`; every hyp of `Pₚ` occurs in `hyps` |
| `mp` | `p`,`q` | `Pₚ.concl = φ→ψ`, `P_q.concl = φ`, `concl = ψ`; depths of `Pₚ`,`P_q`, step all equal; every hyp of `Pₚ` and of `P_q` occurs in `hyps` |
| `impIntro` | `p`,`phi` | same depth; `hyps = Pₚ.hyps` with all copies of `phi` removed; `concl = phi → Pₚ.concl` |
| `exFalso` | `p` | `Pₚ.concl = ⊥`, same depth & hyps |
| `dne` | `p` | `Pₚ.concl = ¬¬concl`, same depth & hyps |
| `allIntro` | `p` | `concl = all φ`; `Pₚ = (depth+1, hyps.map(shift 0 1), φ)` (eigenvariable condition) |
| `allElim` | `p`,`v` | `Pₚ.concl = all φ`; same depth & hyps; `v < depth`; `concl = inst φ v` |
| `eqRefl` | – | `hyps = []`, `concl = eq i i` |
| `eqSubst` | `phi`,`i`,`j` | `hyps = []`, `i,j < depth`, `phi` is `wfAt (depth+1)`, `concl = (x_i = x_j) → inst phi i → inst phi j` |
| `liftDepth` | `p` | `Pₚ.depth+1 = depth`; `hyps = Pₚ.hyps.map(shift 0 1)`; `concl = shift 0 1 Pₚ.concl` |
| `dropDepth` | `p` | `Pₚ.depth = depth+1`; `Pₚ.hyps = hyps.map(shift 0 1)`; `Pₚ.concl = shift 0 1 concl` |
| `axiom` | `axiom` | `hyps = []`; `concl` is the axiom's formula (see `ZFAxiom.formula`); `choice` only if policy is `zfc`; schema side conditions below |

Schema side conditions at depth `d` (checked on De Bruijn indices):
* `separation phi`: `phi` is `wfAt (d+3)` and index `1` (`B`) is not free in `phi`.
* `replacement psi`: `psi` is `wfAt (d+4)` and index `3` (`B`) is not free in `psi`.

Axiom formulas are fixed by `Lean2ZFC/PureZFC/Axioms.lean`; the Python validator must embed the same
formulas (cross-checked by comparing serialized axiom certificates in Milestone 2).

## Propositional natural deduction

The [v1 schema](../schema/nd-v1.schema.json) specifies the exact fields.
Here is the minimal proof of `P → P`.

```json
{
  "format": "lean2zfc.nd.v1",
  "logic": "minimal",
  "theory": "none",
  "statement": {"imp":{"p":{"atom":{"i":0}},"q":{"atom":{"i":0}}}},
  "proof": {"intro":{"p":{"atom":{"i":0}},"d":{"hyp":{"i":0}}}}
}
```

Each constructor with fields is a single-key object. The fieldless constructors
are strings. Formulas are `"top"`, `"bot"`, `atom(i)`, `imp(p,q)`, `conj(p,q)` and
`disj(p,q)`. Atom numbers start at zero in parameter order. Hypothesis numbers
start at zero at the innermost introduction and never refer to atoms.

| Constructor and fields | Inference under the current hypotheses |
| --- | --- |
| `hyp(i)` | Retrieve hypothesis i, rejecting out-of-range indices |
| `"truth"` | Derive ⊤ |
| `intro(p,d)` | If d derives q with p prepended to the context, derive p → q |
| `mp(f,x)` | From p → q and p derive q |
| `pair(a,b)` | From p and q derive p ∧ q |
| `left(d)`, `right(d)` | Project a conjunct |
| `inl(q,d)`, `inr(p,d)` | Introduce p ∨ q from the proven side d |
| `cases(d,l,r)` | From p ∨ q, p → s and q → s derive s |
| `explosion(p,d)` | From ⊥ derive p in intuitionistic or classical logic |
| `em(p)` | Derive p ∨ (p → ⊥) in classical logic |

Start at the empty context and require exact equality with the statement.
The Python options `--logic` and `--theory` constrain the certificate's permissions.
A proof must respect its declared rules as well as any stricter limit. The older
`--policy` option explicitly overrides a PureZFC policy and cannot be combined
with `--theory`. Always supply an independently obtained `--expect-statement`
when checking a claim about a specific theorem. The Metamath exporters accept
only PureZFC documents.

### Gödel–Gentzen certificates

`lean2zfc.nd.gg.v1` adds a required `source` formula to the natural deduction
document. `logic` must be `minimal`, `theory` must be `none`. The two checkers
recompute the [translation](SPECIFICATION.md#54-negative-translation) of
`source` and compare it with `statement` before accepting the target proof.
The source formula is metadata, never a premise. The translation is not
injective, so pin both formulas if the original claim matters. For example
`P ∨ Q` and `¬(¬P ∧ ¬Q)` have the same translation.
Use `--expect-source` and `--expect-statement`. The document does not attest
to the provenance of the Lean declaration or carry the classical derivation.

## Shared formulas

The [DAG schema](../schema/pzfc-dag-v1.schema.json) describes the alternative
`lean2zfc.pzfc.dag.v1` transport. The top-level object adds a `nodes` array.
Every formula slot in v0 becomes a zero-based integer into that table,
including `statement`, hypotheses, conclusions, rule arguments and schema
parameters. An expected statement file is still a standalone v0 formula.

| Table row | Interpretation |
| --- | --- |
| `["bot"]` | Falsity |
| `["mem",i,j]`, `["eq",i,j]` | Variable indices i and j |
| `["imp",a,b]` | Implication between earlier rows a and b |
| `["all",a]` | Universal quantification over earlier row a |

Both readers reject unknown or forward references. They bound the expansion
of any one row to 4,194,304 formula nodes and height 512 before recursive
checking. These are resource guards for shared input. The existing calculus,
theory policy and expanded node metric are unchanged. Reuse never relaxes
the requirement to check each occurrence at the actual sequent depth.

The shared writer applies both limits to every row, including those used
only by intermediate proof steps. If a limit is exceeded, export fails
before either output is opened. For example, reflexivity on `Fin 166` has
statement height 512 and an intermediate formula of height 514.

## Input conventions

Write indices as nonnegative JSON integers. Both readers also accept exponent
notation when shifting the decimal point leaves no fractional places in
Lean's number representation. For example, `0e0` and `0.0e1` are accepted
as zero, while `0.0` and `0e-1` retain a fractional place and are rejected.
The Python reader performs this conversion using integer arithmetic.

If supplied, `--expect-source` and `--expect-statement` must name readable
files. An empty path produces an I/O error. Give each output its own path.
The writers check existing files and reserve new names before writing any
certificate or statement, including on case-insensitive filesystems.
