# `PureZFC` Certificate Format (`lean2zfc.pzfc.v0`)

Machine-readable schema: [`schema/pzfc-v0.schema.json`](../schema/pzfc-v0.schema.json).
Lean serializer: `Lean2ZFC/PureZFC/Json.lean` (`certToJson`). The standalone validator
`validator/zfc_check.py` implements exactly the checking rules below. `Parse.lean` is a utility for
cross-checking the same JSON against Lean; it is not part of the proved soundness boundary.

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
| `mp` | `p`,`q` | `Pₚ.concl = φ→ψ`, `P_q.concl = φ`, `concl = ψ`; depths and hyp lists of `Pₚ`,`P_q`, step all equal |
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

Axiom formulas are fixed by `Lean2ZFC/PureZFC/Axioms.lean`; the Python validator independently embeds
the same formulas and cross-checks them against Lean-generated axiom certificates.
