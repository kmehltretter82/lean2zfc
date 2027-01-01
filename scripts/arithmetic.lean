import Lean2ZFC

/-! Extended arithmetic benchmark. Run after creating artifacts/dag.
Kept separate from the default tests because of proof generation cost. -/
#zfc_certify Nat.zero_add to "artifacts/dag/Nat.zero_add.dag.json" "artifacts/dag/Nat.zero_add.stmt.json"
#zfc_certify Nat.add_assoc to "artifacts/dag/Nat.add_assoc.dag.json" "artifacts/dag/Nat.add_assoc.stmt.json"
#zfc_certify Nat.add_comm to "artifacts/dag/Nat.add_comm.dag.json" "artifacts/dag/Nat.add_comm.stmt.json"
#zfc_certify Nat.mul_zero to "artifacts/dag/Nat.mul_zero.dag.json" "artifacts/dag/Nat.mul_zero.stmt.json"
#zfc_certify Nat.mul_succ to "artifacts/dag/Nat.mul_succ.dag.json" "artifacts/dag/Nat.mul_succ.stmt.json"
#zfc_certify Nat.mul_comm to "artifacts/dag/Nat.mul_comm.dag.json" "artifacts/dag/Nat.mul_comm.stmt.json"
