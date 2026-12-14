import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `ROT_BF_48`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `ROT_BF_48` (v0: Goldilocks, v1: Goldilocks) -> (Goldilocks, Goldilocks)
- Compiled bytecode: 41 B (13 CashVM opcodes, 1 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_ROT_BF_48

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `ROT_BF_48` (13 opcodes, 41 B). -/
def ROT_BF_48Ops : List Opcode := [
  .op2Dup, .opAdd, pushIntOp P, .opMod, .opRot, .opRot,
  .opSub, pushIntOp P, .opAdd, pushIntOp (Int.ofNat 48), .opLShiftNum, pushIntOp P,
  .opMod
]

/-- Automatically certified correctness theorem for `ROT_BF_48` over `CashVM.evalOps`. -/
theorem ROT_BF_48_correct
    (v0 : Int) (v1 : Int)
    (h_v0_lo : 0 ≤ v0) (h_v0_hi : v0 < P)
    (h_v1_lo : 0 ≤ v1) (h_v1_hi : v1 < P)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 13) :
    let st := evalOps ROT_BF_48Ops.toArray (encodeScriptNum v1 :: encodeScriptNum v0 :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum (((v0 - v1 + P) * (Int.ofNat (2 ^ 48) % P)) % P) :: encodeScriptNum ((v0 + v1) % P) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight ROT_BF_48Ops _ tx idx fuel hfuel (by simp only [ROT_BF_48Ops, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize ROT_BF_48Ops.toArray = opsArr
  unfold ROT_BF_48Ops
  rw [exec_2dup]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  have hnn_0 : 0 ≤ (v0 + v1) := by omega
  rw [tmod_P_eq _ hnn_0]
  rw [exec_rot]
  rw [exec_rot]
  rw [exec_sub]
  rw [exec_pushInt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  have hsh_nn_1 : 0 ≤ ((v0 - v1) + P) * Int.ofNat (2 ^ 48) := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hsh_nn_1]
  rw [exec_nil]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [goldilocks_lshift_rot]

#print axioms ROT_BF_48_correct

end CashIR_Cert_ROT_BF_48
