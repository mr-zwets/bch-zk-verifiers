import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `MULE_PK`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `MULE_PK` (a: PackedEF, y: PackedEF) -> (PackedEF)
- Compiled bytecode: 70 B (34 CashVM opcodes, 4 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_MULE_PK

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `MULE_PK` (34 opcodes, 70 B). -/
def MULE_PKOps : List Opcode := [
  .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num,
  .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51),
  .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num,
  pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num,
  pushIntOp P, .opMod, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap,
  .opBin2Num, pushIntOp P, .opMod, .opAdd
]

/-- Automatically certified correctness theorem for `MULE_PK` over `CashVM.evalOps`. -/
theorem MULE_PK_correct
    (a : EF3) (y : EF3)
    (h_a : a.Canon)
    (h_y : y.Canon)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 34) :
    let st := evalOps MULE_PKOps.toArray (encodeScriptNum (pack17 y) :: encodeScriptNum (pack17 a) :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum (pack17 (efMul a y)) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight MULE_PKOps _ tx idx fuel hfuel (by simp only [MULE_PKOps, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize MULE_PKOps.toArray = opsArr
  unfold MULE_PKOps
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_0_pad, kmul_0_lo, kmul_0_hi, kmul_0_b0, kmul_0_b1, kmul_0_b2⟩ := kronecker5_mul_ef a y h_a h_y
  rw [exec_num2bin_ok (hpad := kmul_0_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_0_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_0_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_1_pad, k3_1_d0, k3_1_d1, k3_1_d2⟩ := kronecker3_pad_int ((a.c0 * y.c0) + 7 * (a.c1 * y.c2 + a.c2 * y.c1)) ((a.c0 * y.c1 + a.c1 * y.c0) + 7 * (a.c2 * y.c2)) (a.c0 * y.c2 + a.c1 * y.c1 + a.c2 * y.c0) kmul_0_b0.1 kmul_0_b0.2 kmul_0_b1.1 kmul_0_b1.2 kmul_0_b2.1 kmul_0_b2.2
  rw [exec_num2bin_ok (hpad := k3_1_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_1_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_0_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_1_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_0_b1.1]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_1_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_0_b0.1]
  rw [exec_add]
  rw [pack17_repack_lshift]
  let ef_2 : EF3 := efMul a y
  have h_ef_2 : ef_2.Canon := efMul_canon a y
  have hdef_ef_2 : pack17 ⟨(((a.c0 * y.c0) + 7 * (a.c1 * y.c2 + a.c2 * y.c1)) % P), (((a.c0 * y.c1 + a.c1 * y.c0) + 7 * (a.c2 * y.c2)) % P), ((a.c0 * y.c2 + a.c1 * y.c1 + a.c2 * y.c0) % P)⟩ = pack17 ef_2 := rfl
  rw [hdef_ef_2]
  rw [exec_nil]
  exact ⟨rfl, rfl, rfl⟩

#print axioms MULE_PK_correct

end CashIR_Cert_MULE_PK
