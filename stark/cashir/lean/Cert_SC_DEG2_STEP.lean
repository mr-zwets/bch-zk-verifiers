import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `SC_DEG2_STEP`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `SC_DEG2_STEP` (c0: PackedEF, c2: PackedEF, claim: PackedEF, chal: PackedEF) -> (PackedEF)
- Compiled bytecode: 375 B (158 CashVM opcodes, 9 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_SC_DEG2_STEP

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `SC_DEG2_STEP` (158 opcodes, 375 B). -/
def SC_DEG2_STEPOps : List Opcode := [
  .opSwap, pushIntOp (3 * (P * (1 + B17 + B17 * B17))), .opAdd, .opSmallInt 3, .opPick, .opDup,
  .opAdd, .opSub, .opSmallInt 2, .opPick, .opSub, pushIntOp (Int.ofNat 51),
  .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num,
  pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  .opRot, .opSmallInt 2, .opPick, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin,
  pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap,
  .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin,
  pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P,
  .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap,
  .opBin2Num, pushIntOp P, .opMod, .opAdd, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P, .opMod,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P,
  .opMod, .opAdd, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P, .opMod,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P,
  .opMod, .opAdd
]

/-- Automatically certified correctness theorem for `SC_DEG2_STEP` over `CashVM.evalOps`. -/
theorem SC_DEG2_STEP_correct
    (c0 : EF3) (c2 : EF3) (claim : EF3) (chal : EF3)
    (h_c0 : c0.Canon)
    (h_c2 : c2.Canon)
    (h_claim : claim.Canon)
    (h_chal : chal.Canon)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 158) :
    let st := evalOps SC_DEG2_STEPOps.toArray (encodeScriptNum (pack17 chal) :: encodeScriptNum (pack17 claim) :: encodeScriptNum (pack17 c2) :: encodeScriptNum (pack17 c0) :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum (pack17 (scDeg2Step c0 c2 claim chal)) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight SC_DEG2_STEPOps _ tx idx fuel hfuel (by simp only [SC_DEG2_STEPOps, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize SC_DEG2_STEPOps.toArray = opsArr
  unfold SC_DEG2_STEPOps
  rw [exec_swap]
  rw [exec_pushInt, pack17_3P]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_smallInt]
  rw [exec_pick (n := 3) (hget := rfl)]
  rw [exec_dup]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_sub]
  rw [pack17_sub]
  rw [exec_smallInt]
  rw [exec_pick (n := 2) (hget := rfl)]
  rw [exec_sub]
  rw [pack17_sub]
  rw [exec_pushInt]
  have hb_1 : (0 ≤ (((claim.c0 + 3 * P) - (c0.c0 + c0.c0)) - c2.c0) ∧ (((claim.c0 + 3 * P) - (c0.c0 + c0.c0)) - c2.c0) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (((claim.c1 + 3 * P) - (c0.c1 + c0.c1)) - c2.c1) ∧ (((claim.c1 + 3 * P) - (c0.c1 + c0.c1)) - c2.c1) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (((claim.c2 + 3 * P) - (c0.c2 + c0.c2)) - c2.c2) ∧ (((claim.c2 + 3 * P) - (c0.c2 + c0.c2)) - c2.c2) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_claim h_c0 h_c2; omega
  obtain ⟨k3_0_pad, k3_0_d0, k3_0_d1, k3_0_d2⟩ := kronecker3_pad_int (((claim.c0 + 3 * P) - (c0.c0 + c0.c0)) - c2.c0) (((claim.c1 + 3 * P) - (c0.c1 + c0.c1)) - c2.c1) (((claim.c2 + 3 * P) - (c0.c2 + c0.c2)) - c2.c2) hb_1.1.1 hb_1.1.2 hb_1.2.1.1 hb_1.2.1.2 hb_1.2.2.1 hb_1.2.2.2
  rw [exec_num2bin_ok (hpad := k3_0_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_0_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_1.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_0_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_1.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_0_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_1.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_2 : EF3 := ⟨((((claim.c0 + 3 * P) - (c0.c0 + c0.c0)) - c2.c0) % P), ((((claim.c1 + 3 * P) - (c0.c1 + c0.c1)) - c2.c1) % P), ((((claim.c2 + 3 * P) - (c0.c2 + c0.c2)) - c2.c2) % P)⟩
  have h_ef_2 : ef_2.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_2 : pack17 ⟨((((claim.c0 + 3 * P) - (c0.c0 + c0.c0)) - c2.c0) % P), ((((claim.c1 + 3 * P) - (c0.c1 + c0.c1)) - c2.c1) % P), ((((claim.c2 + 3 * P) - (c0.c2 + c0.c2)) - c2.c2) % P)⟩ = pack17 ef_2 := rfl
  rw [hdef_ef_2]
  rw [exec_rot]
  rw [exec_smallInt]
  rw [exec_pick (n := 2) (hget := rfl)]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_3_pad, kmul_3_lo, kmul_3_hi, kmul_3_b0, kmul_3_b1, kmul_3_b2⟩ := kronecker5_mul_ef c2 chal h_c2 h_chal
  rw [exec_num2bin_ok (hpad := kmul_3_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_3_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_3_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_4_pad, k3_4_d0, k3_4_d1, k3_4_d2⟩ := kronecker3_pad_int ((c2.c0 * chal.c0) + 7 * (c2.c1 * chal.c2 + c2.c2 * chal.c1)) ((c2.c0 * chal.c1 + c2.c1 * chal.c0) + 7 * (c2.c2 * chal.c2)) (c2.c0 * chal.c2 + c2.c1 * chal.c1 + c2.c2 * chal.c0) kmul_3_b0.1 kmul_3_b0.2 kmul_3_b1.1 kmul_3_b1.2 kmul_3_b2.1 kmul_3_b2.2
  rw [exec_num2bin_ok (hpad := k3_4_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_4_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_3_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_4_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_3_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_4_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_3_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_5 : EF3 := efMul c2 chal
  have h_ef_5 : ef_5.Canon := efMul_canon c2 chal
  have hdef_ef_5 : pack17 ⟨(((c2.c0 * chal.c0) + 7 * (c2.c1 * chal.c2 + c2.c2 * chal.c1)) % P), (((c2.c0 * chal.c1 + c2.c1 * chal.c0) + 7 * (c2.c2 * chal.c2)) % P), ((c2.c0 * chal.c2 + c2.c1 * chal.c1 + c2.c2 * chal.c0) % P)⟩ = pack17 ef_5 := rfl
  rw [hdef_ef_5]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_7 : (0 ≤ (ef_2.c0 + ef_5.c0) ∧ (ef_2.c0 + ef_5.c0) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (ef_2.c1 + ef_5.c1) ∧ (ef_2.c1 + ef_5.c1) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (ef_2.c2 + ef_5.c2) ∧ (ef_2.c2 + ef_5.c2) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_ef_2 h_ef_5; omega
  obtain ⟨k3_6_pad, k3_6_d0, k3_6_d1, k3_6_d2⟩ := kronecker3_pad_int (ef_2.c0 + ef_5.c0) (ef_2.c1 + ef_5.c1) (ef_2.c2 + ef_5.c2) hb_7.1.1 hb_7.1.2 hb_7.2.1.1 hb_7.2.1.2 hb_7.2.2.1 hb_7.2.2.2
  rw [exec_num2bin_ok (hpad := k3_6_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_6_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_7.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_6_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_7.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_6_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_7.1.1]
  rw [exec_add]
  rw [pack17_repack_comm1]
  let ef_8 : EF3 := ⟨((ef_2.c0 + ef_5.c0) % P), ((ef_2.c1 + ef_5.c1) % P), ((ef_2.c2 + ef_5.c2) % P)⟩
  have h_ef_8 : ef_8.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_8 : pack17 ⟨((ef_2.c0 + ef_5.c0) % P), ((ef_2.c1 + ef_5.c1) % P), ((ef_2.c2 + ef_5.c2) % P)⟩ = pack17 ef_8 := rfl
  rw [hdef_ef_8]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_9_pad, kmul_9_lo, kmul_9_hi, kmul_9_b0, kmul_9_b1, kmul_9_b2⟩ := kronecker5_mul_ef chal ef_8 h_chal h_ef_8
  rw [exec_num2bin_ok (hpad := kmul_9_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_9_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_9_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_10_pad, k3_10_d0, k3_10_d1, k3_10_d2⟩ := kronecker3_pad_int ((chal.c0 * ef_8.c0) + 7 * (chal.c1 * ef_8.c2 + chal.c2 * ef_8.c1)) ((chal.c0 * ef_8.c1 + chal.c1 * ef_8.c0) + 7 * (chal.c2 * ef_8.c2)) (chal.c0 * ef_8.c2 + chal.c1 * ef_8.c1 + chal.c2 * ef_8.c0) kmul_9_b0.1 kmul_9_b0.2 kmul_9_b1.1 kmul_9_b1.2 kmul_9_b2.1 kmul_9_b2.2
  rw [exec_num2bin_ok (hpad := k3_10_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_10_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_9_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_10_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_9_b1.1]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_10_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_9_b0.1]
  rw [exec_add]
  rw [pack17_repack_lshift]
  let ef_11 : EF3 := efMul chal ef_8
  have h_ef_11 : ef_11.Canon := efMul_canon chal ef_8
  have hdef_ef_11 : pack17 ⟨(((chal.c0 * ef_8.c0) + 7 * (chal.c1 * ef_8.c2 + chal.c2 * ef_8.c1)) % P), (((chal.c0 * ef_8.c1 + chal.c1 * ef_8.c0) + 7 * (chal.c2 * ef_8.c2)) % P), ((chal.c0 * ef_8.c2 + chal.c1 * ef_8.c1 + chal.c2 * ef_8.c0) % P)⟩ = pack17 ef_11 := rfl
  rw [hdef_ef_11]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_13 : (0 ≤ (c0.c0 + ef_11.c0) ∧ (c0.c0 + ef_11.c0) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (c0.c1 + ef_11.c1) ∧ (c0.c1 + ef_11.c1) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ (c0.c2 + ef_11.c2) ∧ (c0.c2 + ef_11.c2) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_c0 h_ef_11; omega
  obtain ⟨k3_12_pad, k3_12_d0, k3_12_d1, k3_12_d2⟩ := kronecker3_pad_int (c0.c0 + ef_11.c0) (c0.c1 + ef_11.c1) (c0.c2 + ef_11.c2) hb_13.1.1 hb_13.1.2 hb_13.2.1.1 hb_13.2.1.2 hb_13.2.2.1 hb_13.2.2.2
  rw [exec_num2bin_ok (hpad := k3_12_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_12_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_13.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_12_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_13.2.1.1]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_12_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_13.1.1]
  rw [exec_add]
  rw [pack17_repack_lshift]
  let ef_14 : EF3 := ⟨((c0.c0 + ef_11.c0) % P), ((c0.c1 + ef_11.c1) % P), ((c0.c2 + ef_11.c2) % P)⟩
  have h_ef_14 : ef_14.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_14 : pack17 ⟨((c0.c0 + ef_11.c0) % P), ((c0.c1 + ef_11.c1) % P), ((c0.c2 + ef_11.c2) % P)⟩ = pack17 ef_14 := rfl
  rw [hdef_ef_14]
  rw [exec_nil]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  congr 2; apply congrArg pack17
  unfold scDeg2Step efAdd
  dsimp only [ef_14, ef_11, ef_8, ef_5, ef_2]
  have h20 : c0.c0 + c0.c0 = 2 * c0.c0 := by omega
  have h21 : c0.c1 + c0.c1 = 2 * c0.c1 := by omega
  have h22 : c0.c2 + c0.c2 = 2 * c0.c2 := by omega
  rw [h20, h21, h22, efMul_comm chal]

#print axioms SC_DEG2_STEP_correct

end CashIR_Cert_SC_DEG2_STEP
