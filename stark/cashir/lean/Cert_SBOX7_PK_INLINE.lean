import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `SBOX7_PK_INLINE`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `SBOX7_PK_INLINE` (x: PackedEF) -> (PackedEF)
- Compiled bytecode: 284 B (140 CashVM opcodes, 12 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_SBOX7_PK_INLINE

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `SBOX7_PK_INLINE` (140 opcodes, 284 B). -/
def SBOX7_PK_INLINEOps : List Opcode := [
  .opDup, .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51),
  .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opSwap, .opBin2Num, pushIntOp P, .opMod, .opAdd, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P, .opMod, .opAdd,
  .opOver, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit,
  .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd,
  pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit,
  .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap,
  .opBin2Num, pushIntOp P, .opMod, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opSwap, .opBin2Num, pushIntOp P, .opMod, .opAdd, .opDup,
  .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num,
  .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51),
  .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num,
  pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num,
  pushIntOp P, .opMod, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap,
  .opBin2Num, pushIntOp P, .opMod, .opAdd, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P, .opMod,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P,
  .opMod, .opAdd
]

/-- Automatically certified correctness theorem for `SBOX7_PK_INLINE` over `CashVM.evalOps`. -/
theorem SBOX7_PK_INLINE_correct
    (x : EF3)
    (h_x : x.Canon)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 140) :
    let st := evalOps SBOX7_PK_INLINEOps.toArray (encodeScriptNum (pack17 x) :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum (pack17 (efSbox7 x)) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight SBOX7_PK_INLINEOps _ tx idx fuel hfuel (by simp only [SBOX7_PK_INLINEOps, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize SBOX7_PK_INLINEOps.toArray = opsArr
  unfold SBOX7_PK_INLINEOps
  rw [exec_dup]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_0_pad, kmul_0_lo, kmul_0_hi, kmul_0_b0, kmul_0_b1, kmul_0_b2⟩ := kronecker5_mul_ef x x h_x h_x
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
  obtain ⟨k3_1_pad, k3_1_d0, k3_1_d1, k3_1_d2⟩ := kronecker3_pad_int ((x.c0 * x.c0) + 7 * (x.c1 * x.c2 + x.c2 * x.c1)) ((x.c0 * x.c1 + x.c1 * x.c0) + 7 * (x.c2 * x.c2)) (x.c0 * x.c2 + x.c1 * x.c1 + x.c2 * x.c0) kmul_0_b0.1 kmul_0_b0.2 kmul_0_b1.1 kmul_0_b1.2 kmul_0_b2.1 kmul_0_b2.2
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
  let ef_2 : EF3 := efMul x x
  have h_ef_2 : ef_2.Canon := efMul_canon x x
  have hdef_ef_2 : pack17 ⟨(((x.c0 * x.c0) + 7 * (x.c1 * x.c2 + x.c2 * x.c1)) % P), (((x.c0 * x.c1 + x.c1 * x.c0) + 7 * (x.c2 * x.c2)) % P), ((x.c0 * x.c2 + x.c1 * x.c1 + x.c2 * x.c0) % P)⟩ = pack17 ef_2 := rfl
  rw [hdef_ef_2]
  rw [exec_over]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_3_pad, kmul_3_lo, kmul_3_hi, kmul_3_b0, kmul_3_b1, kmul_3_b2⟩ := kronecker5_mul_ef ef_2 x h_ef_2 h_x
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
  obtain ⟨k3_4_pad, k3_4_d0, k3_4_d1, k3_4_d2⟩ := kronecker3_pad_int ((ef_2.c0 * x.c0) + 7 * (ef_2.c1 * x.c2 + ef_2.c2 * x.c1)) ((ef_2.c0 * x.c1 + ef_2.c1 * x.c0) + 7 * (ef_2.c2 * x.c2)) (ef_2.c0 * x.c2 + ef_2.c1 * x.c1 + ef_2.c2 * x.c0) kmul_3_b0.1 kmul_3_b0.2 kmul_3_b1.1 kmul_3_b1.2 kmul_3_b2.1 kmul_3_b2.2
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
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_4_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_3_b1.1]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_4_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_3_b0.1]
  rw [exec_add]
  rw [pack17_repack_lshift]
  let ef_5 : EF3 := efMul ef_2 x
  have h_ef_5 : ef_5.Canon := efMul_canon ef_2 x
  have hdef_ef_5 : pack17 ⟨(((ef_2.c0 * x.c0) + 7 * (ef_2.c1 * x.c2 + ef_2.c2 * x.c1)) % P), (((ef_2.c0 * x.c1 + ef_2.c1 * x.c0) + 7 * (ef_2.c2 * x.c2)) % P), ((ef_2.c0 * x.c2 + ef_2.c1 * x.c1 + ef_2.c2 * x.c0) % P)⟩ = pack17 ef_5 := rfl
  rw [hdef_ef_5]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_6_pad, kmul_6_lo, kmul_6_hi, kmul_6_b0, kmul_6_b1, kmul_6_b2⟩ := kronecker5_mul_ef ef_5 ef_5 h_ef_5 h_ef_5
  rw [exec_num2bin_ok (hpad := kmul_6_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_6_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_6_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_7_pad, k3_7_d0, k3_7_d1, k3_7_d2⟩ := kronecker3_pad_int ((ef_5.c0 * ef_5.c0) + 7 * (ef_5.c1 * ef_5.c2 + ef_5.c2 * ef_5.c1)) ((ef_5.c0 * ef_5.c1 + ef_5.c1 * ef_5.c0) + 7 * (ef_5.c2 * ef_5.c2)) (ef_5.c0 * ef_5.c2 + ef_5.c1 * ef_5.c1 + ef_5.c2 * ef_5.c0) kmul_6_b0.1 kmul_6_b0.2 kmul_6_b1.1 kmul_6_b1.2 kmul_6_b2.1 kmul_6_b2.2
  rw [exec_num2bin_ok (hpad := k3_7_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_7_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_6_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_7_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_6_b1.1]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_7_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_6_b0.1]
  rw [exec_add]
  rw [pack17_repack_lshift]
  let ef_8 : EF3 := efMul ef_5 ef_5
  have h_ef_8 : ef_8.Canon := efMul_canon ef_5 ef_5
  have hdef_ef_8 : pack17 ⟨(((ef_5.c0 * ef_5.c0) + 7 * (ef_5.c1 * ef_5.c2 + ef_5.c2 * ef_5.c1)) % P), (((ef_5.c0 * ef_5.c1 + ef_5.c1 * ef_5.c0) + 7 * (ef_5.c2 * ef_5.c2)) % P), ((ef_5.c0 * ef_5.c2 + ef_5.c1 * ef_5.c1 + ef_5.c2 * ef_5.c0) % P)⟩ = pack17 ef_8 := rfl
  rw [hdef_ef_8]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_9_pad, kmul_9_lo, kmul_9_hi, kmul_9_b0, kmul_9_b1, kmul_9_b2⟩ := kronecker5_mul_ef x ef_8 h_x h_ef_8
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
  obtain ⟨k3_10_pad, k3_10_d0, k3_10_d1, k3_10_d2⟩ := kronecker3_pad_int ((x.c0 * ef_8.c0) + 7 * (x.c1 * ef_8.c2 + x.c2 * ef_8.c1)) ((x.c0 * ef_8.c1 + x.c1 * ef_8.c0) + 7 * (x.c2 * ef_8.c2)) (x.c0 * ef_8.c2 + x.c1 * ef_8.c1 + x.c2 * ef_8.c0) kmul_9_b0.1 kmul_9_b0.2 kmul_9_b1.1 kmul_9_b1.2 kmul_9_b2.1 kmul_9_b2.2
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
  let ef_11 : EF3 := efMul x ef_8
  have h_ef_11 : ef_11.Canon := efMul_canon x ef_8
  have hdef_ef_11 : pack17 ⟨(((x.c0 * ef_8.c0) + 7 * (x.c1 * ef_8.c2 + x.c2 * ef_8.c1)) % P), (((x.c0 * ef_8.c1 + x.c1 * ef_8.c0) + 7 * (x.c2 * ef_8.c2)) % P), ((x.c0 * ef_8.c2 + x.c1 * ef_8.c1 + x.c2 * ef_8.c0) % P)⟩ = pack17 ef_11 := rfl
  rw [hdef_ef_11]
  rw [exec_nil]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [efSbox7]
  congr 2; apply congrArg pack17
  exact efMul_comm x _

#print axioms SBOX7_PK_INLINE_correct

end CashIR_Cert_SBOX7_PK_INLINE
