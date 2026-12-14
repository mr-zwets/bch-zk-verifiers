import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `POSEIDON2_FULL_ROUND_4`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `POSEIDON2_FULL_ROUND_4` (x0: PackedEF, x1: PackedEF, x2: PackedEF, x3: PackedEF, rc0: Goldilocks, rc1: Goldilocks, rc2: Goldilocks, rc3: Goldilocks) -> (PackedEF, PackedEF, PackedEF, PackedEF)
- Compiled bytecode: 1716 B (868 CashVM opcodes, 19 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_POSEIDON2_FULL_ROUND_4

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `POSEIDON2_FULL_ROUND_4` (868 opcodes, 1716 B). -/
def POSEIDON2_FULL_ROUND_4Ops : List Opcode := [
  .opSmallInt 7, .opRoll, .opSmallInt 4, .opRoll, .opAdd, pushIntOp (Int.ofNat 51),
  .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num,
  pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  .opDup, .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51),
  .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, .opOver, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin,
  pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap,
  .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opDup, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, .opToAltStack, .opSmallInt 5,
  .opRoll, .opSmallInt 3, .opRoll, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin,
  pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P,
  .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, .opDup,
  .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit,
  .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd,
  pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit,
  .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, .opOver, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51),
  .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin,
  pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap,
  .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin,
  pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap,
  .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opSmallInt 4, .opRoll, .opSmallInt 3,
  .opRoll, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opDup, .opDup, .opMul,
  pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7,
  .opMul, .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin,
  pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P,
  .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, .opOver,
  .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num,
  .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51),
  .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num,
  pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit,
  .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd,
  pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit,
  .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit,
  .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd,
  pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit,
  .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opAdd,
  pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17), .opSplit,
  .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack,
  .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opSwap, .opBin2Num, pushIntOp P, .opMod, .opAdd,
  .opDup, .opDup, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin, pushIntOp (Int.ofNat 51),
  .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, .opOver, .opMul, pushIntOp (Int.ofNat 85), .opNum2Bin,
  pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap,
  .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opDup, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd, .opMul, pushIntOp (Int.ofNat 85),
  .opNum2Bin, pushIntOp (Int.ofNat 51), .opSplit, .opBin2Num, .opSmallInt 7, .opMul,
  .opSwap, .opBin2Num, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opSwap, .opBin2Num,
  pushIntOp P, .opMod, .opAdd, .opFromAltStack, .opDup, .opSmallInt 4,
  .opPick, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick,
  .opAdd, .opAdd, .opDup, .opSmallInt 2, .opPick, .opAdd,
  .opToAltStack, .opSmallInt 4, .opPick, .opDup, .opAdd, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, .opOver, .opSmallInt 6, .opRoll, .opAdd,
  .opToAltStack, .opSmallInt 4, .opPick, .opDup, .opAdd, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit, pushIntOp (Int.ofNat 17),
  .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136), .opLShiftNum,
  .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack, .opAdd,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll,
  .opAdd, .opToAltStack, .opSmallInt 4, .opPick, .opDup, .opAdd,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17), .opSplit,
  pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod, pushIntOp (Int.ofNat 136),
  .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod, .opFromAltStack,
  .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P,
  .opMod, .opFromAltStack, .opAdd, .opSmallInt 3, .opRoll, .opSmallInt 5,
  .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opRoll, .opDup,
  .opAdd, .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 51), .opNum2Bin, pushIntOp (Int.ofNat 17),
  .opSplit, pushIntOp (Int.ofNat 17), .opSplit, .opBin2Num, pushIntOp P, .opMod,
  pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num, pushIntOp P, .opMod,
  .opFromAltStack, .opAdd, pushIntOp (Int.ofNat 136), .opLShiftNum, .opToAltStack, .opBin2Num,
  pushIntOp P, .opMod, .opFromAltStack, .opAdd
]

/-- Automatically certified correctness theorem for `POSEIDON2_FULL_ROUND_4` over `CashVM.evalOps`. -/
theorem POSEIDON2_FULL_ROUND_4_correct
    (x0 : EF3) (x1 : EF3) (x2 : EF3) (x3 : EF3) (rc0 : Int) (rc1 : Int) (rc2 : Int) (rc3 : Int)
    (h_x0 : x0.Canon)
    (h_x1 : x1.Canon)
    (h_x2 : x2.Canon)
    (h_x3 : x3.Canon)
    (h_rc0_lo : 0 ≤ rc0) (h_rc0_hi : rc0 < P)
    (h_rc1_lo : 0 ≤ rc1) (h_rc1_hi : rc1 < P)
    (h_rc2_lo : 0 ≤ rc2) (h_rc2_hi : rc2 < P)
    (h_rc3_lo : 0 ≤ rc3) (h_rc3_hi : rc3 < P)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 868) :
    let st := evalOps POSEIDON2_FULL_ROUND_4Ops.toArray (encodeScriptNum rc3 :: encodeScriptNum rc2 :: encodeScriptNum rc1 :: encodeScriptNum rc0 :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x1) :: encodeScriptNum (pack17 x0) :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = let y0 := efSbox7 (efAddBase x0 rc0); let y1 := efSbox7 (efAddBase x1 rc1); let y2 := efSbox7 (efAddBase x2 rc2); let y3 := efSbox7 (efAddBase x3 rc3); let (o0, o1, o2, o3) := m4EF y0 y1 y2 y3; encodeScriptNum (pack17 o3) :: encodeScriptNum (pack17 o2) :: encodeScriptNum (pack17 o1) :: encodeScriptNum (pack17 o0) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight POSEIDON2_FULL_ROUND_4Ops _ tx idx fuel hfuel (by simp only [POSEIDON2_FULL_ROUND_4Ops, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize POSEIDON2_FULL_ROUND_4Ops.toArray = opsArr
  suffices hExec : ∃ ipEnd, execStraight POSEIDON2_FULL_ROUND_4Ops (mkSt opsArr 0 [] tx idx 0 (encodeScriptNum rc3 :: encodeScriptNum rc2 :: encodeScriptNum rc1 :: encodeScriptNum rc0 :: encodeScriptNum (pack17 x3) :: encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 x1) :: encodeScriptNum (pack17 x0) :: rest) []) =
      mkSt opsArr 0 [] tx idx ipEnd (let y0 := efSbox7 (efAddBase x0 rc0); let y1 := efSbox7 (efAddBase x1 rc1); let y2 := efSbox7 (efAddBase x2 rc2); let y3 := efSbox7 (efAddBase x3 rc3); let (o0, o1, o2, o3) := m4EF y0 y1 y2 y3; encodeScriptNum (pack17 o3) :: encodeScriptNum (pack17 o2) :: encodeScriptNum (pack17 o1) :: encodeScriptNum (pack17 o0) :: rest) [] by
    obtain ⟨ipEnd, hEq⟩ := hExec
    rw [hEq]; exact ⟨rfl, rfl, rfl⟩
  unfold POSEIDON2_FULL_ROUND_4Ops
  rw [exec_smallInt]
  rw [exec_roll (n := 7) (hrem := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 4) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add_base]
  rw [exec_pushInt]
  have hb_1 : (0 ≤ (x0.c0 + rc0) ∧ (x0.c0 + rc0) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x0.c1 ∧ x0.c1 < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x0.c2 ∧ x0.c2 < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_x0; omega
  obtain ⟨k3_0_pad, k3_0_d0, k3_0_d1, k3_0_d2⟩ := kronecker3_pad_int (x0.c0 + rc0) x0.c1 x0.c2 hb_1.1.1 hb_1.1.2 hb_1.2.1.1 hb_1.2.1.2 hb_1.2.2.1 hb_1.2.2.2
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
  let ef_2 : EF3 := ⟨((x0.c0 + rc0) % P), (x0.c1 % P), (x0.c2 % P)⟩
  have h_ef_2 : ef_2.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_2 : pack17 ⟨((x0.c0 + rc0) % P), (x0.c1 % P), (x0.c2 % P)⟩ = pack17 ef_2 := rfl
  rw [hdef_ef_2]
  rw [exec_dup]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_3_pad, kmul_3_lo, kmul_3_hi, kmul_3_b0, kmul_3_b1, kmul_3_b2⟩ := kronecker5_mul_ef ef_2 ef_2 h_ef_2 h_ef_2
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
  obtain ⟨k3_4_pad, k3_4_d0, k3_4_d1, k3_4_d2⟩ := kronecker3_pad_int ((ef_2.c0 * ef_2.c0) + 7 * (ef_2.c1 * ef_2.c2 + ef_2.c2 * ef_2.c1)) ((ef_2.c0 * ef_2.c1 + ef_2.c1 * ef_2.c0) + 7 * (ef_2.c2 * ef_2.c2)) (ef_2.c0 * ef_2.c2 + ef_2.c1 * ef_2.c1 + ef_2.c2 * ef_2.c0) kmul_3_b0.1 kmul_3_b0.2 kmul_3_b1.1 kmul_3_b1.2 kmul_3_b2.1 kmul_3_b2.2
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
  let ef_5 : EF3 := efMul ef_2 ef_2
  have h_ef_5 : ef_5.Canon := efMul_canon ef_2 ef_2
  have hdef_ef_5 : pack17 ⟨(((ef_2.c0 * ef_2.c0) + 7 * (ef_2.c1 * ef_2.c2 + ef_2.c2 * ef_2.c1)) % P), (((ef_2.c0 * ef_2.c1 + ef_2.c1 * ef_2.c0) + 7 * (ef_2.c2 * ef_2.c2)) % P), ((ef_2.c0 * ef_2.c2 + ef_2.c1 * ef_2.c1 + ef_2.c2 * ef_2.c0) % P)⟩ = pack17 ef_5 := rfl
  rw [hdef_ef_5]
  rw [exec_over]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_6_pad, kmul_6_lo, kmul_6_hi, kmul_6_b0, kmul_6_b1, kmul_6_b2⟩ := kronecker5_mul_ef ef_5 ef_2 h_ef_5 h_ef_2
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
  obtain ⟨k3_7_pad, k3_7_d0, k3_7_d1, k3_7_d2⟩ := kronecker3_pad_int ((ef_5.c0 * ef_2.c0) + 7 * (ef_5.c1 * ef_2.c2 + ef_5.c2 * ef_2.c1)) ((ef_5.c0 * ef_2.c1 + ef_5.c1 * ef_2.c0) + 7 * (ef_5.c2 * ef_2.c2)) (ef_5.c0 * ef_2.c2 + ef_5.c1 * ef_2.c1 + ef_5.c2 * ef_2.c0) kmul_6_b0.1 kmul_6_b0.2 kmul_6_b1.1 kmul_6_b1.2 kmul_6_b2.1 kmul_6_b2.2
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
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_7_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_6_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_7_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_6_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_8 : EF3 := efMul ef_5 ef_2
  have h_ef_8 : ef_8.Canon := efMul_canon ef_5 ef_2
  have hdef_ef_8 : pack17 ⟨(((ef_5.c0 * ef_2.c0) + 7 * (ef_5.c1 * ef_2.c2 + ef_5.c2 * ef_2.c1)) % P), (((ef_5.c0 * ef_2.c1 + ef_5.c1 * ef_2.c0) + 7 * (ef_5.c2 * ef_2.c2)) % P), ((ef_5.c0 * ef_2.c2 + ef_5.c1 * ef_2.c1 + ef_5.c2 * ef_2.c0) % P)⟩ = pack17 ef_8 := rfl
  rw [hdef_ef_8]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_9_pad, kmul_9_lo, kmul_9_hi, kmul_9_b0, kmul_9_b1, kmul_9_b2⟩ := kronecker5_mul_ef ef_8 ef_8 h_ef_8 h_ef_8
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
  obtain ⟨k3_10_pad, k3_10_d0, k3_10_d1, k3_10_d2⟩ := kronecker3_pad_int ((ef_8.c0 * ef_8.c0) + 7 * (ef_8.c1 * ef_8.c2 + ef_8.c2 * ef_8.c1)) ((ef_8.c0 * ef_8.c1 + ef_8.c1 * ef_8.c0) + 7 * (ef_8.c2 * ef_8.c2)) (ef_8.c0 * ef_8.c2 + ef_8.c1 * ef_8.c1 + ef_8.c2 * ef_8.c0) kmul_9_b0.1 kmul_9_b0.2 kmul_9_b1.1 kmul_9_b1.2 kmul_9_b2.1 kmul_9_b2.2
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
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_10_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_9_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_10_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_9_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_11 : EF3 := efMul ef_8 ef_8
  have h_ef_11 : ef_11.Canon := efMul_canon ef_8 ef_8
  have hdef_ef_11 : pack17 ⟨(((ef_8.c0 * ef_8.c0) + 7 * (ef_8.c1 * ef_8.c2 + ef_8.c2 * ef_8.c1)) % P), (((ef_8.c0 * ef_8.c1 + ef_8.c1 * ef_8.c0) + 7 * (ef_8.c2 * ef_8.c2)) % P), ((ef_8.c0 * ef_8.c2 + ef_8.c1 * ef_8.c1 + ef_8.c2 * ef_8.c0) % P)⟩ = pack17 ef_11 := rfl
  rw [hdef_ef_11]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_12_pad, kmul_12_lo, kmul_12_hi, kmul_12_b0, kmul_12_b1, kmul_12_b2⟩ := kronecker5_mul_ef ef_2 ef_11 h_ef_2 h_ef_11
  rw [exec_num2bin_ok (hpad := kmul_12_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_12_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_12_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_13_pad, k3_13_d0, k3_13_d1, k3_13_d2⟩ := kronecker3_pad_int ((ef_2.c0 * ef_11.c0) + 7 * (ef_2.c1 * ef_11.c2 + ef_2.c2 * ef_11.c1)) ((ef_2.c0 * ef_11.c1 + ef_2.c1 * ef_11.c0) + 7 * (ef_2.c2 * ef_11.c2)) (ef_2.c0 * ef_11.c2 + ef_2.c1 * ef_11.c1 + ef_2.c2 * ef_11.c0) kmul_12_b0.1 kmul_12_b0.2 kmul_12_b1.1 kmul_12_b1.2 kmul_12_b2.1 kmul_12_b2.2
  rw [exec_num2bin_ok (hpad := k3_13_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_13_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_12_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_13_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_12_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_13_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_12_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_14 : EF3 := efMul ef_2 ef_11
  have h_ef_14 : ef_14.Canon := efMul_canon ef_2 ef_11
  have hdef_ef_14 : pack17 ⟨(((ef_2.c0 * ef_11.c0) + 7 * (ef_2.c1 * ef_11.c2 + ef_2.c2 * ef_11.c1)) % P), (((ef_2.c0 * ef_11.c1 + ef_2.c1 * ef_11.c0) + 7 * (ef_2.c2 * ef_11.c2)) % P), ((ef_2.c0 * ef_11.c2 + ef_2.c1 * ef_11.c1 + ef_2.c2 * ef_11.c0) % P)⟩ = pack17 ef_14 := rfl
  rw [hdef_ef_14]
  rw [exec_toAlt]
  rw [exec_smallInt]
  rw [exec_roll (n := 5) (hrem := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add_base]
  rw [exec_pushInt]
  have hb_16 : (0 ≤ (x1.c0 + rc1) ∧ (x1.c0 + rc1) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x1.c1 ∧ x1.c1 < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x1.c2 ∧ x1.c2 < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_x1; omega
  obtain ⟨k3_15_pad, k3_15_d0, k3_15_d1, k3_15_d2⟩ := kronecker3_pad_int (x1.c0 + rc1) x1.c1 x1.c2 hb_16.1.1 hb_16.1.2 hb_16.2.1.1 hb_16.2.1.2 hb_16.2.2.1 hb_16.2.2.2
  rw [exec_num2bin_ok (hpad := k3_15_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_15_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_16.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_15_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_16.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_15_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_16.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_17 : EF3 := ⟨((x1.c0 + rc1) % P), (x1.c1 % P), (x1.c2 % P)⟩
  have h_ef_17 : ef_17.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_17 : pack17 ⟨((x1.c0 + rc1) % P), (x1.c1 % P), (x1.c2 % P)⟩ = pack17 ef_17 := rfl
  rw [hdef_ef_17]
  rw [exec_dup]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_18_pad, kmul_18_lo, kmul_18_hi, kmul_18_b0, kmul_18_b1, kmul_18_b2⟩ := kronecker5_mul_ef ef_17 ef_17 h_ef_17 h_ef_17
  rw [exec_num2bin_ok (hpad := kmul_18_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_18_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_18_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_19_pad, k3_19_d0, k3_19_d1, k3_19_d2⟩ := kronecker3_pad_int ((ef_17.c0 * ef_17.c0) + 7 * (ef_17.c1 * ef_17.c2 + ef_17.c2 * ef_17.c1)) ((ef_17.c0 * ef_17.c1 + ef_17.c1 * ef_17.c0) + 7 * (ef_17.c2 * ef_17.c2)) (ef_17.c0 * ef_17.c2 + ef_17.c1 * ef_17.c1 + ef_17.c2 * ef_17.c0) kmul_18_b0.1 kmul_18_b0.2 kmul_18_b1.1 kmul_18_b1.2 kmul_18_b2.1 kmul_18_b2.2
  rw [exec_num2bin_ok (hpad := k3_19_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_19_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_18_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_19_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_18_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_19_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_18_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_20 : EF3 := efMul ef_17 ef_17
  have h_ef_20 : ef_20.Canon := efMul_canon ef_17 ef_17
  have hdef_ef_20 : pack17 ⟨(((ef_17.c0 * ef_17.c0) + 7 * (ef_17.c1 * ef_17.c2 + ef_17.c2 * ef_17.c1)) % P), (((ef_17.c0 * ef_17.c1 + ef_17.c1 * ef_17.c0) + 7 * (ef_17.c2 * ef_17.c2)) % P), ((ef_17.c0 * ef_17.c2 + ef_17.c1 * ef_17.c1 + ef_17.c2 * ef_17.c0) % P)⟩ = pack17 ef_20 := rfl
  rw [hdef_ef_20]
  rw [exec_over]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_21_pad, kmul_21_lo, kmul_21_hi, kmul_21_b0, kmul_21_b1, kmul_21_b2⟩ := kronecker5_mul_ef ef_20 ef_17 h_ef_20 h_ef_17
  rw [exec_num2bin_ok (hpad := kmul_21_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_21_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_21_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_22_pad, k3_22_d0, k3_22_d1, k3_22_d2⟩ := kronecker3_pad_int ((ef_20.c0 * ef_17.c0) + 7 * (ef_20.c1 * ef_17.c2 + ef_20.c2 * ef_17.c1)) ((ef_20.c0 * ef_17.c1 + ef_20.c1 * ef_17.c0) + 7 * (ef_20.c2 * ef_17.c2)) (ef_20.c0 * ef_17.c2 + ef_20.c1 * ef_17.c1 + ef_20.c2 * ef_17.c0) kmul_21_b0.1 kmul_21_b0.2 kmul_21_b1.1 kmul_21_b1.2 kmul_21_b2.1 kmul_21_b2.2
  rw [exec_num2bin_ok (hpad := k3_22_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_22_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_21_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_22_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_21_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_22_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_21_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_23 : EF3 := efMul ef_20 ef_17
  have h_ef_23 : ef_23.Canon := efMul_canon ef_20 ef_17
  have hdef_ef_23 : pack17 ⟨(((ef_20.c0 * ef_17.c0) + 7 * (ef_20.c1 * ef_17.c2 + ef_20.c2 * ef_17.c1)) % P), (((ef_20.c0 * ef_17.c1 + ef_20.c1 * ef_17.c0) + 7 * (ef_20.c2 * ef_17.c2)) % P), ((ef_20.c0 * ef_17.c2 + ef_20.c1 * ef_17.c1 + ef_20.c2 * ef_17.c0) % P)⟩ = pack17 ef_23 := rfl
  rw [hdef_ef_23]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_24_pad, kmul_24_lo, kmul_24_hi, kmul_24_b0, kmul_24_b1, kmul_24_b2⟩ := kronecker5_mul_ef ef_23 ef_23 h_ef_23 h_ef_23
  rw [exec_num2bin_ok (hpad := kmul_24_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_24_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_24_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_25_pad, k3_25_d0, k3_25_d1, k3_25_d2⟩ := kronecker3_pad_int ((ef_23.c0 * ef_23.c0) + 7 * (ef_23.c1 * ef_23.c2 + ef_23.c2 * ef_23.c1)) ((ef_23.c0 * ef_23.c1 + ef_23.c1 * ef_23.c0) + 7 * (ef_23.c2 * ef_23.c2)) (ef_23.c0 * ef_23.c2 + ef_23.c1 * ef_23.c1 + ef_23.c2 * ef_23.c0) kmul_24_b0.1 kmul_24_b0.2 kmul_24_b1.1 kmul_24_b1.2 kmul_24_b2.1 kmul_24_b2.2
  rw [exec_num2bin_ok (hpad := k3_25_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_25_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_24_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_25_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_24_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_25_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_24_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_26 : EF3 := efMul ef_23 ef_23
  have h_ef_26 : ef_26.Canon := efMul_canon ef_23 ef_23
  have hdef_ef_26 : pack17 ⟨(((ef_23.c0 * ef_23.c0) + 7 * (ef_23.c1 * ef_23.c2 + ef_23.c2 * ef_23.c1)) % P), (((ef_23.c0 * ef_23.c1 + ef_23.c1 * ef_23.c0) + 7 * (ef_23.c2 * ef_23.c2)) % P), ((ef_23.c0 * ef_23.c2 + ef_23.c1 * ef_23.c1 + ef_23.c2 * ef_23.c0) % P)⟩ = pack17 ef_26 := rfl
  rw [hdef_ef_26]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_27_pad, kmul_27_lo, kmul_27_hi, kmul_27_b0, kmul_27_b1, kmul_27_b2⟩ := kronecker5_mul_ef ef_17 ef_26 h_ef_17 h_ef_26
  rw [exec_num2bin_ok (hpad := kmul_27_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_27_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_27_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_28_pad, k3_28_d0, k3_28_d1, k3_28_d2⟩ := kronecker3_pad_int ((ef_17.c0 * ef_26.c0) + 7 * (ef_17.c1 * ef_26.c2 + ef_17.c2 * ef_26.c1)) ((ef_17.c0 * ef_26.c1 + ef_17.c1 * ef_26.c0) + 7 * (ef_17.c2 * ef_26.c2)) (ef_17.c0 * ef_26.c2 + ef_17.c1 * ef_26.c1 + ef_17.c2 * ef_26.c0) kmul_27_b0.1 kmul_27_b0.2 kmul_27_b1.1 kmul_27_b1.2 kmul_27_b2.1 kmul_27_b2.2
  rw [exec_num2bin_ok (hpad := k3_28_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_28_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_27_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_28_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_27_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_28_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_27_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_29 : EF3 := efMul ef_17 ef_26
  have h_ef_29 : ef_29.Canon := efMul_canon ef_17 ef_26
  have hdef_ef_29 : pack17 ⟨(((ef_17.c0 * ef_26.c0) + 7 * (ef_17.c1 * ef_26.c2 + ef_17.c2 * ef_26.c1)) % P), (((ef_17.c0 * ef_26.c1 + ef_17.c1 * ef_26.c0) + 7 * (ef_17.c2 * ef_26.c2)) % P), ((ef_17.c0 * ef_26.c2 + ef_17.c1 * ef_26.c1 + ef_17.c2 * ef_26.c0) % P)⟩ = pack17 ef_29 := rfl
  rw [hdef_ef_29]
  rw [exec_smallInt]
  rw [exec_roll (n := 4) (hrem := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add_base]
  rw [exec_pushInt]
  have hb_31 : (0 ≤ (x2.c0 + rc2) ∧ (x2.c0 + rc2) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x2.c1 ∧ x2.c1 < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x2.c2 ∧ x2.c2 < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_x2; omega
  obtain ⟨k3_30_pad, k3_30_d0, k3_30_d1, k3_30_d2⟩ := kronecker3_pad_int (x2.c0 + rc2) x2.c1 x2.c2 hb_31.1.1 hb_31.1.2 hb_31.2.1.1 hb_31.2.1.2 hb_31.2.2.1 hb_31.2.2.2
  rw [exec_num2bin_ok (hpad := k3_30_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_30_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_31.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_30_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_31.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_30_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_31.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_32 : EF3 := ⟨((x2.c0 + rc2) % P), (x2.c1 % P), (x2.c2 % P)⟩
  have h_ef_32 : ef_32.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_32 : pack17 ⟨((x2.c0 + rc2) % P), (x2.c1 % P), (x2.c2 % P)⟩ = pack17 ef_32 := rfl
  rw [hdef_ef_32]
  rw [exec_dup]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_33_pad, kmul_33_lo, kmul_33_hi, kmul_33_b0, kmul_33_b1, kmul_33_b2⟩ := kronecker5_mul_ef ef_32 ef_32 h_ef_32 h_ef_32
  rw [exec_num2bin_ok (hpad := kmul_33_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_33_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_33_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_34_pad, k3_34_d0, k3_34_d1, k3_34_d2⟩ := kronecker3_pad_int ((ef_32.c0 * ef_32.c0) + 7 * (ef_32.c1 * ef_32.c2 + ef_32.c2 * ef_32.c1)) ((ef_32.c0 * ef_32.c1 + ef_32.c1 * ef_32.c0) + 7 * (ef_32.c2 * ef_32.c2)) (ef_32.c0 * ef_32.c2 + ef_32.c1 * ef_32.c1 + ef_32.c2 * ef_32.c0) kmul_33_b0.1 kmul_33_b0.2 kmul_33_b1.1 kmul_33_b1.2 kmul_33_b2.1 kmul_33_b2.2
  rw [exec_num2bin_ok (hpad := k3_34_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_34_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_33_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_34_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_33_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_34_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_33_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_35 : EF3 := efMul ef_32 ef_32
  have h_ef_35 : ef_35.Canon := efMul_canon ef_32 ef_32
  have hdef_ef_35 : pack17 ⟨(((ef_32.c0 * ef_32.c0) + 7 * (ef_32.c1 * ef_32.c2 + ef_32.c2 * ef_32.c1)) % P), (((ef_32.c0 * ef_32.c1 + ef_32.c1 * ef_32.c0) + 7 * (ef_32.c2 * ef_32.c2)) % P), ((ef_32.c0 * ef_32.c2 + ef_32.c1 * ef_32.c1 + ef_32.c2 * ef_32.c0) % P)⟩ = pack17 ef_35 := rfl
  rw [hdef_ef_35]
  rw [exec_over]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_36_pad, kmul_36_lo, kmul_36_hi, kmul_36_b0, kmul_36_b1, kmul_36_b2⟩ := kronecker5_mul_ef ef_35 ef_32 h_ef_35 h_ef_32
  rw [exec_num2bin_ok (hpad := kmul_36_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_36_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_36_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_37_pad, k3_37_d0, k3_37_d1, k3_37_d2⟩ := kronecker3_pad_int ((ef_35.c0 * ef_32.c0) + 7 * (ef_35.c1 * ef_32.c2 + ef_35.c2 * ef_32.c1)) ((ef_35.c0 * ef_32.c1 + ef_35.c1 * ef_32.c0) + 7 * (ef_35.c2 * ef_32.c2)) (ef_35.c0 * ef_32.c2 + ef_35.c1 * ef_32.c1 + ef_35.c2 * ef_32.c0) kmul_36_b0.1 kmul_36_b0.2 kmul_36_b1.1 kmul_36_b1.2 kmul_36_b2.1 kmul_36_b2.2
  rw [exec_num2bin_ok (hpad := k3_37_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_37_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_36_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_37_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_36_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_37_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_36_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_38 : EF3 := efMul ef_35 ef_32
  have h_ef_38 : ef_38.Canon := efMul_canon ef_35 ef_32
  have hdef_ef_38 : pack17 ⟨(((ef_35.c0 * ef_32.c0) + 7 * (ef_35.c1 * ef_32.c2 + ef_35.c2 * ef_32.c1)) % P), (((ef_35.c0 * ef_32.c1 + ef_35.c1 * ef_32.c0) + 7 * (ef_35.c2 * ef_32.c2)) % P), ((ef_35.c0 * ef_32.c2 + ef_35.c1 * ef_32.c1 + ef_35.c2 * ef_32.c0) % P)⟩ = pack17 ef_38 := rfl
  rw [hdef_ef_38]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_39_pad, kmul_39_lo, kmul_39_hi, kmul_39_b0, kmul_39_b1, kmul_39_b2⟩ := kronecker5_mul_ef ef_38 ef_38 h_ef_38 h_ef_38
  rw [exec_num2bin_ok (hpad := kmul_39_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_39_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_39_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_40_pad, k3_40_d0, k3_40_d1, k3_40_d2⟩ := kronecker3_pad_int ((ef_38.c0 * ef_38.c0) + 7 * (ef_38.c1 * ef_38.c2 + ef_38.c2 * ef_38.c1)) ((ef_38.c0 * ef_38.c1 + ef_38.c1 * ef_38.c0) + 7 * (ef_38.c2 * ef_38.c2)) (ef_38.c0 * ef_38.c2 + ef_38.c1 * ef_38.c1 + ef_38.c2 * ef_38.c0) kmul_39_b0.1 kmul_39_b0.2 kmul_39_b1.1 kmul_39_b1.2 kmul_39_b2.1 kmul_39_b2.2
  rw [exec_num2bin_ok (hpad := k3_40_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_40_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_39_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_40_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_39_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_40_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_39_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_41 : EF3 := efMul ef_38 ef_38
  have h_ef_41 : ef_41.Canon := efMul_canon ef_38 ef_38
  have hdef_ef_41 : pack17 ⟨(((ef_38.c0 * ef_38.c0) + 7 * (ef_38.c1 * ef_38.c2 + ef_38.c2 * ef_38.c1)) % P), (((ef_38.c0 * ef_38.c1 + ef_38.c1 * ef_38.c0) + 7 * (ef_38.c2 * ef_38.c2)) % P), ((ef_38.c0 * ef_38.c2 + ef_38.c1 * ef_38.c1 + ef_38.c2 * ef_38.c0) % P)⟩ = pack17 ef_41 := rfl
  rw [hdef_ef_41]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_42_pad, kmul_42_lo, kmul_42_hi, kmul_42_b0, kmul_42_b1, kmul_42_b2⟩ := kronecker5_mul_ef ef_32 ef_41 h_ef_32 h_ef_41
  rw [exec_num2bin_ok (hpad := kmul_42_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_42_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_42_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_43_pad, k3_43_d0, k3_43_d1, k3_43_d2⟩ := kronecker3_pad_int ((ef_32.c0 * ef_41.c0) + 7 * (ef_32.c1 * ef_41.c2 + ef_32.c2 * ef_41.c1)) ((ef_32.c0 * ef_41.c1 + ef_32.c1 * ef_41.c0) + 7 * (ef_32.c2 * ef_41.c2)) (ef_32.c0 * ef_41.c2 + ef_32.c1 * ef_41.c1 + ef_32.c2 * ef_41.c0) kmul_42_b0.1 kmul_42_b0.2 kmul_42_b1.1 kmul_42_b1.2 kmul_42_b2.1 kmul_42_b2.2
  rw [exec_num2bin_ok (hpad := k3_43_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_43_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_42_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_43_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_42_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_43_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_42_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_44 : EF3 := efMul ef_32 ef_41
  have h_ef_44 : ef_44.Canon := efMul_canon ef_32 ef_41
  have hdef_ef_44 : pack17 ⟨(((ef_32.c0 * ef_41.c0) + 7 * (ef_32.c1 * ef_41.c2 + ef_32.c2 * ef_41.c1)) % P), (((ef_32.c0 * ef_41.c1 + ef_32.c1 * ef_41.c0) + 7 * (ef_32.c2 * ef_41.c2)) % P), ((ef_32.c0 * ef_41.c2 + ef_32.c1 * ef_41.c1 + ef_32.c2 * ef_41.c0) % P)⟩ = pack17 ef_44 := rfl
  rw [hdef_ef_44]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add_base]
  rw [exec_pushInt]
  have hb_46 : (0 ≤ (x3.c0 + rc3) ∧ (x3.c0 + rc3) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x3.c1 ∧ x3.c1 < Int.ofNat (2 ^ 135)) ∧ (0 ≤ x3.c2 ∧ x3.c2 < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_x3; omega
  obtain ⟨k3_45_pad, k3_45_d0, k3_45_d1, k3_45_d2⟩ := kronecker3_pad_int (x3.c0 + rc3) x3.c1 x3.c2 hb_46.1.1 hb_46.1.2 hb_46.2.1.1 hb_46.2.1.2 hb_46.2.2.1 hb_46.2.2.2
  rw [exec_num2bin_ok (hpad := k3_45_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_45_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_46.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_45_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_46.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_45_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_46.1.1]
  rw [exec_add]
  rw [pack17_repack_comm1]
  let ef_47 : EF3 := ⟨((x3.c0 + rc3) % P), (x3.c1 % P), (x3.c2 % P)⟩
  have h_ef_47 : ef_47.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_47 : pack17 ⟨((x3.c0 + rc3) % P), (x3.c1 % P), (x3.c2 % P)⟩ = pack17 ef_47 := rfl
  rw [hdef_ef_47]
  rw [exec_dup]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_48_pad, kmul_48_lo, kmul_48_hi, kmul_48_b0, kmul_48_b1, kmul_48_b2⟩ := kronecker5_mul_ef ef_47 ef_47 h_ef_47 h_ef_47
  rw [exec_num2bin_ok (hpad := kmul_48_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_48_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_48_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_49_pad, k3_49_d0, k3_49_d1, k3_49_d2⟩ := kronecker3_pad_int ((ef_47.c0 * ef_47.c0) + 7 * (ef_47.c1 * ef_47.c2 + ef_47.c2 * ef_47.c1)) ((ef_47.c0 * ef_47.c1 + ef_47.c1 * ef_47.c0) + 7 * (ef_47.c2 * ef_47.c2)) (ef_47.c0 * ef_47.c2 + ef_47.c1 * ef_47.c1 + ef_47.c2 * ef_47.c0) kmul_48_b0.1 kmul_48_b0.2 kmul_48_b1.1 kmul_48_b1.2 kmul_48_b2.1 kmul_48_b2.2
  rw [exec_num2bin_ok (hpad := k3_49_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_49_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_48_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_49_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_48_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_49_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_48_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_50 : EF3 := efMul ef_47 ef_47
  have h_ef_50 : ef_50.Canon := efMul_canon ef_47 ef_47
  have hdef_ef_50 : pack17 ⟨(((ef_47.c0 * ef_47.c0) + 7 * (ef_47.c1 * ef_47.c2 + ef_47.c2 * ef_47.c1)) % P), (((ef_47.c0 * ef_47.c1 + ef_47.c1 * ef_47.c0) + 7 * (ef_47.c2 * ef_47.c2)) % P), ((ef_47.c0 * ef_47.c2 + ef_47.c1 * ef_47.c1 + ef_47.c2 * ef_47.c0) % P)⟩ = pack17 ef_50 := rfl
  rw [hdef_ef_50]
  rw [exec_over]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_51_pad, kmul_51_lo, kmul_51_hi, kmul_51_b0, kmul_51_b1, kmul_51_b2⟩ := kronecker5_mul_ef ef_50 ef_47 h_ef_50 h_ef_47
  rw [exec_num2bin_ok (hpad := kmul_51_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_51_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_51_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_52_pad, k3_52_d0, k3_52_d1, k3_52_d2⟩ := kronecker3_pad_int ((ef_50.c0 * ef_47.c0) + 7 * (ef_50.c1 * ef_47.c2 + ef_50.c2 * ef_47.c1)) ((ef_50.c0 * ef_47.c1 + ef_50.c1 * ef_47.c0) + 7 * (ef_50.c2 * ef_47.c2)) (ef_50.c0 * ef_47.c2 + ef_50.c1 * ef_47.c1 + ef_50.c2 * ef_47.c0) kmul_51_b0.1 kmul_51_b0.2 kmul_51_b1.1 kmul_51_b1.2 kmul_51_b2.1 kmul_51_b2.2
  rw [exec_num2bin_ok (hpad := k3_52_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_52_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_51_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_52_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_51_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_52_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_51_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_53 : EF3 := efMul ef_50 ef_47
  have h_ef_53 : ef_53.Canon := efMul_canon ef_50 ef_47
  have hdef_ef_53 : pack17 ⟨(((ef_50.c0 * ef_47.c0) + 7 * (ef_50.c1 * ef_47.c2 + ef_50.c2 * ef_47.c1)) % P), (((ef_50.c0 * ef_47.c1 + ef_50.c1 * ef_47.c0) + 7 * (ef_50.c2 * ef_47.c2)) % P), ((ef_50.c0 * ef_47.c2 + ef_50.c1 * ef_47.c1 + ef_50.c2 * ef_47.c0) % P)⟩ = pack17 ef_53 := rfl
  rw [hdef_ef_53]
  rw [exec_dup]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_54_pad, kmul_54_lo, kmul_54_hi, kmul_54_b0, kmul_54_b1, kmul_54_b2⟩ := kronecker5_mul_ef ef_53 ef_53 h_ef_53 h_ef_53
  rw [exec_num2bin_ok (hpad := kmul_54_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_54_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_54_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_55_pad, k3_55_d0, k3_55_d1, k3_55_d2⟩ := kronecker3_pad_int ((ef_53.c0 * ef_53.c0) + 7 * (ef_53.c1 * ef_53.c2 + ef_53.c2 * ef_53.c1)) ((ef_53.c0 * ef_53.c1 + ef_53.c1 * ef_53.c0) + 7 * (ef_53.c2 * ef_53.c2)) (ef_53.c0 * ef_53.c2 + ef_53.c1 * ef_53.c1 + ef_53.c2 * ef_53.c0) kmul_54_b0.1 kmul_54_b0.2 kmul_54_b1.1 kmul_54_b1.2 kmul_54_b2.1 kmul_54_b2.2
  rw [exec_num2bin_ok (hpad := k3_55_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_55_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_54_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_55_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_54_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_55_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_54_b0.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_56 : EF3 := efMul ef_53 ef_53
  have h_ef_56 : ef_56.Canon := efMul_canon ef_53 ef_53
  have hdef_ef_56 : pack17 ⟨(((ef_53.c0 * ef_53.c0) + 7 * (ef_53.c1 * ef_53.c2 + ef_53.c2 * ef_53.c1)) % P), (((ef_53.c0 * ef_53.c1 + ef_53.c1 * ef_53.c0) + 7 * (ef_53.c2 * ef_53.c2)) % P), ((ef_53.c0 * ef_53.c2 + ef_53.c1 * ef_53.c1 + ef_53.c2 * ef_53.c0) % P)⟩ = pack17 ef_56 := rfl
  rw [hdef_ef_56]
  rw [exec_mul]
  rw [exec_pushInt]
  obtain ⟨kmul_57_pad, kmul_57_lo, kmul_57_hi, kmul_57_b0, kmul_57_b1, kmul_57_b2⟩ := kronecker5_mul_ef ef_47 ef_56 h_ef_47 h_ef_56
  rw [exec_num2bin_ok (hpad := kmul_57_pad)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 51 _)]
  rw [exec_bin2num]
  rw [kmul_57_hi]
  rw [exec_smallInt]
  rw [exec_mul]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [kmul_57_lo]
  rw [exec_add]
  rw [kronecker_fold7_comm]
  rw [exec_pushInt]
  obtain ⟨k3_58_pad, k3_58_d0, k3_58_d1, k3_58_d2⟩ := kronecker3_pad_int ((ef_47.c0 * ef_56.c0) + 7 * (ef_47.c1 * ef_56.c2 + ef_47.c2 * ef_56.c1)) ((ef_47.c0 * ef_56.c1 + ef_47.c1 * ef_56.c0) + 7 * (ef_47.c2 * ef_56.c2)) (ef_47.c0 * ef_56.c2 + ef_47.c1 * ef_56.c1 + ef_47.c2 * ef_56.c0) kmul_57_b0.1 kmul_57_b0.2 kmul_57_b1.1 kmul_57_b1.2 kmul_57_b2.1 kmul_57_b2.2
  rw [exec_num2bin_ok (hpad := k3_58_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_58_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_57_b2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_58_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_57_b1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_swap]
  rw [exec_bin2num]
  rw [k3_58_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ kmul_57_b0.1]
  rw [exec_add]
  rw [pack17_repack_comm1]
  let ef_59 : EF3 := efMul ef_47 ef_56
  have h_ef_59 : ef_59.Canon := efMul_canon ef_47 ef_56
  have hdef_ef_59 : pack17 ⟨(((ef_47.c0 * ef_56.c0) + 7 * (ef_47.c1 * ef_56.c2 + ef_47.c2 * ef_56.c1)) % P), (((ef_47.c0 * ef_56.c1 + ef_47.c1 * ef_56.c0) + 7 * (ef_47.c2 * ef_56.c2)) % P), ((ef_47.c0 * ef_56.c2 + ef_47.c1 * ef_56.c1 + ef_47.c2 * ef_56.c0) % P)⟩ = pack17 ef_59 := rfl
  rw [hdef_ef_59]
  rw [exec_fromAlt]
  rw [exec_dup]
  rw [exec_smallInt]
  rw [exec_pick (n := 4) (hget := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_smallInt]
  rw [exec_pick (n := 3) (hget := rfl)]
  rw [exec_smallInt]
  rw [exec_pick (n := 3) (hget := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_dup]
  rw [exec_smallInt]
  rw [exec_pick (n := 2) (hget := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_toAlt]
  rw [exec_smallInt]
  rw [exec_pick (n := 4) (hget := rfl)]
  rw [exec_dup]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_61 : (0 ≤ ((ef_29.c0 + ef_29.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_14.c0)) ∧ ((ef_29.c0 + ef_29.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_14.c0)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_29.c1 + ef_29.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_14.c1)) ∧ ((ef_29.c1 + ef_29.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_14.c1)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_29.c2 + ef_29.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_14.c2)) ∧ ((ef_29.c2 + ef_29.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_14.c2)) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_ef_29 h_ef_14 h_ef_44 h_ef_59; omega
  obtain ⟨k3_60_pad, k3_60_d0, k3_60_d1, k3_60_d2⟩ := kronecker3_pad_int ((ef_29.c0 + ef_29.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_14.c0)) ((ef_29.c1 + ef_29.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_14.c1)) ((ef_29.c2 + ef_29.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_14.c2)) hb_61.1.1 hb_61.1.2 hb_61.2.1.1 hb_61.2.1.2 hb_61.2.2.1 hb_61.2.2.2
  rw [exec_num2bin_ok (hpad := k3_60_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_60_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_61.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_60_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_61.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_60_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_61.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_62 : EF3 := ⟨(((ef_29.c0 + ef_29.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_14.c0)) % P), (((ef_29.c1 + ef_29.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_14.c1)) % P), (((ef_29.c2 + ef_29.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_14.c2)) % P)⟩
  have h_ef_62 : ef_62.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_62 : pack17 ⟨(((ef_29.c0 + ef_29.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_14.c0)) % P), (((ef_29.c1 + ef_29.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_14.c1)) % P), (((ef_29.c2 + ef_29.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_14.c2)) % P)⟩ = pack17 ef_62 := rfl
  rw [hdef_ef_62]
  rw [exec_over]
  rw [exec_smallInt]
  rw [exec_roll (n := 6) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_toAlt]
  rw [exec_smallInt]
  rw [exec_pick (n := 4) (hget := rfl)]
  rw [exec_dup]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_64 : (0 ≤ ((ef_44.c0 + ef_44.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_29.c0)) ∧ ((ef_44.c0 + ef_44.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_29.c0)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_44.c1 + ef_44.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_29.c1)) ∧ ((ef_44.c1 + ef_44.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_29.c1)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_44.c2 + ef_44.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_29.c2)) ∧ ((ef_44.c2 + ef_44.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_29.c2)) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_ef_44 h_ef_14 h_ef_29 h_ef_59; omega
  obtain ⟨k3_63_pad, k3_63_d0, k3_63_d1, k3_63_d2⟩ := kronecker3_pad_int ((ef_44.c0 + ef_44.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_29.c0)) ((ef_44.c1 + ef_44.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_29.c1)) ((ef_44.c2 + ef_44.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_29.c2)) hb_64.1.1 hb_64.1.2 hb_64.2.1.1 hb_64.2.1.2 hb_64.2.2.1 hb_64.2.2.2
  rw [exec_num2bin_ok (hpad := k3_63_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_63_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_64.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_63_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_64.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_63_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_64.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_65 : EF3 := ⟨(((ef_44.c0 + ef_44.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_29.c0)) % P), (((ef_44.c1 + ef_44.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_29.c1)) % P), (((ef_44.c2 + ef_44.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_29.c2)) % P)⟩
  have h_ef_65 : ef_65.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_65 : pack17 ⟨(((ef_44.c0 + ef_44.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_29.c0)) % P), (((ef_44.c1 + ef_44.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_29.c1)) % P), (((ef_44.c2 + ef_44.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_29.c2)) % P)⟩ = pack17 ef_65 := rfl
  rw [hdef_ef_65]
  rw [exec_smallInt]
  rw [exec_pick (n := 2) (hget := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 6) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_toAlt]
  rw [exec_smallInt]
  rw [exec_pick (n := 4) (hget := rfl)]
  rw [exec_dup]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_67 : (0 ≤ ((ef_59.c0 + ef_59.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_44.c0)) ∧ ((ef_59.c0 + ef_59.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_44.c0)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_59.c1 + ef_59.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_44.c1)) ∧ ((ef_59.c1 + ef_59.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_44.c1)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_59.c2 + ef_59.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_44.c2)) ∧ ((ef_59.c2 + ef_59.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_44.c2)) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_ef_59 h_ef_14 h_ef_29 h_ef_44; omega
  obtain ⟨k3_66_pad, k3_66_d0, k3_66_d1, k3_66_d2⟩ := kronecker3_pad_int ((ef_59.c0 + ef_59.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_44.c0)) ((ef_59.c1 + ef_59.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_44.c1)) ((ef_59.c2 + ef_59.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_44.c2)) hb_67.1.1 hb_67.1.2 hb_67.2.1.1 hb_67.2.1.2 hb_67.2.2.1 hb_67.2.2.2
  rw [exec_num2bin_ok (hpad := k3_66_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_66_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_67.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_66_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_67.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_66_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_67.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_68 : EF3 := ⟨(((ef_59.c0 + ef_59.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_44.c0)) % P), (((ef_59.c1 + ef_59.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_44.c1)) % P), (((ef_59.c2 + ef_59.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_44.c2)) % P)⟩
  have h_ef_68 : ef_68.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_68 : pack17 ⟨(((ef_59.c0 + ef_59.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_44.c0)) % P), (((ef_59.c1 + ef_59.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_44.c1)) % P), (((ef_59.c2 + ef_59.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_44.c2)) % P)⟩ = pack17 ef_68 := rfl
  rw [hdef_ef_68]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_smallInt]
  rw [exec_roll (n := 5) (hrem := rfl)]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_toAlt]
  rw [exec_smallInt]
  rw [exec_roll (n := 3) (hrem := rfl)]
  rw [exec_dup]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_add]
  rw [exec_pushInt]
  have hb_70 : (0 ≤ ((ef_14.c0 + ef_14.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_59.c0)) ∧ ((ef_14.c0 + ef_14.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_59.c0)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_14.c1 + ef_14.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_59.c1)) ∧ ((ef_14.c1 + ef_14.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_59.c1)) < Int.ofNat (2 ^ 135)) ∧ (0 ≤ ((ef_14.c2 + ef_14.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_59.c2)) ∧ ((ef_14.c2 + ef_14.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_59.c2)) < Int.ofNat (2 ^ 135)) := by
    have hP135 : 100 * P < Int.ofNat (2 ^ 135) := by decide
    unfold EF3.Canon at h_ef_14 h_ef_29 h_ef_44 h_ef_59; omega
  obtain ⟨k3_69_pad, k3_69_d0, k3_69_d1, k3_69_d2⟩ := kronecker3_pad_int ((ef_14.c0 + ef_14.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_59.c0)) ((ef_14.c1 + ef_14.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_59.c1)) ((ef_14.c2 + ef_14.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_59.c2)) hb_70.1.1 hb_70.1.2 hb_70.2.1.1 hb_70.2.1.2 hb_70.2.2.1 hb_70.2.2.2
  rw [exec_num2bin_ok (hpad := k3_69_pad)]
  rw [exec_pushInt]
  rw [List.append_assoc, exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_pushInt]
  rw [exec_split_append (hk := encodeNatFixed_length 17 _)]
  rw [exec_bin2num]
  rw [k3_69_d2]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_70.2.2.1]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_69_d1]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_70.2.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [exec_pushInt]
  rw [exec_lshiftnum]
  rw [exec_toAlt]
  rw [exec_bin2num]
  rw [k3_69_d0]
  rw [exec_pushInt]
  rw [exec_mod (hb := P_ne_zero)]
  rw [tmod_P_eq _ hb_70.1.1]
  rw [exec_fromAlt]
  rw [exec_add]
  rw [pack17_repack_comm12]
  let ef_71 : EF3 := ⟨(((ef_14.c0 + ef_14.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_59.c0)) % P), (((ef_14.c1 + ef_14.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_59.c1)) % P), (((ef_14.c2 + ef_14.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_59.c2)) % P)⟩
  have h_ef_71 : ef_71.Canon := by
    exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩, ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩
  have hdef_ef_71 : pack17 ⟨(((ef_14.c0 + ef_14.c0) + (((ef_14.c0 + ef_29.c0) + (ef_44.c0 + ef_59.c0)) + ef_59.c0)) % P), (((ef_14.c1 + ef_14.c1) + (((ef_14.c1 + ef_29.c1) + (ef_44.c1 + ef_59.c1)) + ef_59.c1)) % P), (((ef_14.c2 + ef_14.c2) + (((ef_14.c2 + ef_29.c2) + (ef_44.c2 + ef_59.c2)) + ef_59.c2)) % P)⟩ = pack17 ef_71 := rfl
  rw [hdef_ef_71]
  rw [exec_nil]
  apply Exists.intro
  refine congrArg (fun s => mkSt opsArr 0 [] tx idx _ s []) ?_
  have hy0 : ef_14 = efSbox7 (efAddBase x0 rc0) := by dsimp only [ef_14, ef_11, ef_8, ef_5, ef_2, efSbox7, efAddBase]; exact efMul_comm _ _
  have hy1 : ef_29 = efSbox7 (efAddBase x1 rc1) := by dsimp only [ef_29, ef_26, ef_23, ef_20, ef_17, efSbox7, efAddBase]; exact efMul_comm _ _
  have hy2 : ef_44 = efSbox7 (efAddBase x2 rc2) := by dsimp only [ef_44, ef_41, ef_38, ef_35, ef_32, efSbox7, efAddBase]; exact efMul_comm _ _
  have hy3 : ef_59 = efSbox7 (efAddBase x3 rc3) := by dsimp only [ef_59, ef_56, ef_53, ef_50, ef_47, efSbox7, efAddBase]; exact efMul_comm _ _
  dsimp only [m4EF]
  have ho0 : ef_62 = ⟨(2 * ef_14.c0 + 3 * ef_29.c0 + ef_44.c0 + ef_59.c0) % P, (2 * ef_14.c1 + 3 * ef_29.c1 + ef_44.c1 + ef_59.c1) % P, (2 * ef_14.c2 + 3 * ef_29.c2 + ef_44.c2 + ef_59.c2) % P⟩ := by dsimp only [ef_62]; congr 1 <;> congr 1 <;> omega
  have ho1 : ef_65 = ⟨(ef_14.c0 + 2 * ef_29.c0 + 3 * ef_44.c0 + ef_59.c0) % P, (ef_14.c1 + 2 * ef_29.c1 + 3 * ef_44.c1 + ef_59.c1) % P, (ef_14.c2 + 2 * ef_29.c2 + 3 * ef_44.c2 + ef_59.c2) % P⟩ := by dsimp only [ef_65]; congr 1 <;> congr 1 <;> omega
  have ho2 : ef_68 = ⟨(ef_14.c0 + ef_29.c0 + 2 * ef_44.c0 + 3 * ef_59.c0) % P, (ef_14.c1 + ef_29.c1 + 2 * ef_44.c1 + 3 * ef_59.c1) % P, (ef_14.c2 + ef_29.c2 + 2 * ef_44.c2 + 3 * ef_59.c2) % P⟩ := by dsimp only [ef_68]; congr 1 <;> congr 1 <;> omega
  have ho3 : ef_71 = ⟨(3 * ef_14.c0 + ef_29.c0 + ef_44.c0 + 2 * ef_59.c0) % P, (3 * ef_14.c1 + ef_29.c1 + ef_44.c1 + 2 * ef_59.c1) % P, (3 * ef_14.c2 + ef_29.c2 + ef_44.c2 + 2 * ef_59.c2) % P⟩ := by dsimp only [ef_71]; congr 1 <;> congr 1 <;> omega
  rw [ho0, ho1, ho2, ho3, hy0, hy1, hy2, hy3]

#print axioms POSEIDON2_FULL_ROUND_4_correct

end CashIR_Cert_POSEIDON2_FULL_ROUND_4
