import CashIRPrelude

/-!
# Auto-Generated CashIR Lean 4 Proof Certificate: `UNP_EF`

Generated automatically by `CashIR/src/emit-lean.mjs`.
- Source IR: `UNP_EF` (b24: Bytes24) -> (Goldilocks3)
- Compiled bytecode: 36 B (24 CashVM opcodes, 1 eliminated by peephole)
- Target formalization: `zk-verifier-bench/formal/cashvm/CashVM/` (`CashVM.evalOps`)
- Guarantees: **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**
-/

namespace CashIR_Cert_UNP_EF

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashIR

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact CashIR-compiled opcode list for `UNP_EF` (24 opcodes, 36 B). -/
def UNP_EFOps : List Opcode := [
  .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opRot, pushBytesOp zeroByte,
  .opCat, .opBin2Num, .opRot, pushBytesOp zeroByte, .opCat, .opBin2Num,
  .opRot, pushBytesOp zeroByte, .opCat, .opBin2Num, .op2Dup, .opMax,
  .opSmallInt 3, .opPick, .opMax, pushIntOp P, .opLessThan, .opVerify
]

/-- Automatically certified correctness theorem for `UNP_EF` over `CashVM.evalOps`. -/
theorem UNP_EF_correct
    (b24 : ByteArray)
    (h_b24_sz : b24.size = 24)
    (h_b24_c0 : Int.ofNat (decodeNatLE (b24.extract 0 8).data.toList) < P)
    (h_b24_c1 : Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList) < P)
    (h_b24_c2 : Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList) < P)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let st := evalOps UNP_EFOps.toArray (b24 :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList)) :: encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList)) :: encodeScriptNum (Int.ofNat (decodeNatLE (b24.extract 0 8).data.toList)) :: rest := by
  dsimp only
  rw [evalOps_eq_execStraight UNP_EFOps _ tx idx fuel hfuel (by simp only [UNP_EFOps, List.all_cons, List.all_nil, isStraightOp_pushBytesOp, isStraightOp_pushIntOp, Bool.and_true]; rfl)]
  generalize UNP_EFOps.toArray = opsArr
  unfold UNP_EFOps
  rw [exec_smallInt]
  rw [exec_split (hk := by rw [h_b24_sz]; decide), h_b24_sz]
  rw [exec_smallInt]
  have hsz_1 : (b24.extract 8 24).size = 16 := by rw [ba_size_extract b24 8 24 (by decide), h_b24_sz]; decide
  rw [exec_split (hk := by rw [hsz_1]; decide), hsz_1]
  have hlo_2 : (b24.extract 8 24).extract 0 8 = b24.extract 8 16 := by simpa using ba_extract_extract b24 8 24 0 8 (by decide) (by decide)
  have hhi_3 : (b24.extract 8 24).extract 8 16 = b24.extract 16 24 := by simpa using ba_extract_extract b24 8 24 8 8 (by decide) (by decide)
  rw [hlo_2, hhi_3]
  rw [exec_rot]
  rw [exec_pushBytes]
  rw [exec_cat]
  rw [exec_bin2num]
  rw [decodeScriptNum_append_zero]
  rw [exec_rot]
  rw [exec_pushBytes]
  rw [exec_cat]
  rw [exec_bin2num]
  rw [decodeScriptNum_append_zero]
  rw [exec_rot]
  rw [exec_pushBytes]
  rw [exec_cat]
  rw [exec_bin2num]
  rw [decodeScriptNum_append_zero]
  rw [exec_2dup]
  rw [exec_max]
  rw [exec_smallInt]
  rw [exec_pick (n := 3) (hget := rfl)]
  rw [exec_max]
  rw [exec_pushInt]
  rw [exec_lt]
  have hver_4 : decide ((if (if Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList) then Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList)) > Int.ofNat (decodeNatLE (b24.extract 0 8).data.toList) then (if Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList) then Int.ofNat (decodeNatLE (b24.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (b24.extract 16 24).data.toList)) else Int.ofNat (decodeNatLE (b24.extract 0 8).data.toList)) < P) = true := by
    apply decide_eq_true
    split <;> split <;> omega
  rw [exec_verify_true (hb := hver_4)]
  rw [exec_nil]
  exact ⟨rfl, rfl, rfl⟩

#print axioms UNP_EF_correct

end CashIR_Cert_UNP_EF
