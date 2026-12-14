import CashVM.WhirLayer2

/-!
# CashIRPrelude

Shared zero-`sorry` Lean 4 proof kernel for automatically emitted `CashIR` certificates
targeting `CashVM.evalOps` (`zk-verifier-bench/formal/cashvm/CashVM/`).

Key components:
1. `execStraight` linear straight-line CashVM interpreter + `evalOps_eq_execStraight`
   (eliminates O(N²) `Array.getElem` proof blowup on 100–1000 opcode straight-line kernels!).
2. O(1) per-opcode `exec_*` stepping lemmas for all straight-line CashVM opcodes.
3. Exact Goldilocks (`F_p`) and Kronecker-17 (`F_{p^3} = F_p[X]/(X^3 - 7)`) algebraic bridge lemmas.
-/

namespace CashIR

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2

abbrev P : Int := pGoldilocks
abbrev P2 : Int := p2Goldilocks
abbrev B17 : Int := Int.ofNat (2 ^ 136)

theorem P_pos : (0 : Int) < P := pGoldilocks_pos
theorem P_ne_zero : P ≠ 0 := pGoldilocks_ne_zero

/-- Pure mathematical F_{p^3} = F_p[X]/(X^3 - 7) element. -/
structure EF3 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

/-- Canonicality predicate: all 3 lanes in `[0, P)`. -/
def EF3.Canon (a : EF3) : Prop :=
  (0 ≤ a.c0 ∧ a.c0 < P) ∧ (0 ≤ a.c1 ∧ a.c1 < P) ∧ (0 ≤ a.c2 ∧ a.c2 < P)

/-- 17-byte-slot Kronecker packing `c0 + 2^136 * c1 + 2^272 * c2`. -/
def pack17 (a : EF3) : Int :=
  (a.c2 * B17 + a.c1) * B17 + a.c0

/-- Exact F_{p^3} addition. -/
def efAdd (a b : EF3) : EF3 :=
  ⟨(a.c0 + b.c0) % P, (a.c1 + b.c1) % P, (a.c2 + b.c2) % P⟩

/-- Exact F_{p^3} subtraction. -/
def efSub (a b : EF3) : EF3 :=
  ⟨(a.c0 - b.c0 + P2) % P, (a.c1 - b.c1 + P2) % P, (a.c2 - b.c2 + P2) % P⟩

/-- Exact F_{p^3} multiplication mod `X^3 - 7`. -/
def efMul (a b : EF3) : EF3 :=
  ⟨(a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P,
   (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P,
   (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P⟩

/-- Exact F_{p^3} 7th-power S-box `x^7`. -/
def efSbox7 (x : EF3) : EF3 :=
  let x2 := efMul x x
  let x3 := efMul x2 x
  let x6 := efMul x3 x3
  efMul x6 x

/-- Exact F_{p^3} base-field addition to constant lane 0 (`x + rc`). -/
def efAddBase (x : EF3) (rc : Int) : EF3 :=
  ⟨(x.c0 + rc) % P, x.c1 % P, x.c2 % P⟩

/-- Exact F_{p^3} scalar multiplication by small integer `k`. -/
def efScale (x : EF3) (k : Int) : EF3 :=
  ⟨(x.c0 * k) % P, (x.c1 * k) % P, (x.c2 * k) % P⟩

/-- Exact Poseidon2 `M4 = circ(2, 3, 1, 1)` on 4 `EF3` lanes. -/
def m4EF (a b c d : EF3) : EF3 × EF3 × EF3 × EF3 :=
  let r0 : EF3 := ⟨(2 * a.c0 + 3 * b.c0 + c.c0 + d.c0) % P,
                   (2 * a.c1 + 3 * b.c1 + c.c1 + d.c1) % P,
                   (2 * a.c2 + 3 * b.c2 + c.c2 + d.c2) % P⟩
  let r1 : EF3 := ⟨(a.c0 + 2 * b.c0 + 3 * c.c0 + d.c0) % P,
                   (a.c1 + 2 * b.c1 + 3 * c.c1 + d.c1) % P,
                   (a.c2 + 2 * b.c2 + 3 * c.c2 + d.c2) % P⟩
  let r2 : EF3 := ⟨(a.c0 + b.c0 + 2 * c.c0 + 3 * d.c0) % P,
                   (a.c1 + b.c1 + 2 * c.c1 + 3 * d.c1) % P,
                   (a.c2 + b.c2 + 2 * c.c2 + 3 * d.c2) % P⟩
  let r3 : EF3 := ⟨(3 * a.c0 + b.c0 + c.c0 + 2 * d.c0) % P,
                   (3 * a.c1 + b.c1 + c.c1 + 2 * d.c1) % P,
                   (3 * a.c2 + b.c2 + c.c2 + 2 * d.c2) % P⟩
  (r0, r1, r2, r3)

/-- Exact degree-2 Sumcheck round algebra: `c0 + chal * ((claim - 2*c0 - c2) + chal * c2)`. -/
def scDeg2Step (c0 c2 claim chal : EF3) : EF3 :=
  let c1 : EF3 := ⟨(claim.c0 + 3 * P - 2 * c0.c0 - c2.c0) % P,
                   (claim.c1 + 3 * P - 2 * c0.c1 - c2.c1) % P,
                   (claim.c2 + 3 * P - 2 * c0.c2 - c2.c2) % P⟩
  let t2 := efMul c2 chal
  let t1 := efAdd c1 t2
  let t0 := efMul t1 chal
  efAdd c0 t0

theorem efMul_canon (a b : EF3) : (efMul a b).Canon := by
  unfold efMul EF3.Canon
  exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩

theorem efAdd_canon (a b : EF3) : (efAdd a b).Canon := by
  unfold efAdd EF3.Canon
  exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩

theorem efAddBase_canon (a : EF3) (rc : Int) : (efAddBase a rc).Canon := by
  unfold efAddBase EF3.Canon
  exact ⟨⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩,
         ⟨Int.emod_nonneg _ P_ne_zero, Int.emod_lt_of_pos _ P_pos⟩⟩

theorem efSbox7_canon (x : EF3) : (efSbox7 x).Canon := efMul_canon _ _

theorem efMul_comm (a b : EF3) : efMul a b = efMul b a := by
  unfold efMul
  have h0 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) = b.c0 * a.c0 + 7 * (b.c1 * a.c2 + b.c2 * a.c1) := by
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  have h1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) = b.c0 * a.c1 + b.c1 * a.c0 + 7 * (b.c2 * a.c2) := by
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.mul_comm a.c2 b.c2, Int.add_comm (b.c1 * a.c0)]
  have h2 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := by
    rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]; ac_rfl
  rw [h0, h1, h2]

theorem efAdd_comm (a b : EF3) : efAdd a b = efAdd b a := by
  unfold efAdd
  rw [Int.add_comm a.c0 b.c0, Int.add_comm a.c1 b.c1, Int.add_comm a.c2 b.c2]

/-! ## Section 1: Linear Straight-Line Executor `execStraight` & Bridge to `CashVM.evalOps` -/

/-- Linear straight-line execution of an opcode list on a `VmState`. -/
def execStraight : List Opcode → VmState → VmState
  | [], st => st
  | op :: rest, st =>
    match st.error with
    | some _ => st
    | none => execStraight rest (stepOne st op)

theorem execStraight_append (a b : List Opcode) (st : VmState) :
    execStraight (a ++ b) st = execStraight b (execStraight a st) := by
  induction a generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, execStraight]
    cases he : st.error with
    | some e =>
      clear ih
      cases b <;> simp [execStraight, he]
    | none => exact ih (stepOne st op)

/-- Straight-line opcode whitelist (all pure stack/arithmetic/byte/crypto/verify ops). -/
def isStraightOp : Opcode → Bool
  | .push _ _ | .op1Negate | .opSmallInt _ | .opNop | .opVerify
  | .opToAltStack | .opFromAltStack | .op2Drop | .op2Dup | .op3Dup
  | .opDrop | .opDup | .opNip | .opOver | .opPick | .opRoll | .opRot | .opSwap | .opTuck
  | .opCat | .opSplit | .opNum2Bin | .opBin2Num | .opSize
  | .opEqual | .opEqualVerify | .opLShiftNum | .opRShiftNum
  | .op1Add | .op1Sub | .opNegate | .opNot
  | .opAdd | .opSub | .opMul | .opDiv | .opMod
  | .opNumEqual | .opNumEqualVerify | .opLessThan | .opGreaterThan
  | .opLessThanOrEqual | .opGreaterThanOrEqual | .opMin | .opMax
  | .opSha256 | .opHash256 => true
  | _ => false

@[simp] theorem isStraightOp_pushBytesOp (bs : ByteArray) : isStraightOp (pushBytesOp bs) = true := by
  unfold pushBytesOp; dsimp only
  repeat (first | rfl | split)

@[simp] theorem isStraightOp_pushIntOp (z : Int) : isStraightOp (pushIntOp z) = true :=
  isStraightOp_pushBytesOp _

private theorem stepOne_straight_preserves (st : VmState) (op : Opcode)
    (hctrl : st.controlStack = []) (hstr : isStraightOp op = true) :
    let st' := stepOne st op
    st'.controlStack = [] ∧ st'.ops = st.ops ∧
    (st'.error = none → st'.ip = st.ip + 1) := by
  have hact : executionIsActive st.controlStack = true := by rw [hctrl]; rfl
  cases op <;> simp only [isStraightOp, Bool.false_eq_true] at hstr
  all_goals
    unfold stepOne stepActive
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      binaryNumOp, unaryNumOp, binaryCmpOp, pushChecked, fail]
    repeat (first | split | exact ⟨hctrl, rfl, fun _ => rfl⟩ | simp [hctrl, fail])

private theorem unwindFrames_empty (st : VmState) (hctrl : st.controlStack = []) :
    unwindFrames st (st.controlStack.length + 1) = st := by
  unfold unwindFrames
  rw [hctrl]
  simp [unwindFrames]

/-- Core bridge: `runLoop` on a straight-line opcode suffix equals `execStraight`! -/
theorem runLoop_eq_execStraight (ops : List Opcode) (fuel : Nat) (st : VmState)
    (herr : st.error = none)
    (hctrl : st.controlStack = [])
    (hdrop : st.ops.toList.drop st.ip = ops)
    (hlen : st.ip + ops.length = st.ops.size)
    (hstr : ∀ op ∈ ops, isStraightOp op = true) :
    runLoop (fuel + ops.length) st = execStraight ops st := by
  induction ops generalizing st with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, execStraight]
    unfold runLoop
    rw [herr, unwindFrames_empty st hctrl]
    have hge : ¬ (st.ip < st.ops.size) := by simp at hlen; omega
    simp [hge, hctrl]
  | cons op rest ih =>
    have hlt : st.ip < st.ops.size := by simp at hlen; omega
    have hget : st.ops[st.ip]'hlt = op := by
      have h1 : st.ops.toList[st.ip]'(by simpa using hlt) = op := by
        have hdrop' := congrArg (fun l => l[0]?) hdrop
        simp [List.getElem?_drop, hlt] at hdrop'
        exact hdrop'
      simpa using h1
    have hstep_len : fuel + (op :: rest).length = (fuel + rest.length) + 1 := by simp; omega
    rw [hstep_len]
    conv => lhs; unfold runLoop
    rw [herr, unwindFrames_empty st hctrl]
    simp only [hlt, ↓reduceDIte, hget, execStraight, herr]
    have hstrOp : isStraightOp op = true := hstr op (List.mem_cons_self ..)
    have hpres := stepOne_straight_preserves st op hctrl hstrOp
    dsimp only at hpres
    cases herr' : (stepOne st op).error with
    | some e =>
      have hl : runLoop (fuel + rest.length) (stepOne st op) = stepOne st op := by
        unfold runLoop; rw [herr']
      have hr : execStraight rest (stepOne st op) = stepOne st op := by
        cases rest <;> simp [execStraight, herr']
      rw [hl, hr]
    | none =>
      have hip' : (stepOne st op).ip = st.ip + 1 := hpres.2.2 herr'
      have hops' : (stepOne st op).ops = st.ops := hpres.2.1
      have hdrop' : (stepOne st op).ops.toList.drop (stepOne st op).ip = rest := by
        rw [hops', hip']
        have := congrArg List.tail hdrop
        simpa [List.tail_drop] using this
      have hlen' : (stepOne st op).ip + rest.length = (stepOne st op).ops.size := by
        rw [hops', hip']; simp at hlen; omega
      exact ih (stepOne st op) herr' hpres.1 hdrop' hlen' (fun o ho => hstr o (List.mem_cons_of_mem op ho))

/-- Top-level bridge: for ANY straight-line `CashIR` compiled `ops : List Opcode`,
    `evalOps ops.toArray initStack tx idx VmConfig.unbounded fuel = execStraight ops initState`! -/
theorem evalOps_eq_execStraight (ops : List Opcode) (initStack : List ByteArray)
    (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ ops.length)
    (hstr : ops.all isStraightOp = true) :
    evalOps ops.toArray initStack tx idx VmConfig.unbounded fuel =
      execStraight ops {
        ops := ops.toArray, ip := 0, codeSep := 0,
        stack := initStack, altStack := [], controlStack := [],
        fnTable := [], tx := tx, inputIndex := idx,
        cfg := VmConfig.unbounded, error := none
      } := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + ops.length := ⟨fuel - ops.length, by omega⟩
  unfold evalOps
  apply runLoop_eq_execStraight ops k _ rfl rfl (by simp) (by simp)
  intro o ho
  exact (List.all_eq_true.mp hstr) o ho

/-! ## Section 2: O(1) Per-Opcode `execStraight` Step Lemmas -/

section StepLemmas

variable (rest : List Opcode) (ops0 : Array Opcode) (ip0 cs0 : Nat)
  (sk alt : List ByteArray) (fn0 : List (ByteArray × ByteArray)) (tx : Tx) (ii : Nat)

abbrev mkSt (ops : Array Opcode) (cs : Nat) (fn : List (ByteArray × ByteArray)) (tx : Tx) (ii : Nat)
    (ip : Nat) (s a : List ByteArray) : VmState :=
  { ops := ops, ip := ip, codeSep := cs, stack := s, altStack := a,
    controlStack := [], fnTable := fn, tx := tx, inputIndex := ii,
    cfg := VmConfig.unbounded, error := none }

theorem exec_nil :
    execStraight [] (mkSt ops0 cs0 fn0 tx ii ip0 sk alt) =
      mkSt ops0 cs0 fn0 tx ii ip0 sk alt := rfl

theorem exec_smallInt (n : Nat) :
    execStraight (.opSmallInt n :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 sk alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (Int.ofNat n) :: sk) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_1negate :
    execStraight (.op1Negate :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 sk alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (-1) :: sk) alt) := by
  have h0 : encodeNatLE 0 = [] := by unfold encodeNatLE; simp
  have h1n : encodeNatLE 1 = [1] := by unfold encodeNatLE; simp [h0]
  have h1 : encodeScriptNum (-1) = ByteArray.mk #[129] := by
    apply ba_ext
    change (attachSign true (encodeNatLE 1)).toArray = (#[129] : Array UInt8)
    rw [h1n]; rfl
  rw [h1]
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_pushBytes (data : ByteArray) :
    execStraight (pushBytesOp data :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 sk alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (data :: sk) alt) := by
  simp only [execStraight]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]

theorem exec_pushInt (z : Int) :
    execStraight (pushIntOp z :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 sk alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum z :: sk) alt) := by
  unfold pushIntOp
  exact exec_pushBytes rest ops0 ip0 cs0 sk alt fn0 tx ii (encodeScriptNum z)

theorem exec_dup (a : ByteArray) (r : List ByteArray) :
    execStraight (.opDup :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (a :: a :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_2dup (b a : ByteArray) (r : List ByteArray) :
    execStraight (.op2Dup :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (b :: a :: b :: a :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_drop (a : ByteArray) (r : List ByteArray) :
    execStraight (.opDrop :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) r alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_2drop (b a : ByteArray) (r : List ByteArray) :
    execStraight (.op2Drop :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) r alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_nip (b a : ByteArray) (r : List ByteArray) :
    execStraight (.opNip :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (b :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_swap (b a : ByteArray) (r : List ByteArray) :
    execStraight (.opSwap :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (a :: b :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_over (b a : ByteArray) (r : List ByteArray) :
    execStraight (.opOver :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (a :: b :: a :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_tuck (b a : ByteArray) (r : List ByteArray) :
    execStraight (.opTuck :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (b :: a :: b :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_rot (c b a : ByteArray) (r : List ByteArray) :
    execStraight (.opRot :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (c :: b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (a :: c :: b :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_toAlt (a : ByteArray) (r : List ByteArray) :
    execStraight (.opToAltStack :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) r (a :: alt)) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_fromAlt (a : ByteArray) (ar : List ByteArray) :
    execStraight (.opFromAltStack :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 sk (a :: ar)) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (a :: sk) ar) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_pick (n : Nat) (r : List ByteArray) (item : ByteArray) (hget : r[n]? = some item) :
    execStraight (.opPick :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat n) :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (item :: r) alt) := by
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [h1, ↓reduceIte, hto, hget]

theorem exec_roll (n : Nat) (r r' : List ByteArray) (item : ByteArray) (hrem : removeAt n r = some (item, r')) :
    execStraight (.opRoll :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat n) :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (item :: r') alt) := by
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [h1, ↓reduceIte, hto, hrem]

theorem exec_add (a b : Int) (r : List ByteArray) :
    execStraight (.opAdd :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (a + b) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_sub (a b : Int) (r : List ByteArray) :
    execStraight (.opSub :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (a - b) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_mul (a b : Int) (r : List ByteArray) :
    execStraight (.opMul :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (a * b) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_mod (a b : Int) (r : List ByteArray) (hb : b ≠ 0) :
    execStraight (.opMod :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (Int.tmod a b) :: r) alt) := by
  have hne : (b == 0) = false := beq_false_of_ne hb
  simp [execStraight, stepOne, stepActive, executionIsActive, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]

theorem exec_1add (a : Int) (r : List ByteArray) :
    execStraight (.op1Add :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (a + 1) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, unaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_1sub (a : Int) (r : List ByteArray) :
    execStraight (.op1Sub :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (a - 1) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, unaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_max (a b : Int) (r : List ByteArray) :
    execStraight (.opMax :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (if a > b then a else b) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

theorem exec_lt (a b : Int) (r : List ByteArray) :
    execStraight (.opLessThan :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum b :: encodeScriptNum a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeBool (decide (a < b)) :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive, binaryCmpOp, decodeNum_unbounded_encode]

theorem exec_lshiftnum (x : Int) (s : Nat) (r : List ByteArray) :
    execStraight (.opLShiftNum :: rest)
      (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (x * Int.ofNat (2 ^ s)) :: r) alt) := by
  simp only [execStraight]
  rw [stepOne_lshiftnum_unbounded _ x s r rfl rfl rfl]

theorem exec_cat (b a : ByteArray) (r : List ByteArray) :
    execStraight (.opCat :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (b :: a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) ((a ++ b) :: r) alt) := by
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [pushChecked_unbounded _ rfl (a ++ b) r]

theorem exec_split (k : Nat) (item : ByteArray) (r : List ByteArray) (hk : k ≤ item.size) :
    execStraight (.opSplit :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat k) :: item :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (item.extract k item.size :: item.extract 0 k :: r) alt) := by
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decodeNum_unbounded_encode]
  have h1 : decide (Int.ofNat k < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.ofNat_nonneg k))
  have h2 : decide (k > item.size) = false := decide_eq_false (Nat.not_lt.mpr hk)
  have hto : (Int.ofNat k).toNat = k := rfl
  simp only [h1, hto, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

theorem exec_size (a : ByteArray) (r : List ByteArray) :
    execStraight (.opSize :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (Int.ofNat a.size) :: a :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_bin2num (item : ByteArray) (r : List ByteArray) :
    execStraight (.opBin2Num :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (item :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (encodeScriptNum (decodeScriptNum item) :: r) alt) := by
  have hd : decodeNum VmConfig.unbounded item false VmConfig.unbounded.maxStackItemLength = .ok (decodeScriptNum item) :=
    decodeNum_unbounded_nonminimal item
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hd, encodeNumChecked_unbounded]

theorem exec_num2bin_ok (len : Nat) (z : Int) (out : ByteArray) (r : List ByteArray)
    (hpad : padScriptNum (encodeScriptNum z) len = some out) :
    execStraight (.opNum2Bin :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat len) :: encodeScriptNum z :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (out :: r) alt) := by
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat len < 0) := Int.not_lt.mpr (Int.ofNat_nonneg len)
  have hto : (Int.ofNat len).toNat = len := rfl
  have hmax : (VmConfig.unbounded.maxStackItemLength != 0 && len > VmConfig.unbounded.maxStackItemLength) = false := rfl
  have hd : decodeNum VmConfig.unbounded (encodeScriptNum z) false VmConfig.unbounded.maxStackItemLength = .ok z := by
    unfold decodeNum VmConfig.unbounded; simp [decode_encode_id]
  simp only [h1, ↓reduceIte, hto, hmax, Bool.false_eq_true, hd, hpad]

theorem exec_sha256 (a : ByteArray) (r : List ByteArray) :
    execStraight (.opSha256 :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (a :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (Sha256.sha256 a :: r) alt) := by
  simp [execStraight, stepOne, stepActive, executionIsActive]

theorem exec_verify_true (b : Bool) (r : List ByteArray) (hb : b = true) :
    execStraight (.opVerify :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeBool b :: r) alt) =
      execStraight rest (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) r alt) := by
  subst hb
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, toBool_encodeBool]

theorem exec_verify_false (b : Bool) (r : List ByteArray) (hb : b = false) :
    execStraight (.opVerify :: rest) (mkSt ops0 cs0 fn0 tx ii ip0 (encodeBool b :: r) alt) =
      fail (mkSt ops0 cs0 fn0 tx ii ip0 (encodeBool b :: r) alt) .failedVerify := by
  subst hb
  simp only [execStraight, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, toBool_encodeBool]
  cases rest <;> rfl

end StepLemmas

/-! ## Section 3: Reusable Kronecker-17 (`SL=17`, `X^3 - 7`) Algebraic Lemmas -/

theorem ba_extract_append_l (a b : List UInt8) :
    (ByteArray.mk (a ++ b).toArray).extract 0 a.length = ByteArray.mk a.toArray := by
  apply ba_ext
  rw [ba_data_extract _ 0 a.length (Nat.zero_le _)]
  apply Array.ext
  · simp [Array.size_extract]
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add, List.getElem_toArray]
    simp only [List.size_toArray] at hi2
    exact List.getElem_append_left hi2

theorem ba_extract_append_r (a b : List UInt8) :
    (ByteArray.mk (a ++ b).toArray).extract a.length (a ++ b).length = ByteArray.mk b.toArray := by
  apply ba_ext
  rw [ba_data_extract _ a.length (a ++ b).length (by simp)]
  apply Array.ext
  · simp [Array.size_extract]
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [List.getElem_toArray]
    simp only [List.size_toArray] at hi2
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

/-- One-step `OP_SPLIT` on a concatenated `ByteArray.mk (a ++ b).toArray` at `k = a.length`! -/
theorem exec_split_append (rest : List Opcode) (ops0 : Array Opcode) (cs0 : Nat)
    (fn0 : List (ByteArray × ByteArray)) (tx : Tx) (ii ip0 : Nat)
    (a b : List UInt8) (k : Nat) (r alt : List ByteArray) (hk : a.length = k) :
    execStraight (.opSplit :: rest)
      (mkSt ops0 cs0 fn0 tx ii ip0 (encodeScriptNum (Int.ofNat k) :: ByteArray.mk (a ++ b).toArray :: r) alt) =
      execStraight rest
        (mkSt ops0 cs0 fn0 tx ii (ip0 + 1) (ByteArray.mk b.toArray :: ByteArray.mk a.toArray :: r) alt) := by
  subst hk
  have hle : a.length ≤ (ByteArray.mk (a ++ b).toArray).size := by
    change a.length ≤ (a ++ b).toArray.size; simp
  rw [exec_split (hk := hle)]
  have hsz : (ByteArray.mk (a ++ b).toArray).size = (a ++ b).length := by
    change (a ++ b).toArray.size = (a ++ b).length; simp
  rw [hsz, ba_extract_append_l, ba_extract_append_r]

/-- 3-lane 51-byte Kronecker pad: for `c0, c1, c2 < 2^135`, `padScriptNum (pack17 ⟨c0, c1, c2⟩) 51`
    produces the exact concatenation of 3 × 17-byte LE chunks! -/
theorem kronecker3_pad (c0 c1 c2 : Nat) (h0 : c0 < 2 ^ 135) (h1 : c1 < 2 ^ 135) (h2 : c2 < 2 ^ 135) :
    padScriptNum (encodeScriptNum (pack17 ⟨Int.ofNat c0, Int.ofNat c1, Int.ofNat c2⟩)) 51 =
      some (ByteArray.mk (encodeNatFixed 17 c0 ++ encodeNatFixed 17 c1 ++ encodeNatFixed 17 c2).toArray) := by
  have hB : 2 ^ 136 = 256 ^ 17 := by decide
  have h135 : 2 ^ 135 < 256 ^ 17 := by decide
  let B : Nat := 2 ^ 136
  let val : Nat := c0 + B * (c1 + B * c2)
  have hvalEq : pack17 ⟨Int.ofNat c0, Int.ofNat c1, Int.ofNat c2⟩ = Int.ofNat val := by
    unfold pack17 B17
    dsimp only [val, B]
    have hNat : (c2 * 2 ^ 136 + c1) * 2 ^ 136 + c0 = c0 + 2 ^ 136 * (c1 + 2 ^ 136 * c2) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; ac_rfl
    simpa [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hNat
  have hlt51 : val < 128 * 256 ^ 50 := by
    have hpow : 128 * 256 ^ 50 = 2 ^ 135 * B * B := by decide
    have hlt0 : c0 < B := by omega
    have hlt1 : c1 < B := by omega
    have h1' : c1 + B * c2 < B * 2 ^ 135 := by
      have hle : B * (c2 + 1) ≤ B * 2 ^ 135 := Nat.mul_le_mul_left B h2
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have h0' : val < B * (B * 2 ^ 135) := by
      have hle : B * (c1 + B * c2 + 1) ≤ B * (B * 2 ^ 135) := Nat.mul_le_mul_left B h1'
      rw [Nat.mul_add, Nat.mul_one] at hle; dsimp only [val]; omega
    have hc : B * (B * 2 ^ 135) = 2 ^ 135 * B * B := by ac_rfl
    omega
  rw [hvalEq]
  unfold padScriptNum
  rw [show (encodeScriptNum (Int.ofNat val)).data.toList = encodeScriptNumBytes (Int.ofNat val) from rfl]
  rw [padScriptNumBytes_ofNat_lt 50 val hlt51]
  simp only [Option.map_some]
  congr 3
  dsimp only [val, B]
  rw [hB]
  have s1 := encodeNatFixed_add 17 34 c0 (c1 + 256 ^ 17 * c2) (by omega)
  have s2 := encodeNatFixed_add 17 17 c1 c2 (by omega)
  rw [s1, s2, List.append_assoc]

/-- 5-lane 85-byte Kronecker product pad + 51B/34B split for `MULE_PK`! -/
theorem kronecker5_mul_pad_split (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 2 ^ 64) (ha1 : a1 < 2 ^ 64) (ha2 : a2 < 2 ^ 64)
    (hb0 : b0 < 2 ^ 64) (hb1 : b1 < 2 ^ 64) (hb2 : b2 < 2 ^ 64) :
    let c0 := a0 * b0
    let c1 := a0 * b1 + a1 * b0
    let c2 := a0 * b2 + a1 * b1 + a2 * b0
    let c3 := a1 * b2 + a2 * b1
    let c4 := a2 * b2
    let lo := encodeNatFixed 51 (c0 + 2 ^ 136 * (c1 + 2 ^ 136 * c2))
    let hi := encodeNatFixed 34 (c3 + 2 ^ 136 * c4)
    padScriptNum (encodeScriptNum (pack17 ⟨Int.ofNat a0, Int.ofNat a1, Int.ofNat a2⟩ *
                                   pack17 ⟨Int.ofNat b0, Int.ofNat b1, Int.ofNat b2⟩)) 85 =
      some (ByteArray.mk (lo ++ hi).toArray) ∧
    decodeScriptNum (ByteArray.mk lo.toArray) = pack17 ⟨Int.ofNat c0, Int.ofNat c1, Int.ofNat c2⟩ ∧
    decodeScriptNum (ByteArray.mk hi.toArray) = Int.ofNat c3 + Int.ofNat c4 * B17 ∧
    c0 + 7 * c3 < 2 ^ 135 ∧ c1 + 7 * c4 < 2 ^ 135 ∧ c2 < 2 ^ 135 := by
  intro c0 c1 c2 c3 c4 lo hi
  have mulLt128 : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → x * y < 2 ^ 128 := by
    intro x y hx hy
    have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have hlt := Nat.mul_lt_mul'' hx hy; omega
  have hc0 : c0 < 2 ^ 128 := mulLt128 a0 b0 ha0 hb0
  have hc1 : c1 < 2 * 2 ^ 128 := by have := mulLt128 a0 b1 ha0 hb1; have := mulLt128 a1 b0 ha1 hb0; dsimp only [c1]; omega
  have hc2 : c2 < 3 * 2 ^ 128 := by
    have := mulLt128 a0 b2 ha0 hb2; have := mulLt128 a1 b1 ha1 hb1; have := mulLt128 a2 b0 ha2 hb0; dsimp only [c2]; omega
  have hc3 : c3 < 2 * 2 ^ 128 := by have := mulLt128 a1 b2 ha1 hb2; have := mulLt128 a2 b1 ha2 hb1; dsimp only [c3]; omega
  have hc4 : c4 < 2 ^ 128 := mulLt128 a2 b2 ha2 hb2
  have hB : 2 ^ 136 = 256 ^ 17 := by decide
  let B : Nat := 2 ^ 136
  let loN : Nat := c0 + B * (c1 + B * c2)
  let hiN : Nat := c3 + B * c4
  let prodN : Nat := loN + 256 ^ 51 * hiN
  have hpow51 : 256 ^ 51 = B * B * B := by decide
  have hprodEq : pack17 ⟨Int.ofNat a0, Int.ofNat a1, Int.ofNat a2⟩ *
                 pack17 ⟨Int.ofNat b0, Int.ofNat b1, Int.ofNat b2⟩ = Int.ofNat prodN := by
    unfold pack17 B17
    have hNat : ((a2 * B + a1) * B + a0) * ((b2 * B + b1) * B + b0) = prodN := by
      dsimp only [prodN, loN, hiN, c0, c1, c2, c3, c4]
      rw [hpow51]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have t1 : a2 * (B * (B * (b2 * (B * B)))) = B * (B * (B * (B * (a2 * b2)))) := by ac_rfl
      have t2 : a2 * (B * (B * (b1 * B))) = B * (B * (B * (a2 * b1))) := by ac_rfl
      have t3 : a2 * (B * (B * b0)) = B * (B * (a2 * b0)) := by ac_rfl
      have t4 : a1 * (B * (b2 * (B * B))) = B * (B * (B * (a1 * b2))) := by ac_rfl
      have t5 : a1 * (B * (b1 * B)) = B * (B * (a1 * b1)) := by ac_rfl
      have t6 : a1 * (B * b0) = B * (a1 * b0) := by ac_rfl
      have t7 : a0 * (b2 * (B * B)) = B * (B * (a0 * b2)) := by ac_rfl
      have t8 : a0 * (b1 * B) = B * (a0 * b1) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6, t7, t8]; ac_rfl
    simpa [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hNat
  have h135 : 3 * 2 ^ 128 < 2 ^ 135 := by decide
  have h135B : 2 ^ 135 < B := by decide
  have hloLt : loN < 128 * 256 ^ 50 := by
    have hpow : 128 * 256 ^ 50 = 2 ^ 135 * B * B := by decide
    have h1' : c1 + B * c2 < B * 2 ^ 135 := by
      have hle : B * (c2 + 1) ≤ B * 2 ^ 135 := Nat.mul_le_mul_left B (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have h0' : loN < B * (B * 2 ^ 135) := by
      have hle : B * (c1 + B * c2 + 1) ≤ B * (B * 2 ^ 135) := Nat.mul_le_mul_left B h1'
      rw [Nat.mul_add, Nat.mul_one] at hle; dsimp only [loN]; omega
    have hc : B * (B * 2 ^ 135) = 2 ^ 135 * B * B := by ac_rfl
    omega
  have hloLt51 : loN < 256 ^ 51 := by
    have h2 : 128 * 256 ^ 50 < 256 ^ 51 := by decide
    omega
  have hhiLt : hiN < 128 * 256 ^ 33 := by
    have hpow : 128 * 256 ^ 33 = 2 ^ 135 * B := by decide
    have hle : B * (c4 + 1) ≤ B * 2 ^ 135 := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    have hc : B * 2 ^ 135 = 2 ^ 135 * B := by ac_rfl
    dsimp only [hiN]; omega
  have hprodLt : prodN < 128 * 256 ^ 84 := by
    have hpow : 128 * 256 ^ 84 = 256 ^ 51 * (128 * 256 ^ 33) := by decide
    have hle : 256 ^ 51 * (hiN + 1) ≤ 256 ^ 51 * (128 * 256 ^ 33) := Nat.mul_le_mul_left (256 ^ 51) hhiLt
    rw [Nat.mul_add, Nat.mul_one] at hle
    dsimp only [prodN]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprodEq]
    unfold padScriptNum
    rw [show (encodeScriptNum (Int.ofNat prodN)).data.toList = encodeScriptNumBytes (Int.ofNat prodN) from rfl]
    rw [padScriptNumBytes_ofNat_lt 84 prodN hprodLt]
    simp only [Option.map_some]
    congr 3
    exact encodeNatFixed_add 51 34 loN hiN hloLt51
  · unfold decodeScriptNum
    have hd := decodeScriptNumBytes_encodeNatFixed 50 loN hloLt
    have heq : pack17 ⟨Int.ofNat c0, Int.ofNat c1, Int.ofNat c2⟩ = Int.ofNat loN := by
      unfold pack17 B17
      have hNat : (c2 * B + c1) * B + c0 = loN := by
        dsimp only [loN]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; ac_rfl
      simpa [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hNat
    rw [heq]; simpa [lo] using hd
  · unfold decodeScriptNum
    have hd := decodeScriptNumBytes_encodeNatFixed 33 hiN hhiLt
    have heq : Int.ofNat c3 + Int.ofNat c4 * B17 = Int.ofNat hiN := by
      unfold B17
      have hNat : c3 + c4 * B = hiN := by dsimp only [hiN]; rw [Nat.mul_comm]
      simpa [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hNat
    rw [heq]; simpa [hi] using hd
  · have h15 : 15 * 2 ^ 128 < 2 ^ 135 := by decide
    omega
  · have h9 : 9 * 2 ^ 128 < 2 ^ 135 := by decide
    omega
  · omega

/-- Exact lane-wise folding identity: `lo + 7 * hi = pack17 ⟨c0 + 7*c3, c1 + 7*c4, c2⟩`. -/
theorem kronecker_fold7 (c0 c1 c2 c3 c4 : Int) :
    pack17 ⟨c0, c1, c2⟩ + (c3 + c4 * B17) * Int.ofNat 7 = pack17 ⟨c0 + 7 * c3, c1 + 7 * c4, c2⟩ := by
  unfold pack17
  change (c2 * B17 + c1) * B17 + c0 + (c3 + c4 * B17) * 7 =
      (c2 * B17 + (c1 + 7 * c4)) * B17 + (c0 + 7 * c3)
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  have m1 : c4 * (B17 * 7) = 7 * (c4 * B17) := by ac_rfl
  have m2 : c3 * 7 = 7 * c3 := Int.mul_comm c3 7
  rw [m1, m2]; ac_rfl

theorem kronecker_fold7_comm (c0 c1 c2 c3 c4 : Int) :
    (c3 + c4 * B17) * Int.ofNat 7 + pack17 ⟨c0, c1, c2⟩ = pack17 ⟨c0 + 7 * c3, c1 + 7 * c4, c2⟩ := by
  rw [Int.add_comm]; exact kronecker_fold7 c0 c1 c2 c3 c4

/-- Exact `Int.tmod` = `Int.emod` for non-negative `a`. -/
theorem tmod_P_eq (a : Int) (ha : 0 ≤ a) : Int.tmod a P = a % P :=
  Int.tmod_eq_emod_of_nonneg ha

/-- Exact Goldilocks left-shift rotation identity: `((x * 2^s) % P) = (x * ((2^s) % P)) % P`. -/
theorem goldilocks_lshift_rot (x : Int) (s : Nat) :
    (x * Int.ofNat (2 ^ s)) % P = (x * (Int.ofNat (2 ^ s) % P)) % P := by
  rw [Int.mul_emod x (Int.ofNat (2 ^ s)) P, Int.mul_emod x (Int.ofNat (2 ^ s) % P) P, Int.emod_emod]

/-- Pack-add linearity on 17B slots. -/
theorem pack17_add (a b : EF3) :
    pack17 a + pack17 b = pack17 ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩ := by
  unfold pack17
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

/-- Pack-sub linearity on 17B slots. -/
theorem pack17_sub (a b : EF3) :
    pack17 a - pack17 b = pack17 ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩ := by
  unfold pack17
  dsimp only
  simp only [Int.add_mul, Int.sub_mul]
  omega

/-- Pack-scale linearity on 17B slots. -/
theorem pack17_mul_scalar (a : EF3) (k : Int) :
    pack17 a * k = pack17 ⟨a.c0 * k, a.c1 * k, a.c2 * k⟩ := by
  unfold pack17
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  have m1 : a.c2 * (B17 * (B17 * k)) = a.c2 * (k * (B17 * B17)) := by ac_rfl
  have m2 : a.c1 * (B17 * k) = a.c1 * (k * B17) := by ac_rfl
  rw [m1, m2]

/-- Pack-add base constant to lane 0. -/
theorem pack17_add_base (a : EF3) (c : Int) :
    pack17 a + c = pack17 ⟨a.c0 + c, a.c1, a.c2⟩ := by
  unfold pack17; dsimp only; omega

/-- Helper: decode a 17-byte `encodeNatFixed 17 c` chunk back to `Int.ofNat c`. -/
theorem decode_encodeNatFixed_17 (c : Nat) (hc : c < 2 ^ 135) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 c).toArray) = Int.ofNat c := by
  unfold decodeScriptNum
  have h135 : 2 ^ 135 = 128 * 256 ^ 16 := by decide
  simpa using decodeScriptNumBytes_encodeNatFixed 16 c (by omega)

/-- Helper: extract Nat witnesses and `< 2^64` bounds from `a.Canon`. -/
theorem ef3_canon_nat (a : EF3) (ha : a.Canon) :
    a.c0.toNat < 2 ^ 64 ∧ a.c1.toNat < 2 ^ 64 ∧ a.c2.toNat < 2 ^ 64 ∧
    Int.ofNat a.c0.toNat = a.c0 ∧ Int.ofNat a.c1.toNat = a.c1 ∧ Int.ofNat a.c2.toNat = a.c2 := by
  unfold EF3.Canon at ha
  have hP64 : P < Int.ofNat (2 ^ 64) := by decide
  refine ⟨?_, ?_, ?_, Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1⟩
  · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg ha.1.1]; exact Int.lt_trans ha.1.2 hP64)
  · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg ha.2.1.1]; exact Int.lt_trans ha.2.1.2 hP64)
  · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg ha.2.2.1]; exact Int.lt_trans ha.2.2.2 hP64)

/-- Helper: `ByteArray.size` of an appended `List UInt8`. -/
theorem ba_size_mk_append (a b : List UInt8) :
    (ByteArray.mk (a ++ b).toArray).size = a.length + b.length := by
  change (a ++ b).toArray.size = a.length + b.length
  simp

/-- Helper: `3 * P_PACKED = pack17 ⟨3 * P, 3 * P, 3 * P⟩`. -/
theorem pack17_3P :
    (3 * (P * (1 + B17 + B17 * B17))) = pack17 ⟨3 * P, 3 * P, 3 * P⟩ := by
  unfold pack17 P B17 pGoldilocks; decide

/-- Helper: `pack17` of a constant integer equal to `pack17 ⟨c0, c1, c2⟩`. -/
theorem pack17_add_comm (a b : EF3) :
    pack17 a + pack17 b = pack17 ⟨b.c0 + a.c0, b.c1 + a.c1, b.c2 + a.c2⟩ := by
  rw [Int.add_comm, pack17_add]

theorem pack17_repack_lshift (r0 r1 r2 : Int) :
    (r2 * Int.ofNat (2 ^ 136) + r1) * Int.ofNat (2 ^ 136) + r0 = pack17 ⟨r0, r1, r2⟩ := rfl

theorem pack17_repack_comm1 (r0 r1 r2 : Int) :
    (r1 + r2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136) + r0 = pack17 ⟨r0, r1, r2⟩ := by
  rw [Int.add_comm r1]; rfl

theorem pack17_repack_comm2 (r0 r1 r2 : Int) :
    r0 + (r2 * Int.ofNat (2 ^ 136) + r1) * Int.ofNat (2 ^ 136) = pack17 ⟨r0, r1, r2⟩ := by
  rw [Int.add_comm r0]; rfl

theorem pack17_repack_comm12 (r0 r1 r2 : Int) :
    r0 + (r1 + r2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136) = pack17 ⟨r0, r1, r2⟩ := by
  rw [Int.add_comm r0, Int.add_comm r1]; rfl

/-- Generalized 3-lane 51B Kronecker pad for `Int` lanes proven in `[0, 2^135)`. -/
theorem kronecker3_pad_int (c0 c1 c2 : Int)
    (h0l : 0 ≤ c0) (h0u : c0 < Int.ofNat (2 ^ 135))
    (h1l : 0 ≤ c1) (h1u : c1 < Int.ofNat (2 ^ 135))
    (h2l : 0 ≤ c2) (h2u : c2 < Int.ofNat (2 ^ 135)) :
    padScriptNum (encodeScriptNum (pack17 ⟨c0, c1, c2⟩)) 51 =
      some (ByteArray.mk (encodeNatFixed 17 c0.toNat ++ encodeNatFixed 17 c1.toNat ++ encodeNatFixed 17 c2.toNat).toArray) ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 c0.toNat).toArray) = c0 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 c1.toNat).toArray) = c1 ∧
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 c2.toNat).toArray) = c2 := by
  have he0 : Int.ofNat c0.toNat = c0 := Int.toNat_of_nonneg h0l
  have he1 : Int.ofNat c1.toNat = c1 := Int.toNat_of_nonneg h1l
  have he2 : Int.ofNat c2.toNat = c2 := Int.toNat_of_nonneg h2l
  have hn0 : c0.toNat < 2 ^ 135 := Int.ofNat_lt.mp (show Int.ofNat c0.toNat < Int.ofNat (2 ^ 135) by rw [he0]; exact h0u)
  have hn1 : c1.toNat < 2 ^ 135 := Int.ofNat_lt.mp (show Int.ofNat c1.toNat < Int.ofNat (2 ^ 135) by rw [he1]; exact h1u)
  have hn2 : c2.toNat < 2 ^ 135 := Int.ofNat_lt.mp (show Int.ofNat c2.toNat < Int.ofNat (2 ^ 135) by rw [he2]; exact h2u)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← he0, ← he1, ← he2]
    exact kronecker3_pad c0.toNat c1.toNat c2.toNat hn0 hn1 hn2
  · rw [decode_encodeNatFixed_17 c0.toNat hn0, he0]
  · rw [decode_encodeNatFixed_17 c1.toNat hn1, he1]
  · rw [decode_encodeNatFixed_17 c2.toNat hn2, he2]

/-- Generalized 5-lane 85B Kronecker multiply pad + split directly for `a b : EF3` with `a.Canon`, `b.Canon`! -/
theorem kronecker5_mul_ef (a b : EF3) (ha : a.Canon) (hb : b.Canon) :
    let c0 := a.c0 * b.c0
    let c1 := a.c0 * b.c1 + a.c1 * b.c0
    let c2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
    let c3 := a.c1 * b.c2 + a.c2 * b.c1
    let c4 := a.c2 * b.c2
    let lo := encodeNatFixed 51 (a.c0.toNat * b.c0.toNat + 2 ^ 136 * ((a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat) + 2 ^ 136 * (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat)))
    let hi := encodeNatFixed 34 ((a.c1.toNat * b.c2.toNat + a.c2.toNat * b.c1.toNat) + 2 ^ 136 * (a.c2.toNat * b.c2.toNat))
    padScriptNum (encodeScriptNum (pack17 a * pack17 b)) 85 = some (ByteArray.mk (lo ++ hi).toArray) ∧
    decodeScriptNum (ByteArray.mk lo.toArray) = pack17 ⟨c0, c1, c2⟩ ∧
    decodeScriptNum (ByteArray.mk hi.toArray) = c3 + c4 * B17 ∧
    (0 ≤ c0 + 7 * c3 ∧ c0 + 7 * c3 < Int.ofNat (2 ^ 135)) ∧
    (0 ≤ c1 + 7 * c4 ∧ c1 + 7 * c4 < Int.ofNat (2 ^ 135)) ∧
    (0 ≤ c2 ∧ c2 < Int.ofNat (2 ^ 135)) := by
  obtain ⟨ha0, ha1, ha2, ea0, ea1, ea2⟩ := ef3_canon_nat a ha
  obtain ⟨hb0, hb1, hb2, eb0, eb1, eb2⟩ := ef3_canon_nat b hb
  have h5 := kronecker5_mul_pad_split a.c0.toNat a.c1.toNat a.c2.toNat b.c0.toNat b.c1.toNat b.c2.toNat ha0 ha1 ha2 hb0 hb1 hb2
  dsimp only at h5 ⊢
  have hpA : pack17 a = pack17 ⟨Int.ofNat a.c0.toNat, Int.ofNat a.c1.toNat, Int.ofNat a.c2.toNat⟩ := by
    rw [ea0, ea1, ea2]
  have hpB : pack17 b = pack17 ⟨Int.ofNat b.c0.toNat, Int.ofNat b.c1.toNat, Int.ofNat b.c2.toNat⟩ := by
    rw [eb0, eb1, eb2]
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  have hcastA : ∀ x y : Nat, Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpA, hpB]; exact h5.1
  · rw [h5.2.1]; congr 1; simp only [hcastA, hcast, ea0, ea1, ea2, eb0, eb1, eb2]
  · rw [h5.2.2.1]; simp only [hcastA, hcast, ea0, ea1, ea2, eb0, eb1, eb2]
  · have hlt := h5.2.2.2.1
    have eq1 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) =
        Int.ofNat (a.c0.toNat * b.c0.toNat + 7 * (a.c1.toNat * b.c2.toNat + a.c2.toNat * b.c1.toNat)) := by
      simp only [hcastA, hcast, ea0, ea1, ea2, eb0, eb1, eb2]; rfl
    rw [eq1]; exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr hlt⟩
  · have hlt := h5.2.2.2.2.1
    have eq1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) =
        Int.ofNat (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat + 7 * (a.c2.toNat * b.c2.toNat)) := by
      simp only [hcastA, hcast, ea0, ea1, ea2, eb0, eb1, eb2]; rfl
    rw [eq1]; exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr hlt⟩
  · have hlt := h5.2.2.2.2.2
    have eq1 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 =
        Int.ofNat (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat) := by
      simp only [hcastA, hcast, ea0, ea1, ea2, eb0, eb1, eb2]
    rw [eq1]; exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr hlt⟩

end CashIR
