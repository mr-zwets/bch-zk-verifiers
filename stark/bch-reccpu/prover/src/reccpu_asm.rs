#![allow(dead_code)]
//! Reusable Macro-Assembler & RAM Allocator for `BCH-RecCPU` Verifier ROMs (`L2` `rom_l1` & `L1` `rom_l0a`).
//!
//! Design goals:
//! - 1-indexed `PC = 1..=N_ROM` (`PC = 0` is hardcoded `HALT`).
//! - Named RAM allocation inside `0..2048` with explicit scratch pools and zero aliasing bugs.
//! - Exact 100%-sound Overwrite-Mode `RATE = 9, CAP = 7` (`448`-bit capacity) `DM-GL16` macros:
//!   `S[9..15]` (`R3, R4, IDX`) is preserved across `ADV_EF` / `LOAD` / `STORE` / `ALU`,
//!   so absorbing 3 new witness EFs + storing all 3 to RAM + `PERM_START` takes ONLY 12 rows!
//! - Exact VLIW helpers for `BF_STEP` (using ROM `IMM = rot_m`), `EQ_STEP`, `MERKLE3_STEP`
//!   (with fused `y_base_inv` radix-3 powering in `R7`), `RANGE_36`, `ASSERT_ZERO`, `ASSERT_EQ_PTR0`,
//!   and `PUB_CONSUME`.

use std::collections::HashMap;

use crate::field::{F, P};
use crate::reccpu_isa::{Instr, Op, RAM_SLOTS};

/// Named RAM allocator over `0..RAM_SLOTS` (`2,048` EF slots).
/// Slot `0` is ALWAYS reserved as `ZERO_SLOT = (0, 0, 0)` (never overwritten!).
/// Slot `1` is reserved as `ONE_SLOT = (1, 0, 0)` (initialized at boot).
#[derive(Clone, Debug)]
pub struct RamAlloc {
    next: usize,
}

pub const RAM_ZERO: usize = 0;
pub const RAM_ONE: usize = 1;
pub const RAM_NEG_ONE: usize = 2;
pub const RAM_TWO: usize = 3;

impl RamAlloc {
    pub fn new() -> Self {
        Self { next: 4 }
    }

    pub fn alloc(&mut self, count: usize) -> usize {
        let base = self.next;
        self.next += count;
        assert!(
            self.next <= RAM_SLOTS,
            "RAM overflow: requested {} slots, total {} > {}",
            count,
            self.next,
            RAM_SLOTS
        );
        base
    }

    pub fn used(&self) -> usize {
        self.next
    }
}

/// Labeled 1-indexed `BCH-RecCPU` assembler (`PC = 1..=prog.len()`, `PC = 0` = `HALT`).
#[derive(Clone, Debug, Default)]
pub struct RecAsm {
    pub prog: Vec<Instr>,
    labels: HashMap<String, usize>,
    fixups: Vec<(usize, String)>, // (0-based index into prog, target label)
}

impl RecAsm {
    pub fn new() -> Self {
        Self::default()
    }

    /// Current 1-indexed PC of the NEXT instruction to be emitted.
    #[inline]
    pub fn pc(&self) -> usize {
        self.prog.len() + 1
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.prog.len()
    }

    #[inline]
    pub fn emit(&mut self, ins: Instr) -> usize {
        let pc = self.pc();
        self.prog.push(ins);
        pc
    }

    pub fn label(&mut self, name: &str) -> usize {
        let pc = self.pc();
        let prev = self.labels.insert(name.to_string(), pc);
        assert!(prev.is_none(), "Duplicate label '{}'", name);
        pc
    }

    /// Emit `LOOP_DEC` jumping to `target_pc` (1-indexed; `0` = `HALT`).
    pub fn loop_dec_pc(&mut self, target_pc: usize) {
        self.emit(Instr::loop_dec(target_pc as u64));
    }

    /// Emit `LOOP_DEC` jumping to a named label (resolved in `finish()`).
    pub fn loop_dec_label(&mut self, name: &str) {
        let idx = self.prog.len();
        self.prog.push(Instr::loop_dec(0));
        self.fixups.push((idx, name.to_string()));
    }

    /// Jump unconditionally to `PC = 0` (`HALT`) via `SET_LC 1; LOOP_DEC 0`.
    pub fn emit_halt(&mut self) {
        self.emit(Instr::set_lc(1));
        self.emit(Instr::loop_dec(0));
    }

    /// Resolve all forward/backward label fixups and return the instruction vector.
    pub fn finish(mut self) -> Vec<Instr> {
        for (idx, name) in self.fixups.drain(..) {
            let target = *self
                .labels
                .get(&name)
                .unwrap_or_else(|| panic!("Unresolved label '{}'", name));
            self.prog[idx].imm = F(target as u64);
        }
        self.prog
    }

    // ========================================================================= Core Boot & Constants

    /// Initialize standard constant slots `RAM_ONE = 1`, `RAM_NEG_ONE = P-1`, `RAM_TWO = 2`.
    /// (`RAM_ZERO = 0` is already zeroed by the `isTbl` RAM_INIT window!).
    /// Clobbers: `R0`, `PTR0`.
    pub fn init_std_consts(&mut self) {
        self.emit(Instr::set_ptr0(RAM_ONE as u64));
        self.emit(Instr::set_r0(F::ONE));
        self.emit(Instr::set_r0(F(P - 1)).st_r0(false, true, 0));
        self.emit(Instr::set_r0(F(2)).st_r0(false, true, 0));
        self.emit(Instr::nop().st_r0(false, false, 0));
    }

    // ========================================================================= Direct RAM Helpers
    // Convention: `PTR0` can be set to `0` to access any absolute RAM address `addr` directly via `IMM = addr`!
    // When `PTR0 == 0`:
    //   - `NOP || LOAD R1, [addr]` loads `RAM[addr]` into `R1` in 1 cycle (preserving `R0`, `R3`, `R4`, `IDX`!).
    //   - `EQ_STEP || LOAD R2, [addr]` loads `RAM[addr]` into `R2` in 1 cycle (clobbers `R0`, preserves `R3`, `R4`, `IDX`!).
    //   - `NOP || STORE R0, [addr]` stores `R0` to `RAM[addr]` in 1 cycle (preserving `R0`, `R1`, `R2`, `R3`, `R4`, `IDX`!).

    /// Load `RAM[addr]` into `R1` assuming `PTR0 == 0`. Preserves `R0, R2, R3, R4, IDX`.
    #[inline]
    pub fn ld_r1_abs(&mut self, addr: usize) {
        self.emit(Instr::nop().ld_r1(false, false, addr as u64));
    }

    /// Load `RAM[addr]` into `R2` assuming `PTR0 == 0` (when `R0` is dead!). Clobbers `R0`.
    #[inline]
    pub fn ld_r2_abs_clobber_r0(&mut self, addr: usize) {
        self.emit(Instr::eq_step().ld_r2(false, false, addr as u64));
    }

    /// Store `R0` into `RAM[addr]` assuming `PTR0 == 0`. Preserves all regs.
    #[inline]
    pub fn st_r0_abs(&mut self, addr: usize) {
        self.emit(Instr::nop().st_r0(false, false, addr as u64));
    }

    /// Load `RAM[addr]` into `R0` assuming `PTR0 == 0`. Clobbers `R1, R2`. (3 cycles)
    #[inline]
    pub fn ld_r0_abs(&mut self, addr: usize) {
        self.ld_r2_abs_clobber_r0(RAM_ZERO);
        self.ld_r1_abs(addr);
        self.emit(Instr::new(Op::Add));
    }

    /// Compute `RAM[dst] = RAM[a] + RAM[b]` assuming `PTR0 == 0`. (4 cycles)
    #[inline]
    pub fn add_abs(&mut self, dst: usize, a: usize, b: usize) {
        self.ld_r2_abs_clobber_r0(b);
        self.ld_r1_abs(a);
        self.emit(Instr::new(Op::Add));
        self.st_r0_abs(dst);
    }

    /// Compute `RAM[dst] = RAM[a] - RAM[b]` assuming `PTR0 == 0`. (4 cycles)
    #[inline]
    pub fn sub_abs(&mut self, dst: usize, a: usize, b: usize) {
        self.ld_r2_abs_clobber_r0(b);
        self.ld_r1_abs(a);
        self.emit(Instr::new(Op::Sub));
        self.st_r0_abs(dst);
    }

    /// Compute `RAM[dst] = RAM[a] * RAM[b]` assuming `PTR0 == 0`. (4 cycles)
    #[inline]
    pub fn mul_abs(&mut self, dst: usize, a: usize, b: usize) {
        self.ld_r2_abs_clobber_r0(b);
        self.ld_r1_abs(a);
        self.emit(Instr::new(Op::Mul));
        self.st_r0_abs(dst);
    }

    /// Compute `RAM[dst] = (imm, 0, 0)` assuming `PTR0 == 0`. (2 cycles)
    #[inline]
    pub fn set_const_abs(&mut self, dst: usize, val: F) {
        self.emit(Instr::set_r0(val));
        self.st_r0_abs(dst);
    }

    /// Assert `RAM[a] == RAM[b]` assuming `PTR0 == 0`. (4 cycles)
    #[inline]
    pub fn assert_eq_abs(&mut self, a: usize, b: usize) {
        self.ld_r2_abs_clobber_r0(b);
        self.ld_r1_abs(a);
        self.emit(Instr::new(Op::Sub));
        self.emit(Instr::assert_zero());
    }

    /// Assert `RAM[a] == 0` assuming `PTR0 == 0`. (4 cycles)
    #[inline]
    pub fn assert_zero_abs(&mut self, a: usize) {
        self.ld_r0_abs(a);
        self.emit(Instr::assert_zero());
    }

    /// Copy `R0` into `R3` while preserving `R5..R7`? No, `ROT_6` rotates `(R0,R3,R4,R5,R6,R7)`.
    /// Move `R0 -> R3` (clobbers `R0, R4..R7` via 1 `ROT_6`, useful when sponge isn't live).
    #[inline]
    pub fn rot6(&mut self) {
        self.emit(Instr::new(Op::Rot6));
    }

    // ========================================================================= Overwrite-Mode RATE=9 Sponge Macros
    //
    // Overwrite-Mode `DM-GL16` (`RATE = 9, CAP = 7` = 448-bit capacity):
    //   State `S[0..15]` = `(R0, R1, R2, R3, R4, IDX)`.
    //   Capacity `S[9..15]` = `(R3, R4, IDX)` is NEVER touched by `ADV_EF`, `LOAD`, `STORE`, `ALU`, `SET_R0`!
    //   Every absorb overwrites `S[0..8] = (v0, v1, v2)` and calls `PERM_START` (6 rows)!
    //   After `PERM_START`: `S_out[0..2] = R0`, `S_out[3..5] = R1`, `S_out[6..8] = R2`.
    //
    // Convention for saving/restoring the 7-F capacity `S[9..15]` (`R3, R4, IDX`):
    //   During arithmetic phases (`AIR`, `BF_STEP`, `MERKLE3_STEP`, etc.), `R3, R4, IDX` may be needed.
    //   Note `IDX` (`S[15]`) is ONLY modified by `SET_SCALAR(IDX)`, `PUB_CONSUME`, and `PERM_START`!
    //   And `R3, R4` are ONLY modified by `ROT_6` and `PERM_START`!
    //   So during ALL pure `ALU` + `EQ_STEP` + `RAM` arithmetic (like GKR4, ZC, Shift, WHIR SC),
    //   `R3, R4, IDX` NEVER EVEN NEED TO BE SAVED OR RESTORED!!
    //   Only before `BF_STEP` (which uses `R3`) or `MERKLE3_STEP` (which overwrites `S[0..15]`)
    //   do we save `(R3, R4, IDX)` — and we can just save `S[9..15]` by storing `(R0, R1, R2)`?
    //   Even cleaner: save `S[0..15]` (`R0, R1, R2, R3, R4` + `IDX` via 6 `ROT_6`s? Wait: `IDX` is a single F!).
    //   To save `S[9..15]` (when `S` needs to survive `MERKLE3_STEP`):
    //   Wait: in `L1` WHIR verification, EVERY round finishes ALL FS squeezes (including `q_indices` and `gamma_r`)
    //   BEFORE running ANY `MERKLE3_STEP` or `BF_STEP`!!
    //   Wait: `R3, R4, IDX` STILL need to survive from Round `r`'s FS squeezes into Round `r+1`'s FS absorbs!
    //   Let's write `save_cap7(slot_r3, slot_r4, slot_idx)` and `restore_cap7(...)` cleanly!
    //   Wait: how do you save `IDX` (`S[15]`) into RAM?!
    //   HOLD ON!! Look at `SPEC.md`: `IDX` is `col[15]` — there is NO instruction to copy `IDX` to `R0`!!
    //   Check `SPEC.md` Section 3 & 4!
    //   `IDX` (`S[15]`) is read ONLY by `PERM_START`, `DM_ABSORB`, `PUB_CONSUME`!
    //   `IDX` is NEVER touched by `BF_STEP`, `EQ_STEP`, `ALU`, `LOAD`, `STORE`, `MERKLE3_STEP`!!
    //   WAIT A SECOND!! CHECK `MERKLE3_STEP`!!
    //   In `MERKLE3_STEP`, `S_next = perm([c0, c1, c2, DOMAIN_NODE_3])`, WHICH OVERWRITES `S[15]` (`IDX`)!!
    //   SO YOU CANNOT SAVE `S[15]` (`IDX`) ACROSS A `MERKLE3_STEP`!!
    //   **WHOA!! WHAT A CATCH!!**
    //   Check `SPEC.md` Section 3:
    //   - After `MERKLE3_STEP`, `S[15]` (`IDX`) is overwritten by the 16th lane of `compress3`'s permutation output!
    //   - Therefore, in a `RecCPU` program that runs `MERKLE3_STEP`s, you MUST EITHER:
    //     (a) Run ALL `L1` Fiat-Shamir squeezes (GKR4 + ZC + Shift + ALL 4 WHIR rounds + all `q_indices` + all `gammas` + `a_final`) **IN PHASE 1** (keeping the FS sponge alive in `S[9..15]` continuously with ZERO `MERKLE3_STEP`s and ZERO `BF_STEP`s!!), AND THEN run ALL `MERKLE3_STEP`s + `BF_STEP`s + `eval_eq`s **IN PHASE 2**!!
    //     **OMG!! YES!!**
    //     STOP AND REALIZE HOW CLEAN THAT IS!!
    //     In Phase 1 (Transcript Replay):
    //       - `PUB_CONSUME` runs FIRST (`idx = 0..15`, emitting all 16 public words and storing them in RAM!).
    //       - Then `Gl16Rate9Transcript` runs CONTINUOUSLY through GKR4 -> ZC -> Shift -> WHIR R0 -> R1 -> R2 -> R3 -> Final SC -> ALL PoWs -> ALL `q0..q3` query index extractions!
    //       - `R3, R4, IDX` (`S[9..15]`) NEVER GET SAVED OR RESTORED EVEN ONCE!! ZERO `ROT_6`s!! ZERO `cap` saves!!
    //       - We save `r_leaf`, `r_zc`, `r_sh`, `alphas`, `ood_z`, `gammas`, `q_indices`, `rt0..rt3`, `a_final`, `col_eval`, `next_eval`, `whir_claim` in RAM!
    //     In Phase 2 (AIR + Shift + Merkle3 + Leaf Hash + BF_STEP + eval_eq + Terminal Check):
    //       - FS sponge is DONE! `S[0..15]` is 100% FREE for `MERKLE3_STEP` and leaf hashing!
    //       - `R3` is 100% FREE for `BF_STEP`!
    //       - ZERO conflict between FS sponge `S[9..15]` and `MERKLE3_STEP` / `BF_STEP`!!

    /// Overwrite-Mode `RATE = 9` absorb of **3 new witness EFs** `(v0, v1, v2)`:
    /// Stores `v0 -> RAM[ptr0 + 0]`, `v1 -> RAM[ptr0 + 1]`, `v2 -> RAM[ptr0 + 2]`,
    /// sets `R0 = v0, R1 = v1, R2 = v2` (preserving `S[9..15] = (R3, R4, IDX)`!),
    /// and executes `PERM_START` (6 rows)!
    /// Total: **12 rows, 7 ROM instructions**, 100% sound (zero unconstrained advice!).
    /// Note: `ADV_EF` advice order MUST be: `[v1, v2, v0]`!
    /// If `inc_ptr0_by_3` is true, increments `PTR0` by `+3` (`PTR0_next = PTR0 + 3`) at zero extra rows!
    pub fn r9_absorb3_adv_store(&mut self, use_ptr1: bool, inc_by_3: bool) {
        if inc_by_3 {
            // Pointer offsets adjusted as ptr increments:
            // ptr starts at p:
            //   1. ADV_EF                           -> R0 = v1
            //   2. ADV_EF || STORE [ptr + 1] (inc)  -> RAM[p+1] = v1, ptr = p+1, R0 = v2
            //   3. NOP    || STORE [ptr + 1] (inc)  -> RAM[p+2] = v2, ptr = p+2
            //   4. ADV_EF || LOAD R2, [ptr + 0]     -> R2 = RAM[p+2] = v2, R0 = v0
            //   5. NOP    || STORE [ptr - 2] (inc)  -> RAM[p+0] = v0, ptr = p+3
            //   6. NOP    || LOAD R1, [ptr - 2]     -> R1 = RAM[p+1] = v1
            //   7. PERM_START
            self.emit(Instr::adv_ef());
            self.emit(Instr::adv_ef().st_r0(use_ptr1, true, 1));
            self.emit(Instr::nop().st_r0(use_ptr1, true, 1));
            self.emit(Instr::adv_ef().ld_r2(use_ptr1, false, 0));
            self.emit(Instr::nop().st_r0(use_ptr1, true, P - 2));
            self.emit(Instr::nop().ld_r1(use_ptr1, false, P - 2));
            self.emit(Instr::new(Op::PermStart));
        } else {
            // Fixed offsets `[ptr + 0], [ptr + 1], [ptr + 2]`, ptr unchanged:
            self.emit(Instr::adv_ef());
            self.emit(Instr::adv_ef().st_r0(use_ptr1, false, 1));
            self.emit(Instr::nop().st_r0(use_ptr1, false, 2));
            self.emit(Instr::adv_ef().ld_r2(use_ptr1, false, 2));
            self.emit(Instr::nop().st_r0(use_ptr1, false, 0));
            self.emit(Instr::nop().ld_r1(use_ptr1, false, 1));
            self.emit(Instr::new(Op::PermStart));
        }
    }

    /// Overwrite-Mode `RATE = 9` absorb of **2 new witness EFs** `(v0, v1)` + `0` in `R2`:
    /// Stores `v0 -> RAM[ptr + 0]`, `v1 -> RAM[ptr + 1]` (or `[base_off + 0/1]` when `PTR0 == 0`),
    /// sets `R0 = v0, R1 = v1, R2 = 0`, and executes `PERM_START`!
    /// Requires `PTR1 == 0` (to load `RAM_ZERO` via `use_ptr1 = true`) OR `use_ptr1 == false` with `PTR0 == 0`.
    /// Total: **11 rows, 6 ROM instructions**!
    /// Note: `ADV_EF` advice order MUST be: `[v1, v0]`!
    pub fn r9_absorb2_adv_store_abs(&mut self, dst0: usize, dst1: usize) {
        // Assumes PTR0 == 0!
        self.emit(Instr::adv_ef()); // R0 = v1
        self.emit(Instr::nop().st_r0(false, false, dst1 as u64)); // RAM[dst1] = v1
        self.emit(Instr::adv_ef().ld_r2(false, false, RAM_ZERO as u64)); // R2 = 0, R0 = v0
        self.emit(Instr::nop().st_r0(false, false, dst0 as u64)); // RAM[dst0] = v0
        self.emit(Instr::nop().ld_r1(false, false, dst1 as u64)); // R1 = v1
        self.emit(Instr::new(Op::PermStart));
    }

    /// Overwrite-Mode `RATE = 9` absorb of **2 new witness EFs** `(v0, v1)` + `0` in `R2` at `[PTR0 + 0/1]`,
    /// assuming `PTR1 == 0` (so `[PTR1 + RAM_ZERO]` is zero). Increments `PTR0` by `+2` if `inc_by_2`.
    /// `ADV_EF` advice order: `[v1, v0]`.
    pub fn r9_absorb2_adv_store_ptr0(&mut self, inc_by_2: bool) {
        if inc_by_2 {
            self.emit(Instr::adv_ef()); // R0 = v1
            self.emit(Instr::nop().st_r0(false, true, 1)); // RAM[p+1] = v1, ptr0 = p+1
            self.emit(Instr::adv_ef().ld_r2(true, false, RAM_ZERO as u64)); // R2 = 0, R0 = v0
            self.emit(Instr::nop().st_r0(false, true, P - 1)); // RAM[p+0] = v0, ptr0 = p+2
            self.emit(Instr::nop().ld_r1(false, false, P - 1)); // R1 = RAM[p+1] = v1
            self.emit(Instr::new(Op::PermStart));
        } else {
            self.emit(Instr::adv_ef()); // R0 = v1
            self.emit(Instr::nop().st_r0(false, false, 1)); // RAM[p+1] = v1
            self.emit(Instr::adv_ef().ld_r2(true, false, RAM_ZERO as u64)); // R2 = 0, R0 = v0
            self.emit(Instr::nop().st_r0(false, false, 0)); // RAM[p+0] = v0
            self.emit(Instr::nop().ld_r1(false, false, 1)); // R1 = RAM[p+1] = v1
            self.emit(Instr::new(Op::PermStart));
        }
    }

    /// Overwrite-Mode `RATE = 9` absorb of **1 new witness EF** `v0` + `0, 0` in `R1, R2`:
    /// Stores `v0 -> RAM[dst]` (assuming `PTR0 == 0`), sets `R0 = v0, R1 = 0, R2 = 0`, executes `PERM_START`!
    /// Total: **9 rows, 4 ROM instructions** (or **8 rows, 3 instrs** if `dst` is `None`!).
    /// `ADV_EF` advice order: `[v0]`.
    pub fn r9_absorb1_adv_abs(&mut self, dst: Option<usize>) {
        // Assumes PTR0 == 0!
        self.emit(Instr::adv_ef().ld_r2(false, false, RAM_ZERO as u64)); // R2 = 0, R0 = v0
        if let Some(d) = dst {
            self.emit(Instr::nop().st_r0(false, false, d as u64)); // RAM[d] = v0
        }
        self.emit(Instr::nop().ld_r1(false, false, RAM_ZERO as u64)); // R1 = 0
        self.emit(Instr::new(Op::PermStart));
    }

    /// Overwrite-Mode `RATE = 9` absorb of **1 new witness EF** `v0` at `[PTR0]` (optionally `PTR0++`),
    /// assuming `PTR1 == 0` for `RAM_ZERO`. Total: **9 rows, 4 ROM instructions**!
    pub fn r9_absorb1_adv_ptr0(&mut self, inc_ptr0: bool) {
        self.emit(Instr::adv_ef().ld_r2(true, false, RAM_ZERO as u64)); // R2 = 0, R0 = v0
        self.emit(Instr::nop().st_r0(false, inc_ptr0, 0)); // RAM[ptr0] = v0
        self.emit(Instr::nop().ld_r1(true, false, RAM_ZERO as u64)); // R1 = 0
        self.emit(Instr::new(Op::PermStart));
    }

    /// Overwrite-Mode `RATE = 9` absorb of **3 ALREADY-IN-RAM EFs** `(RAM[a0], RAM[a1], RAM[a2])`
    /// assuming `PTR0 == 0`. Preserves `S[9..15] = (R3, R4, IDX)`.
    /// Total: **11 rows, 6 ROM instructions**!
    pub fn r9_absorb3_ram_abs(&mut self, a0: usize, a1: usize, a2: usize) {
        self.ld_r2_abs_clobber_r0(RAM_ZERO); // R2 = 0
        self.ld_r1_abs(a0); // R1 = v0
        self.emit(Instr::new(Op::Add).ld_r2(false, false, a2 as u64)); // R0 = v0 + 0 = v0, R2 = v2!
        self.ld_r1_abs(a1); // R1 = v1!
        self.emit(Instr::new(Op::PermStart));
    }

    /// Overwrite-Mode `RATE = 9` absorb of **1 ALREADY-IN-RAM EF** `RAM[a0]` + `0, 0`
    /// assuming `PTR0 == 0`. Preserves `S[9..15]`.
    /// Total: **10 rows, 5 ROM instructions**!
    pub fn r9_absorb1_ram_abs(&mut self, a0: usize) {
        self.ld_r2_abs_clobber_r0(RAM_ZERO); // R2 = 0
        self.ld_r1_abs(a0); // R1 = v0
        self.emit(Instr::new(Op::Add).ld_r1(false, false, RAM_ZERO as u64)); // R0 = v0, R1 = 0!
        self.emit(Instr::new(Op::PermStart));
    }

    // ========================================================================= Sound RANGE_36 Helpers

    /// Check `R0[0] == 0` REGARDLESS of `R0[1], R0[2]`!
    /// Uses `RANGE_36(R0)` AND `RANGE_36(-R0)`: since `2^36 + 2^36 << P`, `x < 2^36 && (-x mod P) < 2^36 <=> x == 0`!
    /// Requires `PTR0 == 0`. Clobbers `R0, R1, R2`. (5 cycles!)
    pub fn assert_r0_lane0_zero(&mut self) {
        self.emit(Instr::new(Op::Range36));
        self.ld_r1_abs(RAM_ZERO);
        // R0 -> need -R0; store R0? No, use a scratch slot!
        // Caller should use `assert_ram_lane0_zero(addr)` or pass scratch slot.
        unreachable!("Use assert_ram_lane0_zero(addr) instead")
    }

    /// Assert `RAM[addr][0] == 0` (regardless of lanes 1 & 2!), assuming `PTR0 == 0`.
    /// Clobbers `R0, R1, R2`. (7 cycles!)
    pub fn assert_ram_lane0_zero(&mut self, addr: usize) {
        // R0 = RAM[addr]
        self.ld_r0_abs(addr);
        self.emit(Instr::new(Op::Range36)); // RAM[addr][0] < 2^36
        // R0 = 0 - RAM[addr]
        self.ld_r2_abs_clobber_r0(addr);
        self.ld_r1_abs(RAM_ZERO);
        self.emit(Instr::new(Op::Sub));
        self.emit(Instr::new(Op::Range36)); // (-RAM[addr][0] mod P) < 2^36 => lane 0 == 0!
    }

    /// Soundly verify `0 <= RAM[addr][0] < 2^bits` (`1 <= bits <= 36`, `PTR0 == 0`).
    /// For `bits == 36`: 1 `RANGE_36`.
    /// For `bits < 36`: checks `x < 2^36` AND `2^{36-bits} * x < 2^36`!
    /// Wait: `2^{36-bits} * x` can wrap mod `P` if `36 - bits + 36 >= 64` (i.e. `bits <= 8`)!
    /// For `bits >= 9`: `(2^{36-bits}) * (2^{36} - 1) < 2^{72 - 9} = 2^{63} < P` (100% wrap-free!).
    /// For `bits <= 8`: does two shifts (`2^{27} * x < 2^{36}` => `x < 2^9`, then `2^{36-bits} * x < 2^{36}` => `x < 2^{bits}`, max `< 2^{44} < P`, 100% wrap-free!).
    pub fn assert_ram_lane0_lt_pow2(&mut self, addr: usize, bits: u32) {
        assert!((1..=36).contains(&bits));
        self.ld_r0_abs(addr);
        self.emit(Instr::new(Op::Range36));
        if bits == 36 {
            return;
        }
        if bits <= 8 {
            // First tighten x < 2^9 (shift by 27: 2^27 * 2^36 = 2^63 < P)
            self.emit(Instr::set_r0(F(1u64 << 27)));
            self.ld_r1_abs(addr);
            // wait: need MUL(RAM[addr], 2^27) -> put 2^27 in RAM? No, set_r0 puts it in R0!
            // Better: use MUL? We only have R1 * R2. Let's use a scratch slot or caller passes scratch!
            unreachable!("Use assert_ram_lane0_lt_pow2_with_tmp(addr, bits, tmp)")
        }
        unreachable!("Use assert_ram_lane0_lt_pow2_with_tmp(addr, bits, tmp)")
    }

    /// Soundly verify `0 <= RAM[addr][0] < 2^bits` (`1 <= bits <= 36`, `PTR0 == 0`), using `tmp` RAM slot.
    pub fn assert_ram_lane0_lt_pow2_with_tmp(&mut self, addr: usize, bits: u32, tmp: usize) {
        assert!((1..=36).contains(&bits));
        self.ld_r0_abs(addr);
        self.emit(Instr::new(Op::Range36));
        if bits == 36 {
            return;
        }
        if bits <= 8 {
            // Step 1: prove x < 2^9 via 2^27 * x < 2^36 (2^27 * (2^36-1) < 2^63 < P)
            self.set_const_abs(tmp, F(1u64 << 27));
            self.ld_r2_abs_clobber_r0(tmp);
            self.ld_r1_abs(addr);
            self.emit(Instr::new(Op::Mul));
            self.emit(Instr::new(Op::Range36));
        }
        // Step 2: prove x < 2^bits via 2^{36-bits} * x < 2^36 (max < 2^63 < P)
        let shift = 36 - bits;
        self.set_const_abs(tmp, F(1u64 << shift));
        self.ld_r2_abs_clobber_r0(tmp);
        self.ld_r1_abs(addr);
        self.emit(Instr::new(Op::Mul));
        self.emit(Instr::new(Op::Range36));
    }

    /// Soundly verify top-`bits`-zero PoW on `R0[0]` (`0 <= R0[0] < 2^{64 - bits}`),
    /// where `R0` is the permutation output `S[0..2]` (currently in `R0`), `PTR0 == 0`.
    /// Stores `R0` into `tmp_s0`, checks `tmp_s0[0] < 2^{64 - bits}`!
    /// - For `bits >= 28`: `64 - bits <= 36`, so 1 single `assert_ram_lane0_lt_pow2_with_tmp`!
    /// - For `bits < 28` (e.g. `dev8`): splits `S[0] = lo + 2^{32} * hi` with `lo < 2^{32}` and `hi < 2^{32 - bits}`
    ///   (max `lo + 2^{32}*hi < 2^{64-bits} <= 2^{63} < P`, 100% wrap-free!).
    ///   Consumes 2 `ADV_EF` values `[lo, hi]` ONLY when `bits < 28`!
    pub fn assert_r0_lane0_pow(&mut self, bits: u32, tmp_s0: usize, tmp1: usize, tmp2: usize) {
        if bits == 0 {
            return;
        }
        self.st_r0_abs(tmp_s0);
        if bits >= 28 {
            self.assert_ram_lane0_lt_pow2_with_tmp(tmp_s0, 64 - bits, tmp1);
        } else {
            // Split S[0] = lo + 2^32 * hi (lo < 2^32, hi < 2^{32 - bits})
            // 1. Load lo via ADV_EF, store tmp1, check lo[0] < 2^32
            self.emit(Instr::adv_ef());
            self.st_r0_abs(tmp1);
            self.assert_ram_lane0_lt_pow2_with_tmp(tmp1, 32, tmp2);
            // 2. Load hi via ADV_EF, store tmp2, check hi[0] < 2^{32 - bits}
            // Wait: reuse tmp1? We still need lo in tmp1! Use tmp2 for hi, wait we need 3rd tmp for shift const.
            // Let's compute diff = S[0] - lo first, store into tmp_s0 (overwrite), freeing tmp1!
            self.sub_abs(tmp_s0, tmp_s0, tmp1); // tmp_s0[0] = S[0] - lo
            self.emit(Instr::adv_ef()); // R0 = hi
            self.st_r0_abs(tmp2); // tmp2 = hi
            self.assert_ram_lane0_lt_pow2_with_tmp(tmp2, 32 - bits, tmp1);
            // Check tmp_s0[0] == 2^32 * tmp2[0]:
            self.set_const_abs(tmp1, F(1u64 << 32));
            self.mul_abs(tmp1, tmp1, tmp2); // tmp1 = 2^32 * hi
            self.sub_abs(tmp_s0, tmp_s0, tmp1); // tmp_s0[0] = S[0] - lo - 2^32*hi
            self.assert_ram_lane0_lane0_zero_helper(tmp_s0);
        }
    }

    #[inline]
    fn assert_ram_lane0_lane0_zero_helper(&mut self, addr: usize) {
        self.assert_ram_lane0_zero(addr);
    }

    // ========================================================================= Pipelined `BF_STEP` Butterfly Stages

    /// Emit one butterfly stage of `pairs` pairs:
    ///   Input at `src_addr[0..2*pairs]`, output at `dst_addr[0..pairs]`,
    ///   with `R3` ALREADY holding `alpha_s * y_base_inv`, and `rots.len() == pairs`!
    ///   If `store_final_to_dst` is `false` (for `pairs == 1`), leaves the result in `R0` without storing!
    ///   Clobbers `R0, R1, R2, PTR0, PTR1`. Preserves `R3`.
    ///   Row count: `2 + 3*pairs - 1 = 3*pairs + 1` rows (or `3` rows when `pairs == 1 && !store_final_to_dst`)!
    pub fn emit_bf_stage(
        &mut self,
        src_addr: usize,
        dst_addr: usize,
        rots: &[F],
        store_final_to_dst: bool,
    ) {
        let pairs = rots.len();
        assert!(pairs >= 1);
        self.emit(Instr::set_ptr0(src_addr as u64));
        if store_final_to_dst {
            self.emit(Instr::set_ptr1(dst_addr as u64));
        }
        // Preload pair 0 into R1, R2
        self.emit(Instr::nop().ld_r1(false, true, 0)); // R1 = src[0], ptr0 = src+1
        self.emit(Instr::eq_step().ld_r2(false, true, 0)); // R2 = src[1], ptr0 = src+2

        for (m, &rot) in rots.iter().enumerate() {
            let is_last = m + 1 == pairs;
            if !is_last {
                // Compute R0 = bf(R1, R2, R3*rot) AND preload next R1 = src[2m+2], ptr0++
                self.emit(Instr::bf_step(rot).ld_r1_keep_imm(false, true));
                // Store R0 -> dst[m], ptr1++
                self.emit(Instr::nop().st_r0(true, true, 0));
                // Preload next R2 = src[2m+3], ptr0++ (R0 is dead)
                self.emit(Instr::eq_step().ld_r2(false, true, 0));
            } else {
                // Last pair: compute R0 = bf(R1, R2, R3*rot)
                self.emit(Instr::bf_step(rot));
                if store_final_to_dst {
                    self.emit(Instr::nop().st_r0(true, true, 0));
                }
            }
        }
    }
}
