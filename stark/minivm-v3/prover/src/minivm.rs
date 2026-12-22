#![allow(dead_code)]
//! MiniVM-v3: the G1 register VM of minivm-v2 with SHR2 constrained to exact floor division.
//!
//! Geometry:
//!   - 128 rows (`LOG_ROWS = 7`): rows 0..63 = 64 VM cycles, rows 64..127 = blinding rows
//!   - 54 opened columns: the 32 columns of minivm-v2 plus 22 digit columns (`N_DIG`)
//!   - 11 shifted columns (r0..r7, pc, clk, halted)
//!   - 84 constraints, zerocheck degree 8 as before
//!
//! SHR2 rows (op = 11), with d = src - 4*res and digits x_0..x_21, bit b = is_zero:
//!   1. 6*aux + (d - 1)(d - 2)(d - 3) = 0 and aux*d = 0  =>  d = 0 with aux = 1, or d in {1, 2, 3} with aux = 0
//!   2. every x_i in {-3..3} (on every row)              =>  0 <= S7 = sum 7^i*(x_i + 3) <= 7^22 - 1
//!   3. res = S7 + b*(SHR_WB + aux),  SHR_WB = Q - 7^22,  Q = (p - 1)/4
//!      As integers the right side is at most Q - 1 + aux: res <= Q - 1, or res <= Q when d = 0.
//!      Hence 4*res + d <= 4Q = p - 1 has no wrap and res = floor(src/4), for every src in [0, p).

use crate::field::{EF, F, P};
use crate::sha256::sha256;

pub const LOG_STEPS: usize = 6;
pub const N_STEPS: usize = 1 << LOG_STEPS; // 64 active VM cycles (rows 0..63)
pub const LOG_ROWS: usize = 7;
pub const N_ROWS: usize = 1 << LOG_ROWS;   // 128 total rows (64 active + 64 B2 random blinding)
pub const LOG_COLS: usize = 5;
pub const N_MAIN: usize = 1 << LOG_COLS;   // 32 columns of minivm-v2
pub const N_DIG: usize = 22;               // base-7 digits (centred, -3..3) of the SHR2 quotient
pub const N_COLS: usize = N_MAIN + N_DIG;  // 54 opened columns
pub const POW7_22: u64 = 3_909_821_048_582_988_049; // 7^22
pub const SHR_Q: u64 = (P - 1) / 4;        // 2^62 - 2^30
pub const SHR_WB: u64 = SHR_Q - POW7_22; // weight of the extra bit (is_zero on SHR2 rows)
pub const N_NEXT: usize = 11;              // cols 0..11: r0..r7, pc, clk, halted
pub const NEXT_COLS: [usize; N_NEXT] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10];
pub const PROG_LEN: usize = 32;            // 32-instruction program ROM
pub const PROG_BYTES_LEN: usize = PROG_LEN * 2 + PROG_LEN * 8; // 64 + 256 = 320 B
pub const NUM_CONSTRAINTS: usize = 84;

// Opcodes (4-bit: 0..12 valid, 13..15 forbidden)
pub const OP_HALT: u8     = 0;
pub const OP_ADD: u8      = 1;
pub const OP_SUB: u8      = 2;
pub const OP_MUL: u8      = 3;
pub const OP_ADDI: u8     = 4;
pub const OP_MOV: u8      = 5;
pub const OP_MOVI: u8     = 6;
pub const OP_EQZ: u8      = 7;
pub const OP_JNZ: u8      = 8;
pub const OP_WIT: u8      = 9;
pub const OP_ASSERT_Z: u8 = 10;
pub const OP_SHR2: u8     = 11;
pub const OP_MIX: u8      = 12;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Instr {
    pub op: u8,
    pub dst: u8,
    pub src: u8,
    pub imm: u64,
}

impl Instr {
    pub const fn new(op: u8, dst: u8, src: u8, imm: u64) -> Self {
        Self { op, dst, src, imm }
    }
    pub const fn halt() -> Self { Self::new(OP_HALT, 0, 0, 0) }
    pub const fn add(dst: u8, src: u8) -> Self { Self::new(OP_ADD, dst, src, 0) }
    pub const fn sub(dst: u8, src: u8) -> Self { Self::new(OP_SUB, dst, src, 0) }
    pub const fn mul(dst: u8, src: u8) -> Self { Self::new(OP_MUL, dst, src, 0) }
    pub const fn addi(dst: u8, imm: u64) -> Self { Self::new(OP_ADDI, dst, 0, imm) }
    pub const fn mov(dst: u8, src: u8) -> Self { Self::new(OP_MOV, dst, src, 0) }
    pub const fn movi(dst: u8, imm: u64) -> Self { Self::new(OP_MOVI, dst, 0, imm) }
    pub const fn eqz(dst: u8, src: u8) -> Self { Self::new(OP_EQZ, dst, src, 0) }
    pub const fn jnz(src: u8, target_pc: u64) -> Self { Self::new(OP_JNZ, 0, src, target_pc) }
    pub const fn wit(dst: u8) -> Self { Self::new(OP_WIT, dst, 0, 0) }
    pub const fn assert_z(src: u8) -> Self { Self::new(OP_ASSERT_Z, 0, src, 0) }
    pub const fn shr2(dst: u8, src: u8) -> Self { Self::new(OP_SHR2, dst, src, 0) }
    pub const fn mix(dst: u8, src: u8, imm: u64) -> Self { Self::new(OP_MIX, dst, src, imm) }

    #[inline(always)]
    pub fn ctl_u16(&self) -> u16 {
        debug_assert!(self.op <= 12 && self.dst < 8 && self.src < 8);
        (self.op as u16) | ((self.dst as u16) << 4) | ((self.src as u16) << 7)
    }
}

#[derive(Clone, Debug)]
pub struct Program {
    pub name: String,
    pub instrs: [Instr; PROG_LEN],
    pub ctl: [F; PROG_LEN],
    pub imm: [F; PROG_LEN],
    pub bytes: [u8; PROG_BYTES_LEN],
    pub hash: [u8; 32],
}

impl Program {
    pub fn from_slice(name: &str, code: &[Instr]) -> Self {
        assert!(code.len() <= PROG_LEN, "program exceeds {} instructions", PROG_LEN);
        let mut instrs = [Instr::halt(); PROG_LEN];
        for (i, &ins) in code.iter().enumerate() {
            assert!(ins.op <= 12, "invalid opcode {}", ins.op);
            assert!(ins.dst < 8 && ins.src < 8, "invalid reg index");
            assert!(ins.imm < P, "imm >= P");
            instrs[i] = ins;
        }
        let mut ctl = [F::ZERO; PROG_LEN];
        let mut imm = [F::ZERO; PROG_LEN];
        let mut bytes = [0u8; PROG_BYTES_LEN];
        for i in 0..PROG_LEN {
            let c = instrs[i].ctl_u16();
            ctl[i] = F(c as u64);
            imm[i] = F(instrs[i].imm);
            bytes[2 * i..2 * i + 2].copy_from_slice(&c.to_le_bytes());
            bytes[64 + 8 * i..64 + 8 * i + 8].copy_from_slice(&instrs[i].imm.to_le_bytes());
        }
        let hash = sha256(&bytes);
        Self { name: name.to_string(), instrs, ctl, imm, bytes, hash }
    }

    pub fn from_bytes(name: &str, raw: &[u8]) -> Result<Self, String> {
        if raw.len() != PROG_BYTES_LEN {
            return Err(format!("PROG_BYTES len {} != {}", raw.len(), PROG_BYTES_LEN));
        }
        let mut instrs = [Instr::halt(); PROG_LEN];
        for i in 0..PROG_LEN {
            let c = u16::from_le_bytes([raw[2 * i], raw[2 * i + 1]]);
            if c >= 1024 {
                return Err(format!("PROG_CTL[{}] = {} >= 1024", i, c));
            }
            let op = (c & 15) as u8;
            let dst = ((c >> 4) & 7) as u8;
            let src = ((c >> 7) & 7) as u8;
            if op > 12 {
                return Err(format!("PROG_CTL[{}] has forbidden opcode {}", i, op));
            }
            let im = u64::from_le_bytes(raw[64 + 8 * i..64 + 8 * i + 8].try_into().unwrap());
            if im >= P {
                return Err(format!("PROG_IMM[{}] >= P", i));
            }
            instrs[i] = Instr::new(op, dst, src, im);
        }
        Ok(Self::from_slice(name, &instrs))
    }
}

#[derive(Clone, Debug)]
pub struct PublicInputs {
    pub prog_hash: [u8; 32],
    pub state_in: [F; 4],
    pub state_out: [F; 4],
    pub ctx: [F; 4],
}

impl PublicInputs {
    /// Exact 128-byte statement absorbed into the initial Fiat-Shamir transcript:
    ///   PROG_HASH(32B) || STATE_IN(32B) || STATE_OUT(32B) || CTXB(32B)
    pub fn to_statement_bytes(&self) -> [u8; 128] {
        let mut out = [0u8; 128];
        out[0..32].copy_from_slice(&self.prog_hash);
        for k in 0..4 {
            out[32 + 8 * k..40 + 8 * k].copy_from_slice(&self.state_in[k].to_le_bytes());
            out[64 + 8 * k..72 + 8 * k].copy_from_slice(&self.state_out[k].to_le_bytes());
            out[96 + 8 * k..104 + 8 * k].copy_from_slice(&self.ctx[k].to_le_bytes());
        }
        out
    }
}

pub fn ctx_lanes_from_hash(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let mut v = 0u64;
        for i in (0..7).rev() {
            v = (v << 8) | (h[7 * k + i] as u64);
        }
        out[k] = F(v);
    }
    out
}

/// Program 1: Multi-Step Rollup Balance-Transfer & State-Transition Program (32 instrs, 53 cycles).
///   - STATE_IN  = [bal_A, bal_B, bal_C, state_root_in]
///   - Private witness (hidden by ZK): [amt1 (A->B), amt2 (B->C)]
///   - Enforces:
///       1) Exact conservation: bal_A' + bal_B' + bal_C' == bal_A + bal_B + bal_C
///       2) Non-negative 10-bit range checks [0, 1024) on amt1, amt2, bal_A' (via JNZ+SHR2 loop)
///       3) Non-negative 8-bit range check [0, 256) on bal_B' (via unrolled SHR2)
///       4) Goldilocks x^7 S-box sponge update of state_root_out absorbing all 3 post-balances
///   - STATE_OUT = [bal_A', bal_B', bal_C', state_root_out]
pub fn program_rollup_transfer() -> Program {
    let neg1 = P - 1;
    let code = [
        /* 00 */ Instr::add(7, 0),            // r7 = bal_A
        /* 01 */ Instr::add(7, 1),            // r7 = bal_A + bal_B
        /* 02 */ Instr::add(7, 2),            // r7 = S_in = bal_A + bal_B + bal_C
        /* 03 */ Instr::wit(4),               // r4 = amt1 (private witness: A -> B)
        /* 04 */ Instr::sub(0, 4),            // r0 = bal_A' = bal_A - amt1
        /* 05 */ Instr::add(1, 4),            // r1 = bal_B + amt1
        /* 06 */ Instr::wit(5),               // r5 = amt2 (private witness: B -> C)
        /* 07 */ Instr::sub(1, 5),            // r1 = bal_B' = bal_B + amt1 - amt2
        /* 08 */ Instr::add(2, 5),            // r2 = bal_C' = bal_C + amt2
        /* 09 */ Instr::sub(7, 0),            // r7 -= bal_A'
        /* 10 */ Instr::sub(7, 1),            // r7 -= bal_B'
        /* 11 */ Instr::sub(7, 2),            // r7 -= bal_C'
        /* 12 */ Instr::assert_z(7),          // assert conservation: S_in == S_out
        /* 13 */ Instr::mov(6, 0),            // r6 = copy of bal_A'
        /* 14 */ Instr::movi(7, 5),           // loop counter = 5 (5 * 2 = 10 bits: [0, 1024))
        /* 15 */ Instr::shr2(4, 4),           // range-check 2 bits of amt1
        /* 16 */ Instr::shr2(5, 5),           // range-check 2 bits of amt2
        /* 17 */ Instr::shr2(6, 6),           // range-check 2 bits of bal_A'
        /* 18 */ Instr::addi(7, neg1),        // r7 -= 1
        /* 19 */ Instr::jnz(7, 15),           // loop while r7 != 0
        /* 20 */ Instr::assert_z(4),          // assert amt1 in [0, 1024)
        /* 21 */ Instr::assert_z(5),          // assert amt2 in [0, 1024)
        /* 22 */ Instr::assert_z(6),          // assert bal_A' in [0, 1024)
        /* 23 */ Instr::shr2(6, 1),           // copy bal_B' & check bits 0..1
        /* 24 */ Instr::shr2(6, 6),           // check bits 2..3
        /* 25 */ Instr::shr2(6, 6),           // check bits 4..5
        /* 26 */ Instr::shr2(6, 6),           // check bits 6..7 -> bal_B' in [0, 256)
        /* 27 */ Instr::assert_z(6),          // assert bal_B' in [0, 256)
        /* 28 */ Instr::mix(3, 0, 0x101),     // state_root = (root + bal_A' + 0x101)^7 + root
        /* 29 */ Instr::mix(3, 1, 0x202),     // state_root = (root + bal_B' + 0x202)^7 + root
        /* 30 */ Instr::mix(3, 2, 0x303),     // state_root = (root + bal_C' + 0x303)^7 + root
        /* 31 */ Instr::halt(),
    ];
    Program::from_slice("rollup_transfer", &code)
}

/// Program 2: Iterated Fibonacci + Algebraic Product & x^7 Sponge Digest (12 instrs, 61 cycles for N=8).
///   - STATE_IN  = [F_0, F_1, N, init_digest]
///   - STATE_OUT = [F_N, F_{N+1}, F_N * F_{N+1}, digest(F_2..F_{N+1})]
pub fn program_fibonacci() -> Program {
    let neg1 = P - 1;
    let code = [
        /* 00 */ Instr::eqz(4, 2),            // r4 = (N == 0)
        /* 01 */ Instr::jnz(4, 9),            // if N == 0 skip loop
        /* 02 */ Instr::mov(4, 0),            // tmp = a
        /* 03 */ Instr::add(4, 1),            // tmp = a + b
        /* 04 */ Instr::mov(0, 1),            // a = b
        /* 05 */ Instr::mov(1, 4),            // b = tmp
        /* 06 */ Instr::mix(3, 1, 0x777),     // fold b into algebraic digest r3 via x^7
        /* 07 */ Instr::addi(2, neg1),        // N -= 1
        /* 08 */ Instr::jnz(2, 2),            // if N != 0 repeat
        /* 09 */ Instr::mov(2, 0),            // r2 = F_N
        /* 10 */ Instr::mul(2, 1),            // r2 = F_N * F_{N+1}
        /* 11 */ Instr::halt(),
    ];
    Program::from_slice("fibonacci_loop", &code)
}

/// Shift bijection T on rows 0..128:
///   - Witness half (row < 64):  (t, 0) -> ((t + 1) & 63, 0)
///   - Blinding half (row >= 64): (t, 1) -> ((t + 1) & 63, 1)
#[inline(always)]
pub fn shift_row(row: usize) -> usize {
    (row & 64) | ((row + 1) & 63)
}

/// Evaluate MLE of shift indicator T(x, y) for x, y in F_{p^3}^7:
///   T(x, y) = eq(x[6], y[6]) * inc6(x[0..6], y[0..6])
pub fn eval_shift_t(x: &[EF; LOG_ROWS], y: &[EF; LOG_ROWS]) -> EF {
    let mut acc = EF::ZERO;
    let mut carry = EF::ONE;
    for i in 0..LOG_STEPS {
        let xi = x[i];
        let yi = y[i];
        let omx = EF::ONE.sub(xi);
        let omy = EF::ONE.sub(yi);
        let eqi = xi.mul(yi).add(omx.mul(omy));
        acc = acc.mul(eqi).add(carry.mul(omx).mul(yi));
        carry = carry.mul(xi).mul(omy);
    }
    let x6 = x[6];
    let y6 = y[6];
    let eq6 = x6.mul(y6).add(EF::ONE.sub(x6).mul(EF::ONE.sub(y6)));
    eq6.mul(acc.add(carry))
}

/// Build table `T_tab[y] = T(r_zc, y)` for y in 0..128 in O(128).
pub fn build_shift_t_table(r_zc: &[EF; LOG_ROWS]) -> Vec<EF> {
    let mut eq_r = vec![EF::ZERO; N_ROWS];
    eq_r[0] = EF::ONE;
    for b in 0..LOG_ROWS {
        let rb = r_zc[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = eq_r[i];
            eq_r[i] = v.mul(om);
            eq_r[i + half] = v.mul(rb);
        }
    }
    let mut tab = vec![EF::ZERO; N_ROWS];
    for x in 0..N_ROWS {
        tab[shift_row(x)] = eq_r[x];
    }
    tab
}

/// Execute `prog` starting from `state_in` with private witness queue `witnesses`,
/// producing the 32x128 column-major execution trace `trace[col * 128 + row]` and final `state_out`.
/// Rows 64..127 (B2 blinding half) are initialized to 0 and filled with uniform randomizers in Tree0Data.
pub fn execute_trace(
    prog: &Program,
    state_in: [F; 4],
    witnesses: &[F],
) -> Result<(Vec<F>, [F; 4], usize), String> {
    let mut trace = vec![F::ZERO; N_COLS * N_ROWS];
    let mut regs = [F::ZERO; 8];
    for k in 0..4 {
        regs[k] = state_in[k];
    }
    let mut pc: usize = 0;
    let mut halted: bool = false;
    let mut wit_cursor: usize = 0;
    let mut halt_cycle: Option<usize> = None;

    for t in 0..N_STEPS {
        if pc >= PROG_LEN {
            return Err(format!("pc {} out of bounds at cycle {}", pc, t));
        }
        let ins = prog.instrs[pc];
        if halted && ins.op != OP_HALT {
            return Err(format!("halted on non-HALT op {} at cycle {}", ins.op, t));
        }
        let val_dst = regs[ins.dst as usize];
        let val_src = regs[ins.src as usize];
        let imm = F(ins.imm);

        let res;
        let mut aux = F::ZERO;
        let mut is_zero = F::ZERO;
        let mut next_pc = pc + 1;
        let mut next_halted = halted;

        match ins.op {
            OP_HALT => {
                if halt_cycle.is_none() {
                    halt_cycle = Some(t);
                }
                res = val_dst;
                next_pc = pc;
                next_halted = true;
            }
            OP_ADD => {
                res = val_dst.add(val_src);
            }
            OP_SUB => {
                res = val_dst.sub(val_src);
            }
            OP_MUL => {
                res = val_dst.mul(val_src);
            }
            OP_ADDI => {
                res = val_dst.add(imm);
            }
            OP_MOV => {
                res = val_src;
            }
            OP_MOVI => {
                res = imm;
            }
            OP_EQZ => {
                if val_src.0 == 0 {
                    is_zero = F::ONE;
                    aux = F::ZERO;
                } else {
                    is_zero = F::ZERO;
                    aux = val_src.inv();
                }
                res = is_zero;
            }
            OP_JNZ => {
                if val_src.0 == 0 {
                    is_zero = F::ONE;
                    aux = F::ZERO;
                    next_pc = pc + 1;
                } else {
                    is_zero = F::ZERO;
                    aux = val_src.inv();
                    next_pc = ins.imm as usize;
                }
                res = val_dst;
            }
            OP_WIT => {
                if wit_cursor >= witnesses.len() {
                    return Err(format!("WIT underflow at cycle {}", t));
                }
                res = witnesses[wit_cursor];
                wit_cursor += 1;
            }
            OP_ASSERT_Z => {
                if val_src.0 != 0 {
                    return Err(format!("ASSERT_Z failed at cycle {}: r{} = {}", t, ins.src, val_src.0));
                }
                res = val_dst;
            }
            OP_SHR2 => {
                let q = val_src.0 / 4;
                let d = val_src.0 % 4;
                res = F(q);
                aux = F((d == 0) as u64);
                let mut n = q;
                if n >= POW7_22 {
                    n -= SHR_WB + aux.0;
                    is_zero = F::ONE;
                }
                for i in 0..N_DIG {
                    trace[(N_MAIN + i) * N_ROWS + t] = F(n % 7).sub(F(3));
                    n /= 7;
                }
                debug_assert!(n == 0);
            }
            OP_MIX => {
                let tv = val_dst.add(val_src).add(imm);
                let t2 = tv.square();
                let t3 = t2.mul(tv);
                aux = t3;
                res = t3.square().mul(tv).add(val_dst);
            }
            _ => return Err(format!("unsupported opcode {}", ins.op)),
        }

        // Write row t into column-major trace
        let mut set = |c: usize, v: F| { trace[c * N_ROWS + t] = v; };
        for k in 0..8 { set(k, regs[k]); }
        set(8, F(pc as u64));
        set(9, F(t as u64));
        set(10, if halted { F::ONE } else { F::ZERO });
        for b in 0..5 { set(11 + b, F(((pc >> b) & 1) as u64)); }
        for b in 0..4 { set(16 + b, F(((ins.op >> b) & 1) as u64)); }
        for b in 0..3 { set(20 + b, F(((ins.dst >> b) & 1) as u64)); }
        for b in 0..3 { set(23 + b, F(((ins.src >> b) & 1) as u64)); }
        set(26, imm);
        set(27, val_dst);
        set(28, val_src);
        set(29, res);
        set(30, aux);
        set(31, is_zero);

        if t + 1 < N_STEPS {
            regs[ins.dst as usize] = res;
            pc = next_pc;
            halted = next_halted;
        }
    }

    if prog.instrs[pc].op != OP_HALT {
        return Err(format!("program did not reach HALT within {} cycles (final pc={}, op={})", N_STEPS, pc, prog.instrs[pc].op));
    }
    let state_out = [regs[0], regs[1], regs[2], regs[3]];
    Ok((trace, state_out, halt_cycle.unwrap_or(N_STEPS - 1)))
}

#[inline(always)]
fn expand_eq_bits(bits: &[EF]) -> Vec<EF> {
    let m = bits.len();
    let mut out = vec![EF::ZERO; 1 << m];
    out[0] = EF::ONE;
    for b in 0..m {
        let rb = bits[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = out[i];
            out[i] = v.mul(om);
            out[i + half] = v.mul(rb);
        }
    }
    out
}

/// Evaluate all 84 batched constraints at an arbitrary point `r in F_{p^3}^7`.
/// On-chain, input 1 (EVAL_AIR) computes the first 62 and input 0 (HEAD) the 22 digit checks and `is_wit`.
pub fn eval_minivm_air(
    r: &[EF; LOG_ROWS],
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    prog: &Program,
    state_in: &[F; 4],
    state_out: &[F; 4],
    alpha: EF,
) -> EF {
    let is_wit = EF::ONE.sub(r[6]);
    let mut is_first = EF::ONE;
    let mut is_last = EF::ONE;
    for i in 0..LOG_STEPS {
        is_first = is_first.mul(EF::ONE.sub(r[i]));
        is_last = is_last.mul(r[i]);
    }
    let not_last = EF::ONE.sub(is_last);

    let is_pc = expand_eq_bits(&col[11..16]);
    let is_op = expand_eq_bits(&col[16..20]);
    let is_dst = expand_eq_bits(&col[20..23]);
    let is_src = expand_eq_bits(&col[23..26]);

    // 32-instruction ROM lookup (PROG_CTL and PROG_IMM)
    let mut prog_ctl_v = EF::ZERO;
    let mut prog_imm_v = EF::ZERO;
    for k in 0..PROG_LEN {
        prog_ctl_v = prog_ctl_v.add(is_pc[k].scale(prog.ctl[k]));
        prog_imm_v = prog_imm_v.add(is_pc[k].scale(prog.imm[k]));
    }

    // Register reads mux8(dst, r0..r7) and mux8(src, r0..r7)
    let mut mux_dst = EF::ZERO;
    let mut mux_src = EF::ZERO;
    for k in 0..8 {
        mux_dst = mux_dst.add(is_dst[k].mul(col[k]));
        mux_src = mux_src.add(is_src[k].mul(col[k]));
    }

    let pc = col[8];
    let clk = col[9];
    let halted = col[10];
    let imm = col[26];
    let val_dst = col[27];
    let val_src = col[28];
    let res = col[29];
    let aux = col[30];
    let is_zero = col[31];

    let mut acc = EF::ZERO;
    let mut push = |c: EF| { acc = acc.mul(alpha).add(c); };

    // Group A: 17 boolean checks (halted, pc0..pc4, op0..op3, dst0..dst2, src0..src2, is_zero)
    push(halted.mul(halted.sub(EF::ONE)));
    for i in 11..26 {
        push(col[i].mul(col[i].sub(EF::ONE)));
    }
    push(is_zero.mul(is_zero.sub(EF::ONE)));

    // Group B: Decode, ROM fetch & Register read (7 constraints)
    let op32 = col[19].mul(col[18]);
    push(op32.mul(col[16])); // forbid op 13, 15
    push(op32.mul(col[17])); // forbid op 14, 15

    let pc_bits = col[11]
        .add(col[12].scale(F(2)))
        .add(col[13].scale(F(4)))
        .add(col[14].scale(F(8)))
        .add(col[15].scale(F(16)));
    push(pc.sub(pc_bits));

    let op_val = col[16]
        .add(col[17].scale(F(2)))
        .add(col[18].scale(F(4)))
        .add(col[19].scale(F(8)));
    let dst_val = col[20].add(col[21].scale(F(2))).add(col[22].scale(F(4)));
    let src_val = col[23].add(col[24].scale(F(2))).add(col[25].scale(F(4)));
    let ctl_word = op_val.add(dst_val.scale(F(16))).add(src_val.scale(F(128)));
    push(ctl_word.sub(prog_ctl_v));
    push(imm.sub(prog_imm_v));
    push(val_dst.sub(mux_dst));
    push(val_src.sub(mux_src));

    // Group C: Opcode execution & helper checks (11 constraints)
    push(halted.mul(EF::ONE.sub(is_op[OP_HALT as usize])));

    let t_mix = val_dst.add(val_src).add(imm);
    let is_keep = is_op[OP_HALT as usize]
        .add(is_op[OP_JNZ as usize])
        .add(is_op[OP_ASSERT_Z as usize]);
    let alu_res = is_keep.mul(res.sub(val_dst))
        .add(is_op[OP_ADD as usize].mul(res.sub(val_dst).sub(val_src)))
        .add(is_op[OP_SUB as usize].mul(res.sub(val_dst).add(val_src)))
        .add(is_op[OP_MUL as usize].mul(res.sub(val_dst.mul(val_src))))
        .add(is_op[OP_ADDI as usize].mul(res.sub(val_dst).sub(imm)))
        .add(is_op[OP_MOV as usize].mul(res.sub(val_src)))
        .add(is_op[OP_MOVI as usize].mul(res.sub(imm)))
        .add(is_op[OP_EQZ as usize].mul(res.sub(is_zero)))
        .add(is_op[OP_MIX as usize].mul(res.sub(aux.square().mul(t_mix)).sub(val_dst)));
    push(alu_res);

    let is_zop = is_op[OP_EQZ as usize].add(is_op[OP_JNZ as usize]);
    push(is_zop.mul(val_src).mul(is_zero));
    push(is_zop.mul(val_src.mul(aux).sub(EF::ONE.sub(is_zero))));
    push(is_op[OP_ASSERT_Z as usize].mul(val_src));

    // SHR2 remainder: aux = [d = 0] and d in {0, 1, 2, 3}, with u = d - 2
    let is_shr = is_op[OP_SHR2 as usize];
    let d_shr = val_src.sub(res.scale(F(4)));
    let u_shr = d_shr.sub(EF::from_base(F(2)));
    push(is_shr.mul(aux.scale(F(6)).add(u_shr.mul(u_shr.square().sub(EF::ONE)))));
    push(is_shr.mul(aux).mul(d_shr));

    let t3 = t_mix.square().mul(t_mix);
    push(is_op[OP_MIX as usize].mul(aux.sub(t3)));

    let uses_aux = is_zop.add(is_op[OP_SHR2 as usize]).add(is_op[OP_MIX as usize]);
    push(EF::ONE.sub(uses_aux).mul(aux));
    push(EF::ONE.sub(is_zop).sub(is_shr).mul(is_zero));

    // SHR2 quotient range
    let mut s7 = EF::ZERO;
    for i in (0..N_DIG).rev() {
        s7 = s7.scale(F(7)).add(col[N_MAIN + i]);
    }
    s7 = s7.add_base(F((POW7_22 - 1) / 2)).add(is_zero.mul(aux.add_base(F(SHR_WB))));
    push(is_shr.mul(res.sub(s7)));

    // Group D: State transitions gated by not_last (11 constraints)
    for k in 0..8 {
        let target = col[k].add(is_dst[k].mul(res.sub(col[k])));
        push(not_last.mul(next[k].sub(target)));
    }
    let pc_plus1 = pc.add(EF::ONE);
    let pc_target = pc_plus1
        .sub(is_op[OP_HALT as usize])
        .add(is_op[OP_JNZ as usize].mul(EF::ONE.sub(is_zero)).mul(imm.sub(pc_plus1)));
    push(not_last.mul(next[8].sub(pc_target)));
    push(not_last.mul(next[9].sub(clk.add(EF::ONE))));
    push(not_last.mul(next[10].sub(is_op[OP_HALT as usize])));

    // Group E: Boundary constraints (16 constraints)
    for k in 0..4 {
        push(is_first.mul(col[k].sub(EF::from_base(state_in[k]))));
    }
    for k in 4..8 {
        push(is_first.mul(col[k]));
    }
    push(is_first.mul(pc));
    push(is_first.mul(clk));
    push(is_first.mul(halted));

    for k in 0..4 {
        push(is_last.mul(col[k].sub(EF::from_base(state_out[k]))));
    }
    push(is_last.mul(EF::ONE.sub(is_op[OP_HALT as usize])));

    // Group F: 22 digit checks x*(x^2-1)*(x^2-4)*(x^2-9) = x*(y^2 - 36), y = x*(x^2 - 7)
    for i in 0..N_DIG {
        let x = col[N_MAIN + i];
        let y = x.mul(x.square().sub(EF::from_base(F(7))));
        push(x.mul(y.square().sub(EF::from_base(F(36)))));
    }

    is_wit.mul(acc)
}

/// Fast row-wise check on all 64 active rows + 64 blinding rows (sanity test for trace builder).
pub fn verify_trace_direct(
    trace: &[F],
    prog: &Program,
    state_in: &[F; 4],
    state_out: &[F; 4],
    alpha: EF,
) -> Result<(), String> {
    for row in 0..N_ROWS {
        let mut r = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            r[b] = if ((row >> b) & 1) == 1 { EF::ONE } else { EF::ZERO };
        }
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col[c] = EF::from_base(trace[c * N_ROWS + row]);
        }
        let nrow = shift_row(row);
        let mut next = [EF::ZERO; N_NEXT];
        for j in 0..N_NEXT {
            next[j] = EF::from_base(trace[NEXT_COLS[j] * N_ROWS + nrow]);
        }
        let v = eval_minivm_air(&r, &col, &next, prog, state_in, state_out, alpha);
        if v != EF::ZERO {
            return Err(format!("AIR failed at row {}", row));
        }
    }
    Ok(())
}
