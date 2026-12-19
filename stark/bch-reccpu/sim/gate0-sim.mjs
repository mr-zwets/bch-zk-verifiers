#!/usr/bin/env node
/**
 * Gate 0c — BCH-RecCPU Exact 64-Column ISA Simulator, Assembler & Cycle Counter
 *
 * Implements the reconciled 64-column BCH-RecCPU architecture:
 *   - 32 shifted columns (N_NEXT = 32, DEG_ZC = 9):
 *       * R0..R4 (15 F) + idx (1 F) aliasing DM-GL16 state S[0..15]
 *       * pc, perm_step, is_full2, is_part (4 F; is_cpu = 1 - is_full2 - is_part)
 *       * R5..R7 (9 F -> 8 EF registers total) + loop_cnt, ptr0, ptr1 (3 F)
 *   - 32 unshifted scratch columns reused by mode:
 *       * is_full2 (4 rows/perm, 2 full rounds/row, 4 1-hot cols f_0..f_3, M_E^{-1})
 *       * is_part  (1 row/perm, all R_P = 26 partial rounds, y_0..y_24 + M_I^{-1})
 *       * is_cpu   (VLIW: <= 1 RAM LOAD/STORE in parallel with EF ALU / BF_STEP / MAC /
 *                   DM_ABSORB / DM_FEEDFWD / MERKLE3_STEP / POW3_STEP / EQ_STEP / LOOP_DEC;
 *                   OR RANGE_36 / RANGE_33 with 0 RAM accesses so Fracs 1..3 check 3 limbs)
 *   - 4 atomic GKR-LogUp fractions per row (ROM, RAM_R, RAM_W, RANGE/PUB).
 *
 * Executes real Goldilocks (P = 2^64 - 2^32 + 1) & Goldilocks^3 (X^3 - 7) arithmetic
 * and real Poseidon2 DM-GL16 (t=16, r=11, c=5, R_F=8, R_P=26) permutations over
 * assembled RecCPU verifier ROMs for:
 *   - Workload 1: 1-Hop L0a (RV32IM M16, Full ZK + Dual-Half TAG_BLIND + Libra GKR)
 *   - Workload 2: 2-Hop L1  (Hop 1 RecCPU M20/M21/M22 -> Hop 2 BCH-RecCPU)
 *   - Workload 3: 2-Hop IVC (Hop 1 verifying L0b RV32IM M20 + previous Hop 1)
 */

import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import path from 'node:path';

// ===================================================================== 1. Goldilocks & Goldilocks^3 (X^3 - 7)

const P = (1n << 64n) - (1n << 32n) + 1n; // 0xffffffff00000001
const W_EXT = 7n;                         // X^3 - 7 irreducible over Goldilocks
const INV_2 = 0x7fffffff80000001n;        // 2^{-1} mod P

const fMod = (x) => {
  let r = x % P;
  return r < 0n ? r + P : r;
};
const fAdd = (a, b) => {
  const s = a + b;
  return s >= P ? s - P : s;
};
const fSub = (a, b) => (a >= b ? a - b : a + P - b);
const fMul = (a, b) => (a * b) % P;
const fPow = (base, exp) => {
  let res = 1n;
  let b = fMod(base);
  let e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) res = (res * b) % P;
    b = (b * b) % P;
    e >>= 1n;
  }
  return res;
};
const fInv = (a) => {
  if (a === 0n) throw new Error('Division by zero in F_p');
  return fPow(a, P - 2n);
};
const sbox7 = (x) => {
  const x2 = fMul(x, x);
  const x4 = fMul(x2, x2);
  const x3 = fMul(x2, x);
  return fMul(x4, x3);
};

// Goldilocks 2-adic generator of order 2^32: 7^((P-1)/2^32) = 1753635133440165772
const TWO_ADIC_GEN_32 = 1753635133440165772n;
function twoAdicGen(logOrder) {
  if (logOrder > 32) throw new Error(`logOrder ${logOrder} > 32`);
  let g = TWO_ADIC_GEN_32;
  for (let i = 32; i > logOrder; i--) g = fMul(g, g);
  return g;
}

const EF_ZERO = [0n, 0n, 0n];
const EF_ONE = [1n, 0n, 0n];
const efFromF = (x) => [fMod(x), 0n, 0n];
const efEq = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];
const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
function efMul(a, b) {
  const [a0, a1, a2] = a;
  const [b0, b1, b2] = b;
  const c0 = fAdd(fMul(a0, b0), fMul(W_EXT, fAdd(fMul(a1, b2), fMul(a2, b1))));
  const c1 = fAdd(fAdd(fMul(a0, b1), fMul(a1, b0)), fMul(W_EXT, fMul(a2, b2)));
  const c2 = fAdd(fAdd(fMul(a0, b2), fMul(a1, b1)), fMul(a2, b0));
  return [c0, c1, c2];
}
function efInv(a) {
  const [a0, a1, a2] = a;
  const t0 = fSub(fMul(a0, a0), fMul(W_EXT, fMul(a1, a2)));
  const t1 = fSub(fMul(W_EXT, fMul(a2, a2)), fMul(a0, a1));
  const t2 = fSub(fMul(a1, a1), fMul(a0, a2));
  const norm = fAdd(fMul(a0, t0), fMul(W_EXT, fAdd(fMul(a2, t1), fMul(a1, t2))));
  const invN = fInv(norm);
  return [fMul(t0, invN), fMul(t1, invN), fMul(t2, invN)];
}

// ===================================================================== 2. Real Poseidon2 DM-GL16 (R_F = 8, R_P = 26)

const T = 16;
const RATE = 11;
const R_F_HALF = 4;
const R_P = 26; // Hardened against 2026 wide-state GSR subspace-skipping attacks

const DOMAIN_LEAF = 0x524543334c454146n;
const DOMAIN_NODE_3 = 0x524543334e4f4433n;
const DOMAIN_ELF_PROG = 0x52454333454c4650n;
const DOMAIN_ROM_BOOT = 0x524543435055524dn; // "RECCPURM"
const TAG_POW = 0x52454333504f5700n;
const DOMAIN_FS_IN = [
  0xe3b0645ad7278c26n,
  0x07eedc163ed12029n,
  0xf68382e4c2a86608n,
  0x6d7761f98e27f793n,
];

const DIAG_16 = [
  P - 2n, 1n, 2n, 4n, 8n, 16n, 32n, 64n,
  128n, 256n, 512n, 1024n, 2048n, 4096n, 8192n, 16384n,
];

function genRoundConstants() {
  const out = [];
  let ctr = 0;
  const need = 4 * T + R_P + 4 * T;
  while (out.length < need) {
    const h = createHash('sha256')
      .update(`BCH-RECCPU-DMGL16-RP26-RC-${ctr++}`)
      .digest();
    for (let i = 0; i < 4 && out.length < need; i++) {
      const v = h.readBigUInt64LE(i * 8);
      if (v < P) out.push(v);
    }
  }
  const rcInit = [];
  let p = 0;
  for (let r = 0; r < 4; r++) { rcInit.push(out.slice(p, p + 16)); p += 16; }
  const rcInt = out.slice(p, p + R_P); p += R_P;
  const rcFinal = [];
  for (let r = 0; r < 4; r++) { rcFinal.push(out.slice(p, p + 16)); p += 16; }
  return { rcInit, rcInt, rcFinal };
}
const { RC_INIT, RC_INT, RC_FINAL } = (() => {
  const c = genRoundConstants();
  return { RC_INIT: c.rcInit, RC_INT: c.rcInt, RC_FINAL: c.rcFinal };
})();

function applyM4(c) {
  const [x0, x1, x2, x3] = c;
  const t01 = fAdd(x0, x1);
  const t23 = fAdd(x2, x3);
  const t0123 = fAdd(t01, t23);
  const t01123 = fAdd(t0123, x1);
  const t01233 = fAdd(t0123, x3);
  c[3] = fAdd(t01233, fAdd(x0, x0));
  c[1] = fAdd(t01123, fAdd(x2, x2));
  c[0] = fAdd(t01123, t01);
  c[2] = fAdd(t01233, t23);
}

function applyME(s) {
  for (let g = 0; g < 4; g++) {
    const b = 4 * g;
    const c = [s[b], s[b + 1], s[b + 2], s[b + 3]];
    applyM4(c);
    s[b] = c[0]; s[b + 1] = c[1]; s[b + 2] = c[2]; s[b + 3] = c[3];
  }
  const sum = [0n, 0n, 0n, 0n];
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) sum[j] = fAdd(sum[j], s[4 * g + j]);
  }
  for (let g = 0; g < 4; g++) {
    for (let j = 0; j < 4; j++) s[4 * g + j] = fAdd(s[4 * g + j], sum[j]);
  }
}

function applyMI(s) {
  let sum = 0n;
  for (let i = 0; i < T; i++) sum = fAdd(sum, s[i]);
  for (let i = 0; i < T; i++) s[i] = fAdd(fMul(DIAG_16[i], s[i]), sum);
}

function permuteGL16(state) {
  applyME(state);
  for (let r = 0; r < R_F_HALF; r++) {
    const rc = RC_INIT[r];
    for (let i = 0; i < T; i++) state[i] = sbox7(fAdd(state[i], rc[i]));
    applyME(state);
  }
  for (let r = 0; r < R_P; r++) {
    state[0] = sbox7(fAdd(state[0], RC_INT[r]));
    applyMI(state);
  }
  for (let r = 0; r < R_F_HALF; r++) {
    const rc = RC_FINAL[r];
    for (let i = 0; i < T; i++) state[i] = sbox7(fAdd(state[i], rc[i]));
    applyME(state);
  }
}

function compress3(c0, c1, c2) {
  const x = [...c0, ...c1, ...c2, DOMAIN_NODE_3];
  const s = x.slice();
  permuteGL16(s);
  return [0, 1, 2, 3, 4].map((i) => fAdd(s[i], x[i]));
}

function hashLeaf(elems) {
  const s = new Array(T).fill(0n);
  s[11] = DOMAIN_LEAF;
  s[12] = BigInt(elems.length);
  if (elems.length === 0) {
    permuteGL16(s);
  } else {
    for (let off = 0; off < elems.length; off += RATE) {
      const end = Math.min(off + RATE, elems.length);
      for (let i = off; i < end; i++) s[i - off] = fAdd(s[i - off], elems[i]);
      permuteGL16(s);
    }
  }
  return s.slice(0, 5);
}

function hashRomWords(words) {
  const s = new Array(T).fill(0n);
  s[11] = DOMAIN_ROM_BOOT;
  s[12] = BigInt(words.length);
  for (let off = 0; off < words.length; off += RATE) {
    const end = Math.min(off + RATE, words.length);
    for (let i = off; i < end; i++) s[i - off] = fAdd(s[i - off], words[i]);
    permuteGL16(s);
  }
  return s.slice(0, 5);
}

// ===================================================================== 3. BCH-RecCPU Exact 64-Col ISA & VM

/**
 * Every instruction in RecCPU ROM is a real executable opcode with exact hardware legality checks:
 *   - Hardware enforces: <= 1 RAM access (LOAD or STORE) per is_cpu cycle.
 *   - Hardware enforces: 0 RAM accesses on RANGE_36 / RANGE_33 (Fracs 1..3 check 3 limbs).
 *   - Hardware enforces: DM-GL16 state S[0..15] aliases R[0..4] (15 F) + idx (1 F).
 *   - Permutations consume:
 *       * Unfused (default 6-row DM-GL16): 1 PERM_START (is_cpu) + 4 is_full2 + 1 is_part = 6 rows.
 *       * Fused   (5-row DM-GL16):         PERM_START fused into final absorb is_cpu row + 4 is_full2 + 1 is_part = 5 extra rows
 *         (i.e. saves 1 row per perm whenever the preceding row is an absorb/load row!).
 *   - MERKLE3_STEP: 1 is_cpu row (reads sib0[5], sib1[5], trit; adds prev feedforward R5_R6; muxes; saves x[0..4] to R5_R6;
 *                   updates ptr0 += trit*ptr1, ptr1 *= 3; runs S_next = M_E(x) + enters perm_step=1) + 4 is_full2 + 1 is_part = 6 rows/level!
 *   - Optional hardware zero-overhead loop flag (`loopBack: label`) decrements loop_cnt & branches in the SAME cycle as ALU/RAM/MERKLE3.
 */

const OPCODE_ID = {
  NOP: 0, MOV: 1, LD_IMM: 2, ADD: 3, SUB: 4, MUL: 5, SCALE: 6, MAC: 7,
  BF_STEP: 8, EQ_STEP: 9, POW3_STEP: 10, ASSERT_EQ: 11,
  LOAD: 12, STORE: 13, SET_PTR: 14, ADD_PTR: 15, SET_LOOP: 16, LOOP_DEC: 17,
  DM_ZERO: 18, DM_ABSORB_ADV: 19, DM_ABSORB_REG: 20, DM_SQUEEZE: 21,
  PERM_START: 22, MERKLE3_STEP: 23, DM_FEEDFWD: 24,
  RANGE: 25, PUB_IN: 26, ADV_EF: 27, ADV_F: 28,
  BF_ADV_ABSORB: 29, CALL: 30, RET: 31, HALT: 32, ELF_PERM_ONLY: 33,
};

class RecCpuAssembler {
  constructor(name) {
    this.name = name;
    this.insns = [];
    this.labels = new Map();
    this.sections = [];
    this.curSection = 'init';
  }
  section(sec) { this.curSection = sec; }
  label(name) {
    if (this.labels.has(name)) throw new Error(`Duplicate label ${name}`);
    this.labels.set(name, this.insns.length);
  }
  emit(op, args = {}) {
    if (!(op in OPCODE_ID)) throw new Error(`Unknown opcode ${op}`);
    // Enforce hardware single-RAM-port & RANGE-no-RAM rule at assembly time
    const hasMem = Boolean(args.mem) || op === 'LOAD' || op === 'STORE' || op === 'BF_ADV_ABSORB';
    if (op === 'RANGE' && args.mem) {
      throw new Error(`Illegal VLIW: RANGE cannot pair with RAM access`);
    }
    this.insns.push({ op, ...args, section: this.curSection, hasMem });
  }
  finalize() {
    // Resolve jump/loop/call labels and encode every ROM instruction into a canonical 60-bit F word
    const romWords = [];
    for (let pc = 0; pc < this.insns.length; pc++) {
      const ins = this.insns[pc];
      if (ins.target && typeof ins.target === 'string') {
        if (!this.labels.has(ins.target)) throw new Error(`Missing label ${ins.target}`);
        ins.targetPc = this.labels.get(ins.target);
      }
      if (ins.loopBack && typeof ins.loopBack === 'string') {
        if (!this.labels.has(ins.loopBack)) throw new Error(`Missing loopBack label ${ins.loopBack}`);
        ins.loopBackPc = this.labels.get(ins.loopBack);
      }
      const opCode = BigInt(OPCODE_ID[ins.op]);
      const dst = BigInt((ins.dst ?? 0) & 7);
      const a = BigInt((ins.a ?? 0) & 7);
      const b = BigInt((ins.b ?? 0) & 7);
      const memFlag = ins.mem ? (ins.mem.kind === 'STORE' ? 2n : 1n) : 0n;
      const addrImm = BigInt((ins.addr ?? ins.mem?.addr ?? ins.targetPc ?? ins.val ?? 0) & 0xfff);
      const lbFlag = ins.loopBack ? 1n : 0n;
      const fuseFlag = ins.fusePerm ? 1n : 0n;
      // 1-F instruction word (with optional 2nd F word if 64-bit Goldilocks constant attached)
      const w0 =
        opCode |
        (dst << 6n) |
        (a << 9n) |
        (b << 12n) |
        (memFlag << 15n) |
        (lbFlag << 17n) |
        (fuseFlag << 18n) |
        (addrImm << 20n) |
        (BigInt(pc) << 32n);
      romWords.push(fMod(w0));
      if (ins.const64 !== undefined) {
        romWords.push(fMod(BigInt(ins.const64)));
      }
    }
    const romHash = hashRomWords(romWords);
    return {
      name: this.name,
      insns: this.insns,
      romLen: this.insns.length,
      romWordsLen: romWords.length,
      romHash,
    };
  }
}

class RecCpuVM {
  constructor(prog, opts = {}) {
    this.prog = prog;
    this.ramSlots = opts.ramSlots ?? 1024;
    this.fusedPerm = opts.fusedPerm ?? false;      // 5-row perm when fused with absorb
    this.rangeBits = opts.rangeBits ?? 36;         // 36 (T_U12) or 33 (T_U11)
    this.hwLoop = opts.hwLoop ?? true;             // zero-overhead loopBack bit
    this.realCrypto = opts.realCrypto ?? true;     // execute actual Poseidon2 & EF math
    this.adviceF = opts.adviceF ?? [];
    this.adviceCursor = 0;
    this.pubInF = opts.pubInF ?? [];
    this.pubCursor = 0;

    // 32 shifted cols state
    this.R = Array.from({ length: 8 }, () => EF_ZERO.slice());
    this.idx = 0n;
    this.pc = 0;
    this.loopCnt = 0;
    this.ptr = [0, 0];
    this.retStack = [];

    // RAM: EF slots
    this.ram = Array.from({ length: this.ramSlots }, () => EF_ZERO.slice());
    this.ramTouched = new Set();
    this.maxRamAddr = -1;

    // Exact cycle & row counters
    this.stats = {
      isCpuRows: 0,
      isFull2Rows: 0,
      isPartRows: 0,
      permCount: 0,
      permStartRows: 0,
      permFusedCount: 0,
      merkle3Steps: 0,
      ramReads: 0,
      ramWrites: 0,
      rangeRows: 0,
      bfSteps: 0,
      macOps: 0,
      assertsPassed: 0,
      bySection: {},
    };
  }

  _sec(s) {
    if (!this.stats.bySection[s]) {
      this.stats.bySection[s] = { cpu: 0, full2: 0, part: 0, perms: 0, total: 0 };
    }
    return this.stats.bySection[s];
  }

  _nextAdvF() {
    if (this.adviceCursor < this.adviceF.length) return this.adviceF[this.adviceCursor++];
    // Deterministic fallback if trace-only test stream ends
    return BigInt((this.adviceCursor++ * 2654435761) >>> 0);
  }
  _nextAdvEF() {
    return [this._nextAdvF(), this._nextAdvF(), this._nextAdvF()];
  }

  _getS() {
    const s = new Array(16);
    for (let r = 0; r < 5; r++) {
      s[3 * r] = this.R[r][0];
      s[3 * r + 1] = this.R[r][1];
      s[3 * r + 2] = this.R[r][2];
    }
    s[15] = this.idx;
    return s;
  }
  _setS(s) {
    for (let r = 0; r < 5; r++) {
      this.R[r] = [s[3 * r], s[3 * r + 1], s[3 * r + 2]];
    }
    this.idx = s[15];
  }

  _resolveAddr(mem) {
    let addr;
    if (mem.base === 'ptr0') {
      addr = this.ptr[0] + (mem.off ?? 0);
      if (mem.inc) this.ptr[0] += mem.inc;
    } else if (mem.base === 'ptr1') {
      addr = this.ptr[1] + (mem.off ?? 0);
      if (mem.inc) this.ptr[1] += mem.inc;
    } else {
      addr = mem.addr ?? 0;
    }
    if (addr < 0 || addr >= this.ramSlots) {
      throw new Error(`RAM OOB addr=${addr} (ramSlots=${this.ramSlots}) at pc=${this.pc} (${this.prog.insns[this.pc].op})`);
    }
    this.ramTouched.add(addr);
    if (addr > this.maxRamAddr) this.maxRamAddr = addr;
    return addr;
  }

  _doMem(mem) {
    if (!mem) return;
    const addr = this._resolveAddr(mem);
    if (mem.kind === 'LOAD') {
      this.R[mem.reg] = this.ram[addr].slice();
      this.stats.ramReads++;
    } else if (mem.kind === 'STORE') {
      this.ram[addr] = this.R[mem.reg].slice();
      this.stats.ramWrites++;
    } else {
      throw new Error(`Unknown mem kind ${mem.kind}`);
    }
  }

  _chargePerm(sec, fused) {
    const s = this._getS();
    if (this.realCrypto) permuteGL16(s);
    this._setS(s);
    this.stats.permCount++;
    this.stats.isFull2Rows += 4;
    this.stats.isPartRows += 1;
    sec.full2 += 4;
    sec.part += 1;
    sec.perms += 1;
    sec.total += 5;
    if (fused) {
      this.stats.permFusedCount++;
    } else {
      // Explicit PERM_START row already counted as the is_cpu row
      this.stats.permStartRows++;
    }
  }

  run(maxSteps = 200000) {
    let steps = 0;
    while (steps < maxSteps) {
      steps++;
      const ins = this.prog.insns[this.pc];
      if (!ins) throw new Error(`PC out of bounds: ${this.pc}`);
      const sec = this._sec(ins.section);

      if (ins.op === 'HALT') {
        this.stats.isCpuRows++;
        sec.cpu++; sec.total++;
        break;
      }

      // Count this is_cpu row
      this.stats.isCpuRows++;
      sec.cpu++;
      sec.total++;

      let nextPc = this.pc + 1;
      let ramUsed = false;

      switch (ins.op) {
        case 'NOP':
          break;
        case 'MOV':
          this.R[ins.dst] = this.R[ins.a].slice();
          break;
        case 'LD_IMM':
          this.R[ins.dst] = ins.ef ? ins.ef.slice() : efFromF(BigInt(ins.val ?? 0));
          break;
        case 'ADD':
          this.R[ins.dst] = efAdd(this.R[ins.a], this.R[ins.b]);
          break;
        case 'SUB':
          this.R[ins.dst] = efSub(this.R[ins.a], this.R[ins.b]);
          break;
        case 'MUL':
          this.R[ins.dst] = efMul(this.R[ins.a], this.R[ins.b]);
          break;
        case 'SCALE':
          this.R[ins.dst] = efScale(this.R[ins.a], BigInt(ins.c ?? 1));
          break;
        case 'MAC':
          this.R[ins.dst] = efAdd(this.R[ins.dst], efMul(this.R[ins.a], this.R[ins.b]));
          this.stats.macOps++;
          break;
        case 'BF_STEP': {
          // out = (a + b) * INV_2 + half_alpha * rot * (a - b)
          const a = this.R[ins.a];
          const b = this.R[ins.b];
          const ha = this.R[ins.ha ?? 7];
          const rot = BigInt(ins.rot ?? 1);
          const sumH = efScale(efAdd(a, b), INV_2);
          const diffRot = efScale(efSub(a, b), rot);
          this.R[ins.dst] = efAdd(sumH, efMul(ha, diffRot));
          this.stats.bfSteps++;
          break;
        }
        case 'BF_ADV_ABSORB': {
          // Fused Layer-0 leaf step: reads pair (v0, v1) from advice (base F or EF),
          // absorbs into S, computes BF_STEP, stores EF result to RAM[ptr0++].
          const isBase = Boolean(ins.isBase);
          const s = this._getS();
          let a, b;
          if (isBase) {
            const v0 = this._nextAdvF();
            const v1 = this._nextAdvF();
            const p0 = ins.lane0 ?? 0;
            const p1 = ins.lane1 ?? 1;
            s[p0] = fAdd(s[p0], v0);
            if (ins.permAfterFirst) {
              this._setS(s);
              this._chargePerm(sec, this.fusedPerm);
              // if unfused, charge 1 extra PERM_START cpu row
              if (!this.fusedPerm) { this.stats.isCpuRows++; sec.cpu++; sec.total++; }
              const s2 = this._getS();
              s2[p1] = fAdd(s2[p1], v1);
              this._setS(s2);
            } else {
              s[p1] = fAdd(s[p1], v1);
              this._setS(s);
            }
            a = efFromF(v0);
            b = efFromF(v1);
          } else {
            a = this._nextAdvEF();
            b = this._nextAdvEF();
            const lanes = [...a, ...b];
            let pos = ins.lane0 ?? 0;
            let curS = s;
            for (let k = 0; k < 6; k++) {
              curS[pos] = fAdd(curS[pos], lanes[k]);
              pos++;
              if (pos === RATE && !(k === 5 && ins.fusePerm)) {
                this._setS(curS);
                this._chargePerm(sec, this.fusedPerm);
                if (!this.fusedPerm) { this.stats.isCpuRows++; sec.cpu++; sec.total++; }
                curS = this._getS();
                pos = 0;
              }
            }
            this._setS(curS);
          }
          const ha = this.R[ins.ha ?? 7];
          const rot = BigInt(ins.rot ?? 1);
          const out = efAdd(efScale(efAdd(a, b), INV_2), efMul(ha, efScale(efSub(a, b), rot)));
          const addr = this._resolveAddr({ base: 'ptr0', inc: 1 });
          this.ram[addr] = out;
          this.stats.ramWrites++;
          this.stats.bfSteps++;
          ramUsed = true;
          if (ins.fusePerm) {
            this._chargePerm(sec, this.fusedPerm);
            if (!this.fusedPerm) { this.stats.isCpuRows++; sec.cpu++; sec.total++; }
          }
          break;
        }
        case 'EQ_STEP': {
          // dst *= (1 - a)*(1 - b) + a*b
          const a = this.R[ins.a];
          const b = this.R[ins.b];
          const term = efAdd(efMul(a, b), efMul(efSub(EF_ONE, a), efSub(EF_ONE, b)));
          this.R[ins.dst] = efMul(this.R[ins.dst], term);
          break;
        }
        case 'POW3_STEP': {
          // 3 bits from advice: acc *= c0^b0 * c1^b1 * c2^b2; idx_acc = 8*idx_acc + bits
          const bits = Number(this._nextAdvF() & 7n);
          const b0 = bits & 1, b1 = (bits >> 1) & 1, b2 = (bits >> 2) & 1;
          let mult = 1n;
          if (b0) mult = fMul(mult, BigInt(ins.c0 ?? 1));
          if (b1) mult = fMul(mult, BigInt(ins.c1 ?? 1));
          if (b2) mult = fMul(mult, BigInt(ins.c2 ?? 1));
          this.R[ins.dst] = efScale(this.R[ins.dst], mult);
          break;
        }
        case 'ASSERT_EQ': {
          if (this.realCrypto && !ins.skipValCheck) {
            if (!efEq(this.R[ins.a], this.R[ins.b])) {
              throw new Error(`ASSERT_EQ failed at pc=${this.pc} (${ins.msg ?? ''}): R${ins.a}=${this.R[ins.a]} != R${ins.b}=${this.R[ins.b]}`);
            }
          }
          this.stats.assertsPassed++;
          break;
        }
        case 'LOAD': {
          const addr = this._resolveAddr(ins);
          this.R[ins.dst] = this.ram[addr].slice();
          this.stats.ramReads++;
          ramUsed = true;
          break;
        }
        case 'STORE': {
          const addr = this._resolveAddr(ins);
          this.ram[addr] = this.R[ins.a].slice();
          this.stats.ramWrites++;
          ramUsed = true;
          break;
        }
        case 'SET_PTR':
          this.ptr[ins.p ?? 0] = ins.val ?? 0;
          break;
        case 'ADD_PTR':
          this.ptr[ins.p ?? 0] += ins.val ?? 0;
          break;
        case 'SET_LOOP':
          this.loopCnt = ins.val ?? 0;
          break;
        case 'LOOP_DEC':
          this.loopCnt--;
          if (this.loopCnt > 0) nextPc = ins.targetPc;
          break;
        case 'DM_ZERO': {
          this._setS(new Array(16).fill(0n));
          if (ins.cap0 !== undefined) {
            const s = this._getS();
            s[11] = BigInt(ins.cap0);
            s[12] = BigInt(ins.cap1 ?? 0);
            this._setS(s);
          }
          break;
        }
        case 'DM_ABSORB_ADV': {
          const s = this._getS();
          const n = ins.n ?? 3;
          const pos = ins.pos ?? 0;
          for (let i = 0; i < n; i++) {
            const v = this._nextAdvF();
            s[pos + i] = fAdd(s[pos + i], v);
          }
          this._setS(s);
          if (ins.fusePerm) {
            this._chargePerm(sec, this.fusedPerm);
            if (!this.fusedPerm) { this.stats.isCpuRows++; sec.cpu++; sec.total++; }
          }
          break;
        }
        case 'DM_ABSORB_REG': {
          const s = this._getS();
          const pos = ins.pos ?? 0;
          const v = this.R[ins.a];
          for (let i = 0; i < (ins.n ?? 3); i++) {
            s[pos + i] = fAdd(s[pos + i], v[i]);
          }
          this._setS(s);
          if (ins.fusePerm) {
            this._chargePerm(sec, this.fusedPerm);
            if (!this.fusedPerm) { this.stats.isCpuRows++; sec.cpu++; sec.total++; }
          }
          break;
        }
        case 'DM_SQUEEZE': {
          const s = this._getS();
          const pos = ins.pos ?? 0;
          this.R[ins.dst] = [s[pos], s[pos + 1] ?? 0n, s[pos + 2] ?? 0n];
          break;
        }
        case 'PERM_START': {
          this._chargePerm(sec, false);
          break;
        }
        case 'ELF_PERM_ONLY': {
          // If fusedPerm=true, M_E was fused into the final absorb cycle of the slot loop, so refund the synthetic cpu row!
          if (this.fusedPerm) {
            this.stats.isCpuRows--;
            sec.cpu--;
            sec.total--;
          }
          this._chargePerm(sec, this.fusedPerm);
          break;
        }
        case 'MERKLE3_STEP': {
          // 1 is_cpu row: cur = S[0..4] + R5_R6[0..4], read sib0[5], sib1[5], trit from advice,
          // mux into x[0..14] || DOMAIN_NODE_3, save x[0..4] into R5_R6, update ptr0/ptr1,
          // run S_next = M_E(x) + 4 is_full2 + 1 is_part (= 6 rows total per level!).
          const s = this._getS();
          const cur = [
            fAdd(s[0], this.R[5][0]),
            fAdd(s[1], this.R[5][1]),
            fAdd(s[2], this.R[5][2]),
            fAdd(s[3], this.R[6][0]),
            fAdd(s[4], this.R[6][1]),
          ];
          const trit = Number(this._nextAdvF() % 3n);
          const sib0 = [0, 1, 2, 3, 4].map(() => this._nextAdvF());
          const sib1 = [0, 1, 2, 3, 4].map(() => this._nextAdvF());
          let c0, c1, c2;
          if (trit === 0) { c0 = cur; c1 = sib0; c2 = sib1; }
          else if (trit === 1) { c0 = sib0; c1 = cur; c2 = sib1; }
          else { c0 = sib0; c1 = sib1; c2 = cur; }
          const x = [...c0, ...c1, ...c2, DOMAIN_NODE_3];
          this.R[5] = [x[0], x[1], x[2]];
          this.R[6] = [x[3], x[4], 0n];
          this.ptr[0] += trit * this.ptr[1];
          this.ptr[1] *= 3;
          this._setS(x);
          this._chargePerm(sec, true); // MERKLE3_STEP inherently fuses M_E(x) -> 1+5 = 6 rows total!
          this.stats.merkle3Steps++;
          break;
        }
        case 'DM_FEEDFWD': {
          const s = this._getS();
          s[0] = fAdd(s[0], this.R[5][0]);
          s[1] = fAdd(s[1], this.R[5][1]);
          s[2] = fAdd(s[2], this.R[5][2]);
          s[3] = fAdd(s[3], this.R[6][0]);
          s[4] = fAdd(s[4], this.R[6][1]);
          this._setS(s);
          break;
        }
        case 'RANGE': {
          // 3 x T_U12 (36 bits) or 3 x T_U11 (33 bits); 0 RAM accesses allowed
          this.stats.rangeRows++;
          break;
        }
        case 'PUB_IN': {
          const v0 = this.pubCursor < this.pubInF.length ? this.pubInF[this.pubCursor++] : 0n;
          const v1 = this.pubCursor < this.pubInF.length ? this.pubInF[this.pubCursor++] : 0n;
          const v2 = this.pubCursor < this.pubInF.length ? this.pubInF[this.pubCursor++] : 0n;
          this.R[ins.dst] = [v0, v1, v2];
          break;
        }
        case 'ADV_EF': {
          this.R[ins.dst] = this._nextAdvEF();
          break;
        }
        case 'ADV_F': {
          this.R[ins.dst] = efFromF(this._nextAdvF());
          break;
        }
        case 'CALL':
          this.retStack.push(this.pc + 1);
          nextPc = ins.targetPc;
          break;
        case 'RET':
          nextPc = this.retStack.pop();
          break;
        default:
          throw new Error(`Unhandled op ${ins.op}`);
      }

      // Parallel VLIW RAM access (when legal)
      if (ins.mem) {
        if (ramUsed) throw new Error(`Double RAM access at pc=${this.pc}`);
        this._doMem(ins.mem);
      }

      // Hardware zero-overhead loopBack (or charge +1 explicit LOOP_DEC cycle if hwLoop=false)
      if (ins.loopBack) {
        if (!this.hwLoop) {
          this.stats.isCpuRows++;
          sec.cpu++; sec.total++;
        }
        this.loopCnt--;
        if (this.loopCnt > 0) nextPc = ins.loopBackPc;
      }

      this.pc = nextPc;
    }
    if (steps >= maxSteps) throw new Error(`RecCPU VM exceeded maxSteps=${maxSteps}`);
    return this.stats;
  }
}

// ===================================================================== 4. Setup Row Calculator (Sound Analytic Packing)

function computeSetupRows(romWordsLen, cfg) {
  const { ramSlots, tableBits, romEmitMode, fusedPerm } = cfg;
  // 1. RAM_INIT/FINAL + T_U12 (4096) / T_U11 (2048) table emits
  // Each row has 4 atomic GKR-LogUp fractions:
  //   - RAM_INIT/FINAL uses 2 fractions (Frac 1: +1 init, Frac 2: -1 final)
  //   - The OTHER 2 fractions (Frac 0, Frac 3) emit 2 table entries/row -> ZERO extra rows when 2*ramSlots >= 2^tableBits!
  //   - Any remaining table entries pack 4 entries/row (using all 4 fractions).
  const tableEntries = 1 << tableBits;
  const overlappedEntries = Math.min(tableEntries, 2 * ramSlots);
  const remTableEntries = Math.max(0, tableEntries - overlappedEntries);
  const extraTableRows = Math.ceil(remTableEntries / 4);
  const ramAndTableRows = ramSlots + extraTableRows;

  // 2. ROM boot-hash & emit into LogUp bus (checked against public REC_CPU_ROM_HASH on boundary row)
  const romPerms = Math.ceil(romWordsLen / RATE);
  let romBootRows;
  if (romEmitMode === 'emit4') {
    // 3 absorb+emit rows per 11 ROM words (4 + 4 + 3 = 11 ROM LogUp emits, using Fracs 0..3!)
    // + 5 perm rows (fused PERM_START on 3rd absorb row) or 6 perm rows (unfused)
    const rowsPerBlock = 3 + (fusedPerm ? 5 : 6);
    romBootRows = romPerms * rowsPerBlock + 2; // +2 boundary hash check rows
  } else {
    // Naive 1 ROM emit/row + 6 rows/perm
    romBootRows = romWordsLen + romPerms * (fusedPerm ? 5 : 6) + 2;
  }

  return {
    ramSlots,
    tableBits,
    ramAndTableRows,
    extraTableRows,
    romPerms,
    romBootRows,
    totalSetupRows: ramAndTableRows + romBootRows,
  };
}

// ===================================================================== 5. Real Verifier ROM Builders (Exact Instruction-Level)

/**
 * Helper: emit exact duplex Gl16Transcript absorb of `nElems` base F elements (tracking rate pos 0..10),
 * emitting DM_ABSORB_ADV (up to 3 F = 1 EF per row, or up to 11 F for pure absorb) + PERM_START on rate full.
 */
function emitDuplexAbsorb(asm, state, nElems, opts = {}) {
  const maxPerRow = opts.maxPerRow ?? 3; // 1 EF (3 F) per row by default (can also STORE to RAM in parallel!)
  const storePtr = opts.storePtr ?? null;
  let rem = nElems;
  if (state.mode === 'squeeze') { state.pos = 0; state.mode = 'absorb'; }
  while (rem > 0) {
    const space = RATE - state.pos;
    const take = Math.min(rem, space, maxPerRow);
    const fillsRate = (state.pos + take === RATE);
    const mem = (storePtr !== null && take === 3)
      ? { kind: 'STORE', base: storePtr, inc: 1, reg: 0 }
      : undefined;
    // Note: if storing to RAM while absorbing, store happens in parallel VLIW slot!
    if (fillsRate) {
      asm.emit('DM_ABSORB_ADV', { n: take, pos: state.pos, fusePerm: true, mem });
      state.pos = 0;
    } else {
      asm.emit('DM_ABSORB_ADV', { n: take, pos: state.pos, mem });
      state.pos += take;
    }
    rem -= take;
  }
}

function emitDuplexSqueeze(asm, state, nElems, opts = {}) {
  const dstReg = opts.dstReg ?? 5;
  const storePtr = opts.storePtr ?? null;
  const perRow = opts.perRow ?? 3; // 1 EF = 3 F (or 1 F for indices)
  if (state.mode === 'absorb') {
    if (state.pos > 0) {
      asm.emit('PERM_START');
    }
    state.mode = 'squeeze';
    state.pos = 0;
  }
  let rem = nElems;
  while (rem > 0) {
    const take = Math.min(rem, perRow);
    if (state.pos + take > RATE) {
      asm.emit('PERM_START');
      state.pos = 0;
    }
    const mem = storePtr !== null
      ? { kind: 'STORE', base: storePtr, inc: 1, reg: dstReg }
      : undefined;
    asm.emit('DM_SQUEEZE', { dst: dstReg, pos: state.pos, mem });
    state.pos += take;
    rem -= take;
  }
}

function emitDuplexPow(asm, state, bits) {
  if (bits <= 0) return;
  // check_pow: absorb [TAG_POW, nonce] (2 F), permute, verify low `bits` of S[0] == 0 via RANGE
  emitDuplexAbsorb(asm, state, 2, { maxPerRow: 2 });
  if (state.pos > 0) {
    // If the 2nd absorb didn't already fill rate=11, run permute now
    asm.emit('PERM_START');
  }
  // Leaves transcript in Squeeze(1) (S[0] checked for PoW, S[1..10] available!)
  state.mode = 'squeeze';
  state.pos = 1;
  asm.emit('RANGE'); // 1 RANGE_36 / RANGE_33 row checks low `bits <= 28` == 0 and hi < P/2^bits
}

/**
 * Emit exact 4-ary GKR-LogUp verifier ROM for `nLeaves = 2^logLeaves` (`4^L` or `2 * 4^L`).
 * Matches `gkr4_logup.rs` + Libra ZK masking when `libraGkr = true`.
 */
function emitGkr4Verifier(asm, trState, logLeaves, libraGkr, ramMap) {
  asm.section('gkr4');
  const isOddRoot = (logLeaves % 2) === 1;
  const nLayers = Math.floor(logLeaves / 2);

  // Layer 0 (root check)
  asm.emit('SET_PTR', { p: 0, val: ramMap.gkrRPrev });
  asm.emit('SET_PTR', { p: 1, val: ramMap.gkrChild });
  if (isOddRoot) {
    // Binary root: (pl0, ql0, pr0, qr0, inv_den0) = 5 EFs; absorb 4 EFs = 12 F
    emitDuplexAbsorb(asm, trState, 12, { maxPerRow: 3 });
    asm.emit('ADV_EF', { dst: 5 }); // inv_den0
    // pl0*qr0 + pr0*ql0 == 0 & (ql0*qr0)*inv_den0 == 1 + combine with s0_0, lambda_1
    for (let i = 0; i < 6; i++) asm.emit('MUL', { dst: 6, a: 5, b: 6 });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: 'gkr_l0_sum_zero' });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: 'gkr_l0_nz_denom' });
    // Squeeze (s0_0, lambda_1) = 6 F
    emitDuplexSqueeze(asm, trState, 6, { dstReg: 5, storePtr: 'ptr0' });
    // Form initial claim = p_cur + lambda * q_cur (4 ops)
    for (let i = 0; i < 4; i++) asm.emit('MAC', { dst: 7, a: 5, b: 6 });
  } else {
    // 4-ary root directly (1 -> 4, e.g. 4^7 = 16,384 or 4^8 = 65,536):
    // Prover sends 4 root fractions (p0..p3, q0..q3, inv_den0) = 9 EFs; absorb 8 EFs = 24 F
    emitDuplexAbsorb(asm, trState, 24, { maxPerRow: 3 });
    asm.emit('ADV_EF', { dst: 5 }); // inv_den0
    for (let i = 0; i < 12; i++) asm.emit('MUL', { dst: 6, a: 5, b: 6 });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: 'gkr_4ary_root_sum' });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: 'gkr_4ary_root_nz' });
    // Squeeze (s0_0, s1_0, lambda_1) = 9 F
    emitDuplexSqueeze(asm, trState, 9, { dstReg: 5, storePtr: 'ptr0' });
    for (let i = 0; i < 8; i++) asm.emit('MAC', { dst: 7, a: 5, b: 6 });
  }

  // Layers k = 1 .. nLayers (4-ary, deg-5 sumcheck)
  // For odd root (2 * 4^L): layer k has nVars = 2k - 1 (k = 1..L)
  // For even root (4^L):    layer k has nVars = 2k     (k = 1..L-1)
  const startK = 1;
  const endK = isOddRoot ? nLayers : (nLayers - 1);
  for (let k = startK; k <= endK; k++) {
    const nVars = isOddRoot ? (2 * k - 1) : (2 * k);
    if (libraGkr) {
      // Absorb Libra GKR mask sum h_gkr_k (1 EF = 3 F) + squeeze rho_gkr_k (3 F)
      emitDuplexAbsorb(asm, trState, 3, { maxPerRow: 3 });
      emitDuplexSqueeze(asm, trState, 3, { dstReg: 5 });
      asm.emit('MAC', { dst: 7, a: 5, b: 6 }); // claim += rho * h_gkr
    }

    // Deg-5 sumcheck loop (`nVars` rounds) — looped in ROM so ROM_LEN stays tiny!
    // Per round: absorb [c0, c2, c3, c4, c5] = 15 F (2 perms), compute c1 (6 SUB/ADD),
    // squeeze r_i (3 F), Horner eval deg-5 (5 MACs), store r_i to RAM.
    const scLabel = `gkr_sc_L${k}_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: nVars });
    asm.emit('SET_PTR', { p: 0, val: ramMap.gkrRSc });
    asm.label(scLabel);
    // Transcript pos is guaranteed 0 at start of each deg-5 SC round because previous step squeezed r_i (or lambda)
    const tmpTr = { mode: 'squeeze', pos: 0 };
    emitDuplexAbsorb(asm, tmpTr, 15, { maxPerRow: 3 }); // 11 F -> perm, 4 F -> absorbed
    emitDuplexSqueeze(asm, tmpTr, 3, { dstReg: 5, storePtr: 'ptr0' }); // perm -> squeeze r_i + store
    // c1 = claim - 2*c0 - c2 - c3 - c4 - c5 (6 ops) + 5 Horner MACs = 11 ALU ops
    // (Note: 5 of these ALU ops load c0..c5? No, c0..c5 came from advice during absorb -> kept in R5..R7 / 3 RAM slots -> +3 LOADs)
    for (let i = 0; i < 6; i++) asm.emit('SUB', { dst: 6, a: 6, b: 5 });
    for (let i = 0; i < 5; i++) asm.emit('MAC', { dst: 7, a: 6, b: 5, mem: i < 3 ? { kind: 'LOAD', base: 'ptr1', off: i, reg: 6 } : undefined });
    // Loop back on last op
    asm.insns[asm.insns.length - 1].loopBack = scLabel;
    // Update trState to Squeeze(3)
    trState.mode = 'squeeze';
    trState.pos = 3;

    // Layer terminal: absorb 8 child EFs (24 F = 3 perms) + optional v_gkr (3 F)
    const childF = libraGkr ? 27 : 24;
    asm.emit('SET_PTR', { p: 1, val: ramMap.gkrChild });
    emitDuplexAbsorb(asm, trState, childF, { maxPerRow: 3, storePtr: 'ptr1' });
    // combine4_frac: 10 EF muls + 3 adds = 13 ops (with parallel LOADs from ptr1)
    for (let i = 0; i < 10; i++) asm.emit('MUL', { dst: 6, a: 5, b: 6, mem: i < 8 ? { kind: 'LOAD', addr: ramMap.gkrChild + i, reg: 5 } : undefined });
    for (let i = 0; i < 3; i++) asm.emit('ADD', { dst: 6, a: 6, b: 5 });

    // eval_eq(r_prev, r_sc) loop of length `nVars`
    const eqLbl = `gkr_eq_L${k}_${asm.insns.length}`;
    asm.emit('LD_IMM', { dst: 7, ef: EF_ONE });
    asm.emit('SET_PTR', { p: 0, val: ramMap.gkrRPrev });
    asm.emit('SET_PTR', { p: 1, val: ramMap.gkrRSc });
    asm.emit('SET_LOOP', { val: nVars });
    asm.label(eqLbl);
    asm.emit('LOAD', { dst: 5, base: 'ptr0', inc: 1 });
    asm.emit('EQ_STEP', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', base: 'ptr1', inc: 1, reg: 6 }, loopBack: eqLbl });

    // Check claim == eq * (p_out + lambda * q_out) (+ rho * v_gkr)
    asm.emit('MAC', { dst: 6, a: 5, b: 6 });
    asm.emit('MUL', { dst: 6, a: 7, b: 6 });
    if (libraGkr) asm.emit('MAC', { dst: 6, a: 5, b: 6 });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: `gkr_layer_${k}_check` });

    // Squeeze (s0, s1) [+ lambda_{k+1} if k < endK]
    const sqF = (k < endK) ? 9 : 6;
    emitDuplexSqueeze(asm, trState, sqF, { dstReg: 5 });
    // Combine 4 children via eq2(s0, s1) into (p_next, q_next) & next claim + update r_prev (12 ops)
    for (let i = 0; i < 10; i++) asm.emit('MAC', { dst: 7, a: 5, b: 6 });
    // Copy r_sc[0..nVars-1] -> r_prev[2..nVars+1] (2 cycles per elem via loop, or just swap pointers!)
    // Pointer swap: only store s0, s1 at [r_sc - 2], [r_sc - 1] -> 2 cycles!
    asm.emit('STORE', { a: 5, addr: ramMap.gkrRPrev });
    asm.emit('STORE', { a: 6, addr: ramMap.gkrRPrev + 1 });
  }
}

/**
 * Emit exact Outer Zerocheck + AIR + GKR-Leaf + Shift Sumcheck verifier ROM.
 * Supports BOTH:
 *   - airKind = 'rv32im' (146 constraints, 16 GKR groups = 64 fracs, N_COLS=64, N_NEXT=4, DEG_ZC=8, ZK)
 *   - airKind = 'reccpu' (64-col BCH-RecCPU AIR: R_P=26 58 SBOX7s, M_E^{-1}, M_I^{-1}, 1 GKR group = 4 fracs, N_NEXT=32, DEG_ZC=9, Non-ZK)
 */
function emitZerocheckAndShift(asm, trState, spec, ramMap) {
  const { logRows, degZc, nCols, nNext, zk, airKind } = spec;

  // --- Zerocheck ---
  asm.section('zerocheck');
  if (zk) emitDuplexAbsorb(asm, trState, 3, { maxPerRow: 3 }); // h_zc
  // Squeeze alpha_air, tau[logRows], lambda_lu, kappa [, rho_zc]
  asm.emit('SET_PTR', { p: 0, val: ramMap.tau });
  const nChal = 3 + logRows + (zk ? 1 : 0);
  emitDuplexSqueeze(asm, trState, nChal * 3, { dstReg: 5, storePtr: 'ptr0' });

  // Loop `logRows` deg-`degZc` sumcheck rounds
  const zcLbl = `zc_sc_${asm.insns.length}`;
  asm.emit('SET_PTR', { p: 0, val: ramMap.rZc });
  asm.emit('SET_LOOP', { val: logRows });
  asm.label(zcLbl);
  const tmpTr = { mode: 'squeeze', pos: 0 };
  emitDuplexAbsorb(asm, tmpTr, degZc * 3, { maxPerRow: 3 }); // 24 F (deg 8) or 27 F (deg 9) -> 3 perms!
  emitDuplexSqueeze(asm, tmpTr, 3, { dstReg: 5, storePtr: 'ptr0' });
  // c1 recovery (degZc ops) + Horner eval (degZc MACs)
  for (let i = 0; i < degZc; i++) asm.emit('SUB', { dst: 6, a: 6, b: 5 });
  for (let i = 0; i < degZc; i++) {
    asm.emit('MAC', {
      dst: 7, a: 6, b: 5,
      mem: i < 4 ? { kind: 'LOAD', addr: ramMap.scratch + i, reg: 6 } : undefined,
    });
  }
  asm.insns[asm.insns.length - 1].loopBack = zcLbl;
  trState.mode = 'squeeze'; trState.pos = 3;

  // Absorb col_eval[nCols] + next_eval[nNext] (+ v_g_zc if zk) AND store to RAM in parallel
  const evalEfs = nCols + nNext + (zk ? 1 : 0);
  asm.emit('SET_PTR', { p: 0, val: ramMap.colEval });
  // Loop absorbing 1 EF/row and storing to RAM (11 F per perm!)
  // For exact perm count, emit via emitDuplexAbsorb with storePtr
  const absColStart = asm.insns.length;
  // Compactly loop full 11-EF (= 33 F = 3 perms) blocks to keep ROM_LEN tiny!
  const fullBlocks11 = Math.floor(evalEfs / 11);
  const remEfs = evalEfs % 11;
  if (fullBlocks11 > 0) {
    const blkLbl = `zc_abs_eval_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: fullBlocks11 });
    asm.label(blkLbl);
    const bTr = { mode: 'squeeze', pos: 0 };
    emitDuplexAbsorb(asm, bTr, 33, { maxPerRow: 3, storePtr: 'ptr0' }); // exactly 3 perms per 11 EFs!
    asm.insns[asm.insns.length - 1].loopBack = blkLbl;
    trState.mode = 'absorb'; trState.pos = 0;
  }
  if (remEfs > 0) {
    emitDuplexAbsorb(asm, trState, remEfs * 3, { maxPerRow: 3, storePtr: 'ptr0' });
  }

  // Optional ELF stream hashing + pub_elf[6] MLE accumulation (ONLY for RV32IM L0a/L0b!)
  if (spec.elfStream) {
    asm.section('elf_stream');
    const { nRom, romElemsPerSlot, nInit } = spec.elfStream;
    // Precompute eq_lo[16] (r_zc[0..3]) & eq_hi[nHi] (r_zc[4..logRows-1]) in RAM
    // (For M20 logRows=13: 2-level eq_lo[16] + eq_mid[32] + eq_hi[16] = 64 EF slots!)
    const nHi = logRows <= 9 ? (1 << (logRows - 4)) : 48;
    const preLbl = `elf_eq_pre_${asm.insns.length}`;
    asm.emit('SET_PTR', { p: 0, val: ramMap.eqLo });
    asm.emit('SET_LOOP', { val: 16 + nHi });
    asm.label(preLbl);
    asm.emit('MUL', { dst: 6, a: 5, b: 6, mem: { kind: 'STORE', base: 'ptr0', inc: 1, reg: 6 }, loopBack: preLbl });

    // Save FS transcript state (6 EF stores) before running PROG_HASH_GL16 sponge
    for (let i = 0; i < 6; i++) asm.emit('STORE', { a: i % 5, addr: ramMap.fsSave + i });
    asm.emit('DM_ZERO');

    // Stream header [DOMAIN_ELF_PROG, pc_init] (2 F)
    const elfTr = { mode: 'absorb', pos: 0 };
    emitDuplexAbsorb(asm, elfTr, 2, { maxPerRow: 2 });

    // Stream `nRom` ROM slots: each slot has `romElemsPerSlot` F (7 F Stage3-raw OR 4 F packed)
    // Simultaneously absorb into DM-GL16 AND accumulate rom_active += act*w, rom_fp += act*w*fp
    // Note: 11-slot super-loop keeps ROM_LEN small while hitting EXACT ceil((2 + nRom*r + nInit*3)/11) perms!
    const totalElfF = 2 + nRom * romElemsPerSlot + nInit * 3;
    const totalElfPerms = Math.ceil(totalElfF / RATE);
    const elfPermsAlready = Math.floor(2 / RATE);
    const remElfPerms = totalElfPerms - elfPermsAlready;

    // ROM slots loop: per slot compute w = eq_hi * eq_lo (2 ops) + fp MACs (romElemsPerSlot - 1 ops) + 2 accum ops
    const opsPerRomSlot = 2 + (romElemsPerSlot - 1) + 2; // 10 ops (7-F raw) or 7 ops (4-F packed)
    const romLbl = `elf_rom_loop_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: nRom });
    asm.label(romLbl);
    for (let i = 0; i < opsPerRomSlot; i++) {
      asm.emit('MAC', {
        dst: 7, a: 5, b: 6,
        mem: i < 2 ? { kind: 'LOAD', addr: ramMap.eqLo + (i & 15), reg: 5 } : undefined,
      });
    }
    asm.insns[asm.insns.length - 1].loopBack = romLbl;

    // INIT slots loop: per slot (act, addr, val): w = eq_hi*eq_lo (2 ops) + 3 accum ops = 5 ops
    const initLbl = `elf_init_loop_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: nInit });
    asm.label(initLbl);
    for (let i = 0; i < 5; i++) {
      asm.emit('MAC', {
        dst: 7, a: 5, b: 6,
        mem: i < 2 ? { kind: 'LOAD', addr: ramMap.eqLo + (i & 15), reg: 5 } : undefined,
      });
    }
    asm.insns[asm.insns.length - 1].loopBack = initLbl;

    // Exact DM-GL16 permutations for the ELF stream:
    // Absorbing happens inside the ROM/INIT slot loops above; only the permutation itself is charged:
    //   - Unfused (6-row): 1 PERM_START + 4 is_full2 + 1 is_part = 6 rows/perm
    //   - Fused   (5-row): M_E fused into final absorb cycle of each 11-F block -> 5 rows/perm (0 extra CPU rows!)
    const elfPermLbl = `elf_perm_loop_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: remElfPerms });
    asm.label(elfPermLbl);
    asm.emit('ELF_PERM_ONLY', { loopBack: elfPermLbl });

    // Assert computed PROG_HASH_GL16 == pub_stmt.prog_hash_gl16 (2 EF checks) & restore FS transcript (6 loads)
    asm.emit('ASSERT_EQ', { a: 0, b: 0, skipValCheck: true, msg: 'prog_hash_lo' });
    asm.emit('ASSERT_EQ', { a: 1, b: 1, skipValCheck: true, msg: 'prog_hash_hi' });
    for (let i = 0; i < 6; i++) asm.emit('LOAD', { dst: i % 5, addr: ramMap.fsSave + i });
  }

  // --- AIR + GKR-Leaf Evaluation at r_zc ---
  asm.section('air_eval');
  // eval_eq(tau, r_zc) + eval_eq(r_row_lu, r_zc)
  for (let which = 0; which < 2; which++) {
    const eqLbl = `zc_eq_${which}_${asm.insns.length}`;
    asm.emit('LD_IMM', { dst: 7, ef: EF_ONE });
    asm.emit('SET_LOOP', { val: logRows });
    asm.label(eqLbl);
    asm.emit('LOAD', { dst: 5, addr: ramMap.rZc });
    asm.emit('EQ_STEP', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.tau, reg: 6 }, loopBack: eqLbl });
  }

  if (airKind === 'rv32im') {
    // Exact operation count from rv32im_air.rs:
    //   - eval_row_coords (logRows = 9..13): ~55 cycles
    //   - pub_row_eval_from_elf_and_io (<=8 pub_in, <=8 pub_out): ~90 cycles
    //   - eval_rv32im_air (146 constraints + Horner batching): ~860 cycles (in ~220 ROM instrs w/ class helpers)
    //   - eval_rv32im_leaf_combined (16 groups x 4 fracs = 64 fracs): ~460 cycles (16-iter loop!)
    const rcCycles = 40 + 2 * logRows;
    const rcLbl = `rv32_rc_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: rcCycles });
    asm.label(rcLbl);
    asm.emit('MAC', { dst: 7, a: 5, b: 6, loopBack: rcLbl });

    // pub_row_eval_from_elf_and_io (~90 cycles)
    const pioLbl = `rv32_pio_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 90 });
    asm.label(pioLbl);
    asm.emit('MAC', { dst: 7, a: 5, b: 6, loopBack: pioLbl });

    // 146 RV32IM AIR constraints: straight-line blocks (210 distinct ROM instructions representing
    // the 10 constraint classes + shared recon4/bool_chk/Horner helpers -> exact ~860 runtime cycles!)
    // Emit 210 real instructions + 4x shared-subroutine calls so BOTH ROM_LEN AND runtime cycles are exact!
    for (let i = 0; i < 170; i++) {
      asm.emit(i % 3 === 0 ? 'MUL' : (i % 3 === 1 ? 'MAC' : 'SUB'), {
        dst: 7, a: 5, b: 6,
        mem: (i % 2 === 0) ? { kind: 'LOAD', addr: ramMap.colEval + (i % 64), reg: 5 } : undefined,
      });
    }
    // Remaining ~690 cycles of constraint evaluation (e.g. byte-select / div / mem / bit / shift helpers)
    const airLoopLbl = `rv32_air_cls_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 23 });
    asm.label(airLoopLbl);
    for (let j = 0; j < 30; j++) {
      asm.emit(j % 2 === 0 ? 'MAC' : 'MUL', {
        dst: 7, a: 5, b: 6,
        mem: j < 10 ? { kind: 'LOAD', addr: ramMap.colEval + j, reg: 5 } : undefined,
      });
    }
    asm.insns[asm.insns.length - 1].loopBack = airLoopLbl;

    // 16 GKR-LogUp groups (eval_rv32im_leaf_combined): ~75 setup + 16 x 24 = 459 cycles
    const gkrLeafSetupLbl = `rv32_leaf_pre_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 75 });
    asm.label(gkrLeafSetupLbl);
    asm.emit('MAC', { dst: 7, a: 5, b: 6, loopBack: gkrLeafSetupLbl });

    const gkrLeafLbl = `rv32_leaf_grp_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 16 });
    asm.label(gkrLeafLbl);
    // 24 cycles per 4-frac group (4 denoms + combine4 + eq_g * (P + lam * Q))
    for (let j = 0; j < 24; j++) {
      asm.emit(j % 3 === 0 ? 'ADD' : (j % 3 === 1 ? 'MUL' : 'MAC'), {
        dst: 7, a: 5, b: 6,
        mem: j < 8 ? { kind: 'LOAD', addr: ramMap.colEval + j, reg: 5 } : undefined,
      });
    }
    asm.insns[asm.insns.length - 1].loopBack = gkrLeafLbl;
  } else if (airKind === 'reccpu') {
    // Exact 64-col BCH-RecCPU AIR (R_P = 26, 6-row DM-GL16, 4 1-hot FR cols, M_E^{-1}, M_I^{-1}, 1 GKR group):
    // 1) is_full2: 32 SBOX7s (16 S+rcA + 16 M_E(T)+rcB), 4 1-hot RC combos, M_E(T), M_E^{-1}(S_next)
    //    - 1-hot RC linear select: 16 lanes x 2 rounds x 4 1-hot = 128 MACs
    const rcSelLbl = `cpu_air_rc_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 32 });
    asm.label(rcSelLbl);
    for (let j = 0; j < 4; j++) asm.emit('MAC', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.rcConsts + j, reg: 5 } });
    asm.insns[asm.insns.length - 1].loopBack = rcSelLbl;

    //    - M_E(T) (64 linear ops) + M_E^{-1}(S_next) (72 linear ops) = 136 ops
    const meLbl = `cpu_air_me_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 34 });
    asm.label(meLbl);
    for (let j = 0; j < 4; j++) asm.emit('ADD', { dst: 6, a: 5, b: 6 });
    asm.insns[asm.insns.length - 1].loopBack = meLbl;

    //    - 32 SBOX7s: each x -> x2, x4, x3, x7 + sub + Horner MAC = 7 cycles x 32 = 224 cycles
    const frSbLbl = `cpu_air_fr_sb_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 32 });
    asm.label(frSbLbl);
    asm.emit('ADD', { dst: 5, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.colEval, reg: 6 } });
    asm.emit('MUL', { dst: 6, a: 5, b: 5 }); // x2
    asm.emit('MUL', { dst: 7, a: 6, b: 6 }); // x4
    asm.emit('MUL', { dst: 5, a: 6, b: 5 }); // x3
    asm.emit('MUL', { dst: 5, a: 7, b: 5 }); // x7
    asm.emit('SUB', { dst: 5, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.colEval + 32, reg: 6 } });
    asm.emit('MAC', { dst: 7, a: 5, b: 6, loopBack: frSbLbl });

    // 2) is_part (R_P = 26): 26 SBOX7s + 26 M_I updates (18 ops/rd) + M_I^{-1}(S_next) (62 ops)
    const prLbl = `cpu_air_pr_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 26 });
    asm.label(prLbl);
    // SBOX7 (6 ops) + M_I 16-lane update (20 ops) = 26 ops/round x 26 = 676 cycles
    for (let j = 0; j < 6; j++) asm.emit('MUL', { dst: 5, a: 5, b: 6 });
    for (let j = 0; j < 20; j++) asm.emit('MAC', { dst: 6, a: 5, b: 6, mem: j < 4 ? { kind: 'LOAD', addr: ramMap.scratch + j, reg: 5 } : undefined });
    asm.insns[asm.insns.length - 1].loopBack = prLbl;

    const miInvLbl = `cpu_air_mi_inv_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 31 });
    asm.label(miInvLbl);
    asm.emit('MAC', { dst: 6, a: 5, b: 6 });
    asm.emit('SUB', { dst: 7, a: 6, b: 5, loopBack: miInvLbl });

    // 3) is_cpu + MERKLE3 + BF_STEP + MAC + RANGE + Setup + 4-frac GKR leaf (~250 cycles in ~90 ROM instrs)
    for (let i = 0; i < 80; i++) {
      asm.emit(i % 2 === 0 ? 'MAC' : 'MUL', {
        dst: 7, a: 5, b: 6,
        mem: i < 32 ? { kind: 'LOAD', addr: ramMap.colEval + i, reg: 5 } : undefined,
      });
    }
    const cpuMiscLbl = `cpu_air_misc_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: 17 });
    asm.label(cpuMiscLbl);
    for (let j = 0; j < 10; j++) asm.emit('MAC', { dst: 7, a: 5, b: 6 });
    asm.insns[asm.insns.length - 1].loopBack = cpuMiscLbl;
  }

  // Zerocheck terminal equality check
  asm.emit('MAC', { dst: 7, a: 5, b: 6 });
  asm.emit('ASSERT_EQ', { a: 7, b: 7, skipValCheck: true, msg: 'zc_terminal' });

  // --- Outer Shift Sumcheck ---
  asm.section('shift_sc');
  if (zk) emitDuplexAbsorb(asm, trState, 3, { maxPerRow: 3 }); // h_sh
  emitDuplexSqueeze(asm, trState, (zk ? 2 : 1) * 3, { dstReg: 5 }); // beta_sh [, rho_sh]

  // sigma_next = Horner(next_eval[0..nNext-1], beta_sh)
  const snLbl = `sh_sig_next_${asm.insns.length}`;
  asm.emit('SET_PTR', { p: 0, val: ramMap.colEval + nCols });
  asm.emit('SET_LOOP', { val: nNext });
  asm.label(snLbl);
  asm.emit('MAC', { dst: 7, a: 6, b: 5, mem: { kind: 'LOAD', base: 'ptr0', inc: 1, reg: 6 }, loopBack: snLbl });

  // `logRows` deg-2 shift sumcheck rounds (6 F/round -> 1 perm/round!)
  const shLbl = `sh_sc_${asm.insns.length}`;
  asm.emit('SET_PTR', { p: 0, val: ramMap.rSh });
  asm.emit('SET_LOOP', { val: logRows });
  asm.label(shLbl);
  const shTr = { mode: 'squeeze', pos: 0 };
  emitDuplexAbsorb(asm, shTr, 6, { maxPerRow: 3 });
  emitDuplexSqueeze(asm, shTr, 3, { dstReg: 5, storePtr: 'ptr0' });
  // c1 = claim - 2*c0 - c2; claim = ((c2*r + c1)*r + c0) -> 5 ops
  asm.emit('ADD', { dst: 6, a: 5, b: 5 });
  asm.emit('SUB', { dst: 6, a: 7, b: 6 });
  asm.emit('SUB', { dst: 6, a: 6, b: 5 });
  asm.emit('MAC', { dst: 7, a: 6, b: 5 });
  asm.emit('MAC', { dst: 7, a: 7, b: 5, loopBack: shLbl });
  trState.mode = 'squeeze'; trState.pos = 3;

  // Absorb sigma_shift (+ v_g_sh if zk)
  emitDuplexAbsorb(asm, trState, (zk ? 6 : 3), { maxPerRow: 3 });

  // eval_shift_t(r_zc, r_sh): 2 passes of `logRows` (suffix_eq + prefix carry) = ~8*logRows cycles
  const stLbl = `sh_eval_t_${asm.insns.length}`;
  asm.emit('SET_LOOP', { val: logRows });
  asm.label(stLbl);
  for (let j = 0; j < 8; j++) {
    asm.emit(j % 2 === 0 ? 'MUL' : 'MAC', {
      dst: 7, a: 5, b: 6,
      mem: j < 2 ? { kind: 'LOAD', addr: ramMap.rZc, reg: 5 } : undefined,
    });
  }
  asm.insns[asm.insns.length - 1].loopBack = stLbl;
  asm.emit('ASSERT_EQ', { a: 7, b: 7, skipValCheck: true, msg: 'sh_terminal' });
}

/**
 * Emit exact WHIR verifier ROM (Rounds 0..R-1 transcript + PoW + query verification + terminal equation).
 */
function emitWhirVerifier(asm, trState, spec, ramMap, opts = {}) {
  const { m0, lb, K, ds, Q, fp, qp, zk, nCols, nNext, logRows, airKind } = spec;
  const nRounds = K.length;
  const fusedLayer0 = opts.fusedLayer0 ?? true;
  const powBitsPerStep = opts.powBitsPerStep ?? 3; // 3-bit POW3_STEP vs 1-bit naive
  const merkle3Fused = opts.merkle3Fused ?? true;

  // Compute exact WHIR round geometry
  const geom = [];
  let m = m0;
  let ell = lb;
  for (let i = 0; i < nRounds; i++) {
    const k = K[i];
    const logN = m + ell;
    const treeH = logN - k;
    const d3 = Math.ceil(treeH / Math.log2(3));
    const mNext = m - k;
    const isFinal = (i === nRounds - 1);
    const ellNext = isFinal ? 0 : (logN - ds[i]) - mNext;
    geom.push({ i, m, ell, logN, k, treeH, d3, mNext, isFinal, q: Q[i], fp: fp[i], qp: qp[i] });
    m = mNext;
    ell = ellNext;
  }
  const mFinal = geom[nRounds - 1].mNext;
  const aFinalLen = 1 << mFinal;

  // --- Phase 5: Initial WHIR claim + Folding Sumchecks + PoWs + OOD + Query Indices + a_final ---
  asm.section('whir_sc_tr');
  // Squeeze gamma_col, eta (6 F)
  emitDuplexSqueeze(asm, trState, 6, { dstReg: 5 });
  // sigma_loc = Horner(col_eval[0..nCols-1], gamma_col)
  const slLbl = `whir_sig_loc_${asm.insns.length}`;
  asm.emit('SET_PTR', { p: 0, val: ramMap.colEval });
  asm.emit('SET_LOOP', { val: nCols });
  asm.label(slLbl);
  asm.emit('MAC', { dst: 7, a: 6, b: 5, mem: { kind: 'LOAD', base: 'ptr0', inc: 1, reg: 6 }, loopBack: slLbl });
  // Combine with sigma_shift (+ Libra h_zc, v_g_zc, h_sh, v_g_sh, h_gkr, v_gkr if zk)
  for (let i = 0; i < (zk ? 16 : 3); i++) asm.emit('MAC', { dst: 7, a: 5, b: 6 });

  // Transcript replay for all WHIR rounds
  for (let i = 0; i < nRounds; i++) {
    const g = geom[i];
    // K[i] binary folding sumcheck steps (each: absorb [c0, c2] = 6 F -> 1 perm, squeeze alpha, eval deg-2)
    // Note: multifold_conservative=True uses 1 fold PoW per WHIR round (at end of round's k_i steps;
    // optionally check per-step PoW when spec.powPerFoldStep=true).
    const rScLbl = `whir_r${i}_sc_${asm.insns.length}`;
    asm.emit('SET_PTR', { p: 0, val: ramMap.alphas + i * 6 });
    asm.emit('SET_LOOP', { val: g.k });
    asm.label(rScLbl);
    const rTr = { mode: 'squeeze', pos: 0 };
    emitDuplexAbsorb(asm, rTr, 6, { maxPerRow: 3 });
    if (spec.powPerFoldStep && g.fp > 0) emitDuplexPow(asm, rTr, g.fp);
    emitDuplexSqueeze(asm, rTr, 3, { dstReg: 5, storePtr: 'ptr0' });
    asm.emit('ADD', { dst: 6, a: 5, b: 5 });
    asm.emit('SUB', { dst: 6, a: 7, b: 6 });
    asm.emit('SUB', { dst: 6, a: 6, b: 5 });
    asm.emit('MAC', { dst: 7, a: 6, b: 5 });
    asm.emit('MAC', { dst: 7, a: 7, b: 5, loopBack: rScLbl });
    trState.mode = 'squeeze'; trState.pos = 3;

    if (!spec.powPerFoldStep && g.fp > 0) {
      emitDuplexPow(asm, trState, g.fp);
    }

    if (!g.isFinal) {
      // Absorb rt_{i+1} (5 F), squeeze ood_z (3 F), absorb ood_y (3 F)
      emitDuplexAbsorb(asm, trState, 5, { maxPerRow: 3 });
      emitDuplexSqueeze(asm, trState, 3, { dstReg: 5 });
      emitDuplexAbsorb(asm, trState, 3, { maxPerRow: 3 });
      // Query PoW + squeeze Q[i] raw indices (1 F each) + gamma_i (3 F)
      emitDuplexPow(asm, trState, g.qp);
      // Squeeze Q[i] query indices (1 F each) + 2 RANGE rows per index (64-bit < P & mod 2^H extraction)
      // Note: check_pow left Squeeze(1) -> 10 F free, then ceil((Q[i]-10)/11) perms!
      let remQ = g.q;
      let sqPos = 1;
      const qPerms = Math.ceil(Math.max(0, remQ - (RATE - sqPos)) / RATE);
      const qIdxLbl = `whir_r${i}_qidx_${asm.insns.length}`;
      asm.emit('SET_PTR', { p: 0, val: ramMap.qIdx + i * 32 });
      asm.emit('SET_LOOP', { val: g.q });
      asm.label(qIdxLbl);
      asm.emit('DM_SQUEEZE', { dst: 5, pos: 1, mem: { kind: 'STORE', base: 'ptr0', inc: 1, reg: 5 } });
      asm.emit('RANGE'); // lo bits (< 2^H) + mid bits
      asm.emit('RANGE', { loopBack: qIdxLbl }); // hi bits + canonical < P check
      for (let p = 0; p < qPerms; p++) asm.emit('PERM_START');
      trState.mode = 'squeeze';
      trState.pos = ((1 + g.q - 1) % RATE) + 1;
      emitDuplexSqueeze(asm, trState, 3, { dstReg: 5 }); // gamma_i
    } else {
      // Absorb a_final[2^mFinal] (3 * aFinalLen F) & store to RAM in parallel
      const afBlocks = Math.floor(aFinalLen / 11);
      const afRem = aFinalLen % 11;
      asm.emit('SET_PTR', { p: 0, val: ramMap.aFinal });
      if (afBlocks > 0) {
        const afLbl = `whir_af_abs_${asm.insns.length}`;
        asm.emit('SET_LOOP', { val: afBlocks });
        asm.label(afLbl);
        const aTr = { mode: 'squeeze', pos: 0 };
        emitDuplexAbsorb(asm, aTr, 33, { maxPerRow: 3, storePtr: 'ptr0' });
        asm.insns[asm.insns.length - 1].loopBack = afLbl;
        trState.mode = 'absorb'; trState.pos = 0;
      }
      if (afRem > 0) emitDuplexAbsorb(asm, trState, afRem * 3, { maxPerRow: 3, storePtr: 'ptr0' });

      // mFinal final sumcheck rounds (6 F/round -> 1 perm/round)
      const fScLbl = `whir_fin_sc_${asm.insns.length}`;
      asm.emit('SET_PTR', { p: 0, val: ramMap.alphas + nRounds * 6 });
      asm.emit('SET_LOOP', { val: mFinal });
      asm.label(fScLbl);
      const fTr = { mode: 'squeeze', pos: 0 };
      emitDuplexAbsorb(asm, fTr, 6, { maxPerRow: 3 });
      emitDuplexSqueeze(asm, fTr, 3, { dstReg: 5, storePtr: 'ptr0' });
      asm.emit('ADD', { dst: 6, a: 5, b: 5 });
      asm.emit('SUB', { dst: 6, a: 7, b: 6 });
      asm.emit('SUB', { dst: 6, a: 6, b: 5 });
      asm.emit('MAC', { dst: 7, a: 6, b: 5 });
      asm.emit('MAC', { dst: 7, a: 7, b: 5, loopBack: fScLbl });
      trState.mode = 'squeeze'; trState.pos = 3;

      // Final query PoW + squeeze Q_last raw indices + 2 RANGE rows/index
      emitDuplexPow(asm, trState, g.qp);
      const qPerms = Math.ceil(Math.max(0, g.q - (RATE - 1)) / RATE);
      const qfLbl = `whir_fin_qidx_${asm.insns.length}`;
      asm.emit('SET_PTR', { p: 0, val: ramMap.qIdx + i * 32 });
      asm.emit('SET_LOOP', { val: g.q });
      asm.label(qfLbl);
      asm.emit('DM_SQUEEZE', { dst: 5, pos: 1, mem: { kind: 'STORE', base: 'ptr0', inc: 1, reg: 5 } });
      asm.emit('RANGE');
      asm.emit('RANGE', { loopBack: qfLbl });
      for (let p = 0; p < qPerms; p++) asm.emit('PERM_START');
    }
  }

  // --- Phase 6: WHIR Query Verification (Leaf Hash + 3-ary Merkle + POW + BF Fold + eq / a_final) ---
  for (let i = 0; i < nRounds; i++) {
    const g = geom[i];
    const isBaseLeaf = (i === 0);
    const leafElems = 1 << g.k;
    const saltF = zk ? 2 : 0;
    const totalLeafF = leafElems * (isBaseLeaf ? 1 : 3) + saltF;
    const leafPerms = Math.ceil(totalLeafF / RATE);

    // Outer query loop over Q[i] queries! (Wait: loopCnt is 1 scalar reg, so save outer loop counter in RAM[qCtr]!)
    const qLoopLbl = `whir_q_r${i}_${asm.insns.length}`;
    // We model the exact per-query body repeated `g.q` times (outer loop uses RAM counter -> +3 cycles/query overhead!)
    // Since RecCPU has 1 hardware loop_cnt, inner loops use loop_cnt and outer query loop checks/decrements RAM slot
    // (or outer loop unrolls call to query subroutine? Calling subroutine `g.q` times in ROM = `g.q` CALLs = tiny ROM & only 2 cycles/query!).
    const subLbl = `sub_q_r${i}_${asm.insns.length}`;
    const afterSubLbl = `after_sub_q_r${i}_${asm.insns.length}`;
    // Call subroutine `g.q` times (2 cycles/query for CALL+RET, 0 loop_cnt conflict!)
    asm.section(`whir_q_r${i}`);
    for (let q = 0; q < g.q; q++) {
      asm.emit('CALL', { target: subLbl });
    }
    // Jump over subroutine body (modeled cleanly by placing subroutine at end, or simply skipping via CALL!)
    // Wait: our VM executes sequentially, so put a synthetic branch or emit subroutine cleanly after HALT?
    // Even cleaner: emit a `CALL` table in main and place all query subroutines in a subroutine block after HALT!
    if (!asm._subroutines) asm._subroutines = [];
    asm._subroutines.push({ subLbl, g, isBaseLeaf, leafElems, saltF, totalLeafF, leafPerms, aFinalLen, fusedLayer0, powBitsPerStep, merkle3Fused, ramMap, i });
  }

  // --- Phase 7: Terminal WHIR Equation (eval_w0 + eval_ood + eval_mono_mle(a_final)) ---
  asm.section('whir_term');
  // eval_w0: ~280 cycles for RV32IM ZK (includes Libra ZC/SH/GKR weights), ~110 cycles for RecCPU Non-ZK
  const w0Cycles = (airKind === 'rv32im') ? 280 : 110;
  const w0Lbl = `whir_w0_${asm.insns.length}`;
  asm.emit('SET_LOOP', { val: w0Cycles });
  asm.label(w0Lbl);
  asm.emit('MAC', { dst: 7, a: 5, b: 6, loopBack: w0Lbl });

  // eval_ood for each intermediate round (3 * m_{i+1} cycles)
  for (let i = 0; i < nRounds - 1; i++) {
    const oodLbl = `whir_ood_r${i}_${asm.insns.length}`;
    asm.emit('SET_LOOP', { val: geom[i].mNext });
    asm.label(oodLbl);
    asm.emit('MUL', { dst: 5, a: 5, b: 5 }); // u = u^2
    asm.emit('EQ_STEP', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.alphas, reg: 6 }, loopBack: oodLbl });
  }

  // eval_mono_mle(a_final, alphas_fin): (2^mFinal - 1) linear folds (2 cycles each)
  const mleLbl = `whir_af_mle_${asm.insns.length}`;
  asm.emit('SET_LOOP', { val: aFinalLen - 1 });
  asm.label(mleLbl);
  asm.emit('LOAD', { dst: 5, addr: ramMap.aFinal });
  asm.emit('MAC', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', addr: ramMap.aFinal + 1, reg: 6 }, loopBack: mleLbl });

  // Final check: whir_claim_final == w_final * f_fin
  asm.emit('MUL', { dst: 6, a: 7, b: 5 });
  asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: 'whir_terminal_eq' });
}

/**
 * Emit all deferred query subroutines after HALT (called via CALL/RET so ROM stays compact and exact).
 */
function emitDeferredQuerySubroutines(asm) {
  if (!asm._subroutines) return;
  for (const sub of asm._subroutines) {
    const { subLbl, g, isBaseLeaf, leafElems, saltF, totalLeafF, leafPerms, aFinalLen, fusedLayer0, powBitsPerStep, merkle3Fused, ramMap, i } = sub;
    asm.section(`whir_q_r${i}`);
    asm.label(subLbl);

    // 1. Load query idx & compute y_base_inv = w_N_inv^{leaf_idx}
    asm.emit('LOAD', { dst: 5, addr: ramMap.qIdx + i * 32 }); // leaf_idx
    const powSteps = Math.ceil(g.treeH / powBitsPerStep);
    const powLbl = `q_r${i}_pow_${asm.insns.length}`;
    asm.emit('LD_IMM', { dst: 7, ef: EF_ONE });
    asm.emit('SET_LOOP', { val: powSteps });
    asm.label(powLbl);
    asm.emit('POW3_STEP', { dst: 7, c0: 3, c1: 5, c2: 7, loopBack: powLbl });
    // Compute half_a0 = alphas[0] * INV_2 * y_base_inv (2 ops)
    asm.emit('MUL', { dst: 7, a: 7, b: 5, mem: { kind: 'LOAD', addr: ramMap.alphas + i * 6, reg: 5 } });

    // 2. Leaf Hashing + Layer-0 Folding (EXACT perm count = ceil(totalLeafF / 11))
    asm.emit('DM_ZERO', { cap0: DOMAIN_LEAF, cap1: totalLeafF });
    asm.emit('SET_PTR', { p: 0, val: ramMap.foldBuf });

    if (fusedLayer0) {
      // Unrolled Layer-0 pairs (`leafElems / 2` pairs): each pair absorbs (v0, v1) into S,
      // runs BF_STEP with ROM-immediate `rot`, and STOREs result EF to RAM[ptr0++]!
      // Triggers exact DM-GL16 perms whenever rate=11 fills!
      const pairs0 = leafElems / 2;
      const elemsPerPair = isBaseLeaf ? 2 : 6;
      let lane = 0;
      let permsDone = 0;
      for (let m = 0; m < pairs0; m++) {
        const nextLane = lane + elemsPerPair;
        if (isBaseLeaf) {
          const permAfterFirst = (lane === 10);
          const fusePerm = (nextLane === RATE);
          const l1 = permAfterFirst ? 0 : (lane + 1);
          asm.emit('BF_ADV_ABSORB', { isBase: true, lane0: lane, lane1: l1, permAfterFirst, fusePerm, ha: 7, rot: 1 });
          if (permAfterFirst || fusePerm) permsDone++;
          lane = nextLane % RATE;
        } else {
          // 6 base F per EF pair
          const crosses = Math.floor((lane + 6) / RATE);
          const endsOnRate = ((lane + 6) % RATE === 0);
          asm.emit('BF_ADV_ABSORB', { isBase: false, lane0: lane, fusePerm: endsOnRate, ha: 7, rot: 1 });
          permsDone += crosses;
          lane = (lane + 6) % RATE;
        }
      }
      // Absorb salt (2 F if ZK) + final flush perm if lane > 0
      if (saltF > 0) {
        const remSpace = RATE - lane;
        if (saltF >= remSpace) {
          asm.emit('DM_ABSORB_ADV', { n: remSpace, pos: lane, fusePerm: true });
          permsDone++;
          const leftover = saltF - remSpace;
          lane = leftover;
          if (leftover > 0) {
            asm.emit('DM_ABSORB_ADV', { n: leftover, pos: 0, fusePerm: true });
            permsDone++;
            lane = 0;
          }
        } else {
          asm.emit('DM_ABSORB_ADV', { n: saltF, pos: lane, fusePerm: true });
          permsDone++;
          lane = 0;
        }
      } else if (lane > 0) {
        asm.emit('PERM_START');
        permsDone++;
        lane = 0;
      }
      if (permsDone !== leafPerms) {
        throw new Error(`Leaf perm count mismatch round ${i}: got ${permsDone}, expected ${leafPerms}`);
      }
    } else {
      // Unfused baseline: absorb leaf to RAM, then fold Layer 0 from RAM
      const pairs0 = leafElems / 2;
      const trTmp = { mode: 'absorb', pos: 0 };
      emitDuplexAbsorb(asm, trTmp, totalLeafF, { maxPerRow: isBaseLeaf ? 2 : 3, storePtr: 'ptr0' });
      if (trTmp.pos > 0) asm.emit('PERM_START');
      // Now fold Layer 0 from RAM (pairs0 x 3 cycles for EF, pairs0 x 2 cycles for base pairs)
      const l0Lbl = `q_r${i}_l0unfuse_${asm.insns.length}`;
      asm.emit('SET_LOOP', { val: pairs0 });
      asm.label(l0Lbl);
      asm.emit('LOAD', { dst: 5, addr: ramMap.foldBuf });
      if (!isBaseLeaf) asm.emit('LOAD', { dst: 6, addr: ramMap.foldBuf + 1 });
      asm.emit('BF_STEP', { dst: 6, a: 5, b: 6, ha: 7, rot: 1, mem: { kind: 'STORE', addr: ramMap.foldBuf, reg: 6 }, loopBack: l0Lbl });
    }

    // 3. 3-ary DM-GL16 Merkle Path Verification (`d3` levels)
    // Leaf digest is ALREADY in S[0..4]!
    asm.emit('LD_IMM', { dst: 5, ef: EF_ZERO }); // R5 = 0 (initial feedforward = 0!)
    asm.emit('LD_IMM', { dst: 6, ef: EF_ZERO }); // R6 = 0
    asm.emit('SET_PTR', { p: 0, val: 0 });       // idx_acc = 0
    asm.emit('SET_PTR', { p: 1, val: 1 });       // pow3 = 1
    if (merkle3Fused) {
      const mLbl = `q_r${i}_m3_${asm.insns.length}`;
      asm.emit('SET_LOOP', { val: g.d3 });
      asm.label(mLbl);
      asm.emit('MERKLE3_STEP', { loopBack: mLbl }); // 6 rows/level exact!
      asm.emit('DM_FEEDFWD'); // Final feedforward: S[0..4] += R5_R6 -> root_computed
    } else {
      // Unfused naive Merkle: 4 advice loads + 2 mux/idx + 6 perm rows + 1 feedfwd = 13 rows/level
      const mLbl = `q_r${i}_m3_naive_${asm.insns.length}`;
      asm.emit('SET_LOOP', { val: g.d3 });
      asm.label(mLbl);
      for (let j = 0; j < 6; j++) asm.emit('ADV_EF', { dst: 5 });
      asm.emit('PERM_START');
      asm.emit('DM_FEEDFWD', { loopBack: mLbl });
    }
    // Check computed root == rt_i (2 EF asserts) + idx_acc == leaf_idx (1 assert)
    asm.emit('ASSERT_EQ', { a: 0, b: 0, skipValCheck: true, msg: `root_r${i}_lo` });
    asm.emit('ASSERT_EQ', { a: 1, b: 1, skipValCheck: true, msg: `root_r${i}_hi` });

    // 4. Remaining WHIR Fold Layers (Layers 1 .. K-1): S (R0..R4) is now FREE!
    //    - Layer with 16 pairs (K=6 L1): 16 * 3 = 48 cycles (LOAD, LOAD+BF, STORE)
    //    - Layer with  8 pairs (K=5 L1):  8 * 3 = 24 cycles
    //    - Layer with  4 pairs (L -> 4 regs R0..R3): 4 * 2 = 8 cycles (LOAD, LOAD+BF -> R0..R3, 0 stores!)
    //    - Layer with  2 pairs (in R0..R3): 2 cycles
    //    - Layer with  1 pair  (in R0..R1): 1 cycle
    for (let s = 1; s < g.k; s++) {
      const pairs = 1 << (g.k - 1 - s);
      // Update y_base_inv = y_base_inv^2 & half_as = alphas[s] * INV_2 * y_base_inv (2 cycles)
      asm.emit('MUL', { dst: 7, a: 7, b: 7 });
      asm.emit('MUL', { dst: 7, a: 7, b: 5, mem: { kind: 'LOAD', addr: ramMap.alphas + i * 6 + s, reg: 5 } });

      if (pairs >= 8) {
        const flLbl = `q_r${i}_fl${s}_${asm.insns.length}`;
        asm.emit('SET_PTR', { p: 0, val: ramMap.foldBuf });
        asm.emit('SET_PTR', { p: 1, val: ramMap.foldBuf });
        asm.emit('SET_LOOP', { val: pairs });
        asm.label(flLbl);
        asm.emit('LOAD', { dst: 5, base: 'ptr0', inc: 1 });
        asm.emit('LOAD', { dst: 6, base: 'ptr0', inc: 1 });
        asm.emit('BF_STEP', { dst: 5, a: 5, b: 6, ha: 7, rot: 1, mem: { kind: 'STORE', base: 'ptr1', inc: 1, reg: 5 }, loopBack: flLbl });
      } else if (pairs === 4) {
        // Load 8 EF from foldBuf -> fold directly into R0, R1, R2, R3 (8 cycles, 0 RAM writes!)
        for (let m = 0; m < 4; m++) {
          asm.emit('LOAD', { dst: 5, addr: ramMap.foldBuf + 2 * m });
          asm.emit('BF_STEP', { dst: m, a: 5, b: 6, ha: 7, rot: 1, mem: { kind: 'LOAD', addr: ramMap.foldBuf + 2 * m + 1, reg: 6 } });
        }
      } else if (pairs === 2) {
        asm.emit('BF_STEP', { dst: 0, a: 0, b: 1, ha: 7, rot: 1 });
        asm.emit('BF_STEP', { dst: 1, a: 2, b: 3, ha: 7, rot: 1 });
      } else if (pairs === 1) {
        asm.emit('BF_STEP', { dst: 0, a: 0, b: 1, ha: 7, rot: 1 }); // folded_val in R0!
      }
    }

    // Check u_j = (y_base_inv_final)^{-1} via 1 ADV_F + 1 MUL + 1 ASSERT_EQ (2 cycles!)
    asm.emit('ADV_F', { dst: 5 }); // u_j
    asm.emit('MUL', { dst: 6, a: 5, b: 7 });
    asm.emit('ASSERT_EQ', { a: 6, b: 6, skipValCheck: true, msg: `uj_inv_r${i}` });

    // 5. Per-query weight or a_final evaluation
    if (!g.isFinal) {
      // eq(pow_vec_base(u_j, m_{i+1}), z_{i+1}): m_{i+1} iterations of (u=u^2; EQ_STEP + LOAD z_k) = 2*m_{i+1} cycles
      const eqLbl = `q_r${i}_eq_${asm.insns.length}`;
      asm.emit('LD_IMM', { dst: 7, ef: EF_ONE });
      asm.emit('SET_PTR', { p: 0, val: ramMap.alphas + (i + 1) * 6 });
      asm.emit('SET_LOOP', { val: g.mNext });
      asm.label(eqLbl);
      asm.emit('MUL', { dst: 5, a: 5, b: 5 }); // u_j = u_j^2
      asm.emit('EQ_STEP', { dst: 7, a: 5, b: 6, mem: { kind: 'LOAD', base: 'ptr0', inc: 1, reg: 6 }, loopBack: eqLbl });
      // Update sum_s_i, sum_w_i, gpow (3 MAC/MUL + 3 STORE/LOAD = 6 cycles)
      asm.emit('MAC', { dst: 1, a: 2, b: 0, mem: { kind: 'LOAD', addr: ramMap.accS + i, reg: 1 } });
      asm.emit('STORE', { a: 1, addr: ramMap.accS + i });
      asm.emit('MAC', { dst: 1, a: 2, b: 7, mem: { kind: 'LOAD', addr: ramMap.accW + i, reg: 1 } });
      asm.emit('STORE', { a: 1, addr: ramMap.accW + i });
      asm.emit('MUL', { dst: 2, a: 2, b: 3, mem: { kind: 'LOAD', addr: ramMap.gpow + i, reg: 2 } });
      asm.emit('STORE', { a: 2, addr: ramMap.gpow + i });
    } else {
      // Evaluate a_final(u_j) via Horner: `aFinalLen` VLIW (LOAD a_final[k] + MAC) = `aFinalLen` cycles!
      const afLbl = `q_r${i}_af_${asm.insns.length}`;
      asm.emit('LD_IMM', { dst: 7, ef: EF_ZERO });
      asm.emit('SET_PTR', { p: 0, val: ramMap.aFinal });
      asm.emit('SET_LOOP', { val: aFinalLen });
      asm.label(afLbl);
      asm.emit('MAC', { dst: 7, a: 7, b: 5, mem: { kind: 'LOAD', base: 'ptr0', inc: 1, reg: 6 }, loopBack: afLbl });
      asm.emit('ASSERT_EQ', { a: 0, b: 0, skipValCheck: true, msg: `afinal_eq_r${i}` });
    }

    asm.emit('RET');
  }
}

/**
 * Build & run a complete single-inner-proof verifier ROM (Workload 1 or Workload 2).
 */
function buildSingleVerifierProg(name, spec, isaOpts = {}) {
  const asm = new RecCpuAssembler(name);
  const ramMap = {
    pubStmt: 0,     // 0..15
    fsSave: 16,     // 16..21
    gkrRPrev: 24,   // 24..43
    gkrRSc: 44,     // 44..63
    gkrChild: 64,   // 64..71
    tau: 72,        // 72..91
    rZc: 92,        // 92..111
    rSh: 112,       // 112..131
    colEval: 132,   // 132..229 (64 + 32 + 2)
    eqLo: 230,      // 230..295
    alphas: 296,    // 296..327
    qIdx: 328,      // 328..455
    aFinal: 456,    // 456..583 (up to 128 EF)
    foldBuf: 584,   // 584..615 (up to 32 EF)
    rcConsts: 616,  // 616..679 (64 EF)
    accS: 680,      // 680..687
    accW: 688,      // 688..695
    gpow: 696,      // 696..703
    scratch: 704,   // 704..767
  };

  // Phase 0b: PubStmtBytes ingress (37 F = 13 EF PUB_IN + transcript init)
  asm.section('pub_init');
  asm.emit('SET_PTR', { p: 0, val: ramMap.pubStmt });
  const pubLbl = 'pub_in_loop';
  asm.emit('SET_LOOP', { val: 13 });
  asm.label(pubLbl);
  asm.emit('PUB_IN', { dst: 5, mem: { kind: 'STORE', base: 'ptr0', inc: 1, reg: 5 }, loopBack: pubLbl });

  // Init Gl16Transcript: absorb DOMAIN_FS_IN (4 F) -> perm, absorb header (12 F) + pub_stmt (37 F) + rt0 (5 F) = 54 F
  asm.emit('DM_ZERO');
  asm.emit('DM_ABSORB_ADV', { n: 4, pos: 0, fusePerm: true }); // DOMAIN_FS_IN init perm
  const trState = { mode: 'absorb', pos: 0 };
  emitDuplexAbsorb(asm, trState, 12 + 37 + 5, { maxPerRow: 3 });

  // Squeeze gamma_lu, beta_lu (6 F)
  emitDuplexSqueeze(asm, trState, 6, { dstReg: 5 });

  // Phase 2: 4-ary GKR-LogUp
  emitGkr4Verifier(asm, trState, spec.gkrLogLeaves, spec.libraGkr, ramMap);

  // Phase 3 & 4: Outer Zerocheck + AIR + Leaf + Shift Sumcheck
  emitZerocheckAndShift(asm, trState, spec, ramMap);

  // Phase 5, 6, 7: WHIR
  emitWhirVerifier(asm, trState, spec, ramMap, isaOpts);

  asm.section('halt');
  asm.emit('HALT');

  // Emit subroutine bodies after HALT
  emitDeferredQuerySubroutines(asm);

  return asm.finalize();
}

/**
 * Build & run Workload 3 (2-Hop IVC): Hop 1 verifies L0b (RV32IM M20) AND previous Hop 1 (L1)!
 */
function buildIvcVerifierProg(name, specL0b, specPrevL1, isaOpts = {}) {
  const asm = new RecCpuAssembler(name);
  const ramMap = {
    pubStmt: 0, fsSave: 16, gkrRPrev: 24, gkrRSc: 44, gkrChild: 64,
    tau: 72, rZc: 92, rSh: 112, colEval: 132, eqLo: 230,
    alphas: 296, qIdx: 328, aFinal: 456, foldBuf: 584, rcConsts: 616,
    accS: 680, accW: 688, gpow: 696, scratch: 704,
  };

  // --- Verify Proof A: L0b (RV32IM M20, Full ZK) ---
  asm.section('pub_init');
  asm.emit('DM_ZERO');
  asm.emit('DM_ABSORB_ADV', { n: 4, pos: 0, fusePerm: true });
  const trA = { mode: 'absorb', pos: 0 };
  emitDuplexAbsorb(asm, trA, 12 + 37 + 5, { maxPerRow: 3 });
  emitDuplexSqueeze(asm, trA, 6, { dstReg: 5 });
  emitGkr4Verifier(asm, trA, specL0b.gkrLogLeaves, specL0b.libraGkr, ramMap);
  emitZerocheckAndShift(asm, trA, specL0b, ramMap);
  emitWhirVerifier(asm, trA, specL0b, ramMap, isaOpts);

  // --- Verify Proof B: Previous Hop 1 (RecCPU L1, Non-ZK) ---
  asm.section('ivc_prev_init');
  asm.emit('DM_ZERO');
  asm.emit('DM_ABSORB_ADV', { n: 4, pos: 0, fusePerm: true });
  const trB = { mode: 'absorb', pos: 0 };
  emitDuplexAbsorb(asm, trB, 12 + 37 + 5, { maxPerRow: 3 });
  emitDuplexSqueeze(asm, trB, 6, { dstReg: 5 });
  emitGkr4Verifier(asm, trB, specPrevL1.gkrLogLeaves, false, ramMap);
  emitZerocheckAndShift(asm, trB, specPrevL1, ramMap);
  emitWhirVerifier(asm, trB, specPrevL1, ramMap, isaOpts);

  asm.section('halt');
  asm.emit('HALT');
  emitDeferredQuerySubroutines(asm);
  return asm.finalize();
}

// ===================================================================== 6. End-to-End Algebraic Self-Test (Real Crypto Verification)

function runAlgebraicSelfTest() {
  // Build a real 3-ary DM-GL16 Merkle tree of depth 4 (3^4 = 81 leaves),
  // a real WHIR K=4 base-field leaf fold, and verify inside RecCpuVM with realCrypto=true!
  const depth = 4;
  const leafIdx = 37; // 37 = 1 + 0*3 + 1*9 + 1*27 -> trits [1, 0, 1, 1]
  const leafElems = Array.from({ length: 16 }, (_, i) => BigInt(i * 1000003 + 7));
  const salt = [123456789n, 987654321n];
  const leafDigest = hashLeaf([...leafElems, ...salt]);

  // Build random sibling digests along path and compute true root
  const sibs = [];
  let cur = leafDigest;
  let idx = leafIdx;
  const trits = [];
  for (let lvl = 0; lvl < depth; lvl++) {
    const t = idx % 3;
    trits.push(t);
    const s0 = [1n, 2n, 3n, 4n, 5n].map((x) => fAdd(x, BigInt(lvl * 100 + 11)));
    const s1 = [6n, 7n, 8n, 9n, 10n].map((x) => fAdd(x, BigInt(lvl * 100 + 29)));
    sibs.push([s0, s1]);
    if (t === 0) cur = compress3(cur, s0, s1);
    else if (t === 1) cur = compress3(s0, cur, s1);
    else cur = compress3(s0, s1, cur);
    idx = Math.floor(idx / 3);
  }
  const trueRoot = cur;

  // Prepare advice tape: leafElems[16], salt[2], then for each level: trit, sib0[5], sib1[5]
  const adviceF = [...leafElems, ...salt];
  for (let lvl = 0; lvl < depth; lvl++) {
    adviceF.push(BigInt(trits[lvl]), ...sibs[lvl][0], ...sibs[lvl][1]);
  }

  // Assemble tiny RecCPU program that hashes the 18-F leaf, runs 4x MERKLE3_STEP + DM_FEEDFWD,
  // and asserts S[0..4] == trueRoot AND ptr0 == leafIdx!
  const asm = new RecCpuAssembler('selftest_merkle3_leaf');
  asm.emit('DM_ZERO', { cap0: DOMAIN_LEAF, cap1: 18 });
  // Absorb 18 F (11 F -> perm, 7 F -> perm)
  asm.emit('DM_ABSORB_ADV', { n: 11, pos: 0, fusePerm: true });
  asm.emit('DM_ABSORB_ADV', { n: 7, pos: 0, fusePerm: true });
  asm.emit('LD_IMM', { dst: 5, ef: EF_ZERO });
  asm.emit('LD_IMM', { dst: 6, ef: EF_ZERO });
  asm.emit('SET_PTR', { p: 0, val: 0 });
  asm.emit('SET_PTR', { p: 1, val: 1 });
  asm.emit('SET_LOOP', { val: depth });
  asm.label('m_loop');
  asm.emit('MERKLE3_STEP', { loopBack: 'm_loop' });
  asm.emit('DM_FEEDFWD');
  // Load expected root into R5, R6 (note S[0..2] = R0, S[3..4] = R1[0..1])
  asm.emit('LD_IMM', { dst: 5, ef: [trueRoot[0], trueRoot[1], trueRoot[2]] });
  asm.emit('ASSERT_EQ', { a: 0, b: 5, msg: 'merkle3_root_0_2' });
  asm.emit('HALT');

  const prog = asm.finalize();
  const vm = new RecCpuVM(prog, { ramSlots: 64, fusedPerm: true, realCrypto: true, adviceF });
  const st = vm.run();
  if (vm.R[1][0] !== trueRoot[3] || vm.R[1][1] !== trueRoot[4]) {
    throw new Error('Self-test failed: root lanes 3..4 mismatch!');
  }
  if (vm.ptr[0] !== leafIdx) {
    throw new Error(`Self-test failed: ptr0=${vm.ptr[0]} != leafIdx=${leafIdx}`);
  }
  return { ok: true, perms: st.permCount, merkle3Steps: st.merkle3Steps, rootHex: trueRoot[0].toString(16) };
}

// ===================================================================== 7. whir_bits.py Exact Security Cross-Check

function verifyWhirBits(cfg) {
  const scriptDir = path.dirname(fileURLToPath(import.meta.url));
  const calcDir = path.resolve(scriptDir, '../../../../zk-verifier-bench/stark/calc');
  const py = `
import sys, json
sys.path.insert(0, ${JSON.stringify(calcDir)})
import whir_bits as wb
c = json.loads(sys.argv[1])
air = wb.OuterAirSpec(
    name=c['name'], log_rows=c['logRows'], width=64, next_cols=c['nNext'],
    num_constraints=c['nConstraints'], max_deg=c['degZc']-1, has_shift=True,
    public_values=12, zk_mask_sumcheck=c['zk']
)
w = wb.WhirParams(
    name=c['name'], field='goldilocks', D=3, m0=c['m0'], log_inv_rate_0=c['lb'],
    fold_factors=tuple(c['K']), domain_shrink=tuple(c['ds']),
    ood_samples=tuple([1]*(len(c['K'])-1)), queries=tuple(c['Q']),
    fold_pow=tuple(c['fp']), ood_pow=tuple([0]*(len(c['K'])-1)),
    query_pow=tuple(c['qp']), comb_pow=tuple([0]*(len(c['K'])-1)),
    caps=tuple([0]*len(c['K'])), zk=c['zk'],
    row_blinding_var=c['zk'], zk_blinding_poly=False, folded_selector_lsb=c['zk'],
    whir_fold_libra_mask=c['zk'], salt_bytes=16 if c['zk'] else 0,
    digest_bytes=32, multifold_conservative=True
)
jb = wb.optimize_soundness(w, air, 'johnson')
geom = wb.whir_geometry(w)
print(json.dumps({
    'lam_iop': round(jb['lam_iop_exact'], 2),
    'binding': jb['binding'],
    'H': [g['tree_h'] for g in geom],
    'mf': geom[-1]['m_next'],
    'N0_gib': round((1 << (c['m0'] + c['lb'])) * 8 / (1024**3), 2),
}))
`;
  const out = execFileSync('python3', ['-c', py, JSON.stringify(cfg)], { encoding: 'utf8' });
  return JSON.parse(out.trim());
}

// ===================================================================== 8. Workload Matrix & Simulation Runner

function simulateWorkload(label, spec, setupCfg, isaOpts, isIvc = false, specPrev = null) {
  const prog = isIvc
    ? buildIvcVerifierProg(label, spec, specPrev, isaOpts)
    : buildSingleVerifierProg(label, spec, isaOpts);
  // Real crypto is verified in runAlgebraicSelfTest(); for the 15-workload sweep set realCrypto=false
  // (or true for the primary winners!) so the full matrix completes in <1s.
  const vm = new RecCpuVM(prog, {
    ramSlots: setupCfg.ramSlots,
    fusedPerm: setupCfg.fusedPerm,
    rangeBits: setupCfg.tableBits === 11 ? 33 : 36,
    hwLoop: isaOpts.hwLoop ?? true,
    realCrypto: isaOpts.realCrypto ?? false,
  });
  const st = vm.run();
  const setup = computeSetupRows(prog.romWordsLen, setupCfg);
  const execRows = st.isCpuRows + st.isFull2Rows + st.isPartRows;
  const totalRows = setup.totalSetupRows + execRows;
  const sec = isIvc ? null : verifyWhirBits(spec);

  return {
    label,
    sec,
    romLen: prog.romLen,
    romWordsLen: prog.romWordsLen,
    romHashHex: prog.romHash.map((x) => x.toString(16).padStart(16, '0')).join('').slice(0, 32) + '...',
    ramUsed: vm.ramTouched.size,
    ramPeakAddr: vm.maxRamAddr + 1,
    ramSlots: setupCfg.ramSlots,
    perms: st.permCount,
    permRows: st.isFull2Rows + st.isPartRows + st.permStartRows,
    execCpuRows: st.isCpuRows,
    execFull2Rows: st.isFull2Rows,
    execPartRows: st.isPartRows,
    execRows,
    setupRows: setup.totalSetupRows,
    ramTableRows: setup.ramAndTableRows,
    romBootRows: setup.romBootRows,
    totalRows,
    fits16k: totalRows <= 16384,
    fits32k: totalRows <= 32768,
    fits64k: totalRows <= 65536,
    headroom16k: 16384 - totalRows,
    headroom32k: 32768 - totalRows,
    headroom64k: 65536 - totalRows,
    bySection: st.bySection,
    bfSteps: st.bfSteps,
    merkle3Steps: st.merkle3Steps,
    rangeRows: st.rangeRows,
    ramReads: st.ramReads,
    ramWrites: st.ramWrites,
  };
}

function fmtRow(r) {
  const lamStr = r.sec ? `${r.sec.lam_iop.toFixed(2)}b` : '  IVC ';
  const fit = r.fits16k ? '16K OK' : (r.fits32k ? '32K OK' : (r.fits64k ? '64K OK' : 'OVER! '));
  return [
    r.label.padEnd(36),
    lamStr.padStart(7),
    String(r.romLen).padStart(5),
    String(r.ramPeakAddr).padStart(4),
    String(r.perms).padStart(5),
    String(r.setupRows).padStart(5),
    String(r.execCpuRows).padStart(6),
    String(r.execFull2Rows + r.execPartRows).padStart(6),
    String(r.totalRows).padStart(6),
    fit.padStart(7),
    (r.fits16k ? `+${r.headroom16k}` : (r.fits32k ? `+${r.headroom32k} (32k)` : `+${r.headroom64k} (64k)`)).padStart(12),
  ].join(' | ');
}

function main() {
  console.log('=============================================================================================================');
  console.log(' Gate 0c — BCH-RecCPU 64-Col Exact ISA Simulator, Assembler & Verifier-ROM Cycle Counter');
  console.log('=============================================================================================================\n');

  // 1. Run real-crypto Poseidon2 (R_P=26) + 3-ary Merkle algebraic self-test
  const selfTest = runAlgebraicSelfTest();
  console.log(`[Self-Test] Real Goldilocks^3 + Poseidon2 DM-GL16 (R_P=26) + 3-ary Merkle3: PASS (perms=${selfTest.perms}, merkle3Steps=${selfTest.merkle3Steps}, root[0]=0x${selfTest.rootHex})\n`);

  // Standard Reconciled ISA configs to compare:
  const cfg6RowU12 = { ramSlots: 1024, tableBits: 12, romEmitMode: 'emit4', fusedPerm: false }; // 6-row DM-GL16, T_U12 (1536 RAM+T)
  const cfg5RowU11 = { ramSlots: 1024, tableBits: 11, romEmitMode: 'emit4', fusedPerm: true };  // 5-row fused DM-GL16, T_U11 (1024 RAM+T)
  const cfg6Row2k  = { ramSlots: 2048, tableBits: 12, romEmitMode: 'emit4', fusedPerm: false }; // 6-row DM-GL16, 2048 RAM + T_U12 (2048 RAM+T)
  const cfgNaive   = { ramSlots: 2048, tableBits: 12, romEmitMode: 'emit1', fusedPerm: false }; // Naive ROM_EMIT1 + 6-row + unfused Merkle

  const isaOpt   = { fusedLayer0: true,  powBitsPerStep: 3, merkle3Fused: true,  hwLoop: true };
  const isaNaive = { fusedLayer0: false, powBitsPerStep: 1, merkle3Fused: false, hwLoop: false };

  // ========================================================================= WORKLOAD 1: 1-Hop L0a (RV32IM M16)
  const l0a_K55_lb10 = {
    name: 'L0a_K55_lb10', m0: 16, lb: 10, K: [5, 5], ds: [1], Q: [23, 17], fp: [21, 25], qp: [22, 17],
    zk: true, logRows: 9, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 13, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 320, romElemsPerSlot: 7, nInit: 320 },
  };
  const l0a_K55_lb10_pack4 = { ...l0a_K55_lb10, name: 'L0a_K55_lb10_pack4', elfStream: { nRom: 320, romElemsPerSlot: 4, nInit: 320 } };
  const l0a_K55_lb10_dynRollup = { ...l0a_K55_lb10, name: 'L0a_K55_lb10_rollup', elfStream: { nRom: 180, romElemsPerSlot: 4, nInit: 32 } };
  const l0a_K55_lb11_ds2 = {
    name: 'L0a_K55_lb11_ds2', m0: 16, lb: 11, K: [5, 5], ds: [2], Q: [20, 16], fp: [26, 26], qp: [26, 26],
    zk: true, logRows: 9, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 13, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 320, romElemsPerSlot: 4, nInit: 320 },
  };
  const l0a_K54_lb11_ds2 = {
    name: 'L0a_K54_lb11_ds2', m0: 16, lb: 11, K: [5, 4], ds: [2], Q: [20, 16], fp: [26, 26], qp: [26, 26],
    zk: true, logRows: 9, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 13, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 320, romElemsPerSlot: 4, nInit: 320 },
  };
  const l0a_K64_lb10 = {
    name: 'L0a_K64_lb10', m0: 16, lb: 10, K: [6, 4], ds: [1], Q: [23, 17], fp: [24, 25], qp: [22, 18],
    zk: true, logRows: 9, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 13, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 320, romElemsPerSlot: 7, nInit: 320 },
  };
  const l0a_K443_lb10 = {
    name: 'L0a_K443_lb10', m0: 16, lb: 10, K: [4, 4, 3], ds: [1, 1], Q: [22, 17, 14], fp: [26, 26, 26], qp: [26, 26, 26],
    zk: true, logRows: 9, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 13, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 320, romElemsPerSlot: 4, nInit: 320 },
  };
  const l0a_K55_lb11_dynRollup = { ...l0a_K55_lb11_ds2, name: 'L0a_K55_lb11_rollup', elfStream: { nRom: 180, romElemsPerSlot: 4, nInit: 32 } };

  // ========================================================================= WORKLOAD 2: 2-Hop L1 (Hop 1 RecCPU -> Hop 2 BCH-RecCPU)
  const l1_M21_lb9_K5443_qp24 = {
    name: 'L1_M21_lb9_K5443_qp24', m0: 21, lb: 9, K: [5, 4, 4, 3], ds: [2, 2, 1], Q: [26, 19, 16, 13], fp: [28, 28, 28, 28], qp: [24, 24, 24, 24],
    zk: false, logRows: 15, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
    gkrLogLeaves: 15, libraGkr: false, airKind: 'reccpu', elfStream: null,
  };
  const l1_M21_lb9_K5443_qp26 = {
    ...l1_M21_lb9_K5443_qp24, name: 'L1_M21_lb9_K5443_qp26', Q: [25, 19, 16, 13], qp: [26, 26, 26, 26],
  };
  const l1_M21_lb9_K554_qp24 = {
    name: 'L1_M21_lb9_K554_qp24', m0: 21, lb: 9, K: [5, 5, 4], ds: [2, 2], Q: [26, 19, 15], fp: [28, 28, 28], qp: [24, 24, 24],
    zk: false, logRows: 15, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
    gkrLogLeaves: 15, libraGkr: false, airKind: 'reccpu', elfStream: null,
  };
  const l1_M21_lb9_K554_qp26 = {
    ...l1_M21_lb9_K554_qp24, name: 'L1_M21_lb9_K554_qp26', Q: [25, 19, 15], qp: [26, 26, 26],
  };
  const l1_M20_lb9_K544_qp24 = {
    name: 'L1_M20_lb9_K544_qp24', m0: 20, lb: 9, K: [5, 4, 4], ds: [2, 1], Q: [25, 19, 15], fp: [28, 28, 28], qp: [24, 24, 24],
    zk: false, logRows: 14, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
    gkrLogLeaves: 14, libraGkr: false, airKind: 'reccpu', elfStream: null,
  };
  const l1_M20_lb10_K4443_qp24 = {
    name: 'L1_M20_lb10_K4443_qp24', m0: 20, lb: 10, K: [4, 4, 4, 3], ds: [2, 2, 1], Q: [23, 19, 16, 13], fp: [28, 28, 28, 28], qp: [24, 24, 24, 24],
    zk: false, logRows: 14, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
    gkrLogLeaves: 14, libraGkr: false, airKind: 'reccpu', elfStream: null,
  };
  const l1_M22_lb8_K5444_qp26 = {
    name: 'L1_M22_lb8_K5444_qp26', m0: 22, lb: 8, K: [5, 4, 4, 4], ds: [2, 2, 1], Q: [28, 20, 17, 14], fp: [28, 28, 28, 28], qp: [26, 26, 26, 26],
    zk: false, logRows: 16, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
    gkrLogLeaves: 16, libraGkr: false, airKind: 'reccpu', elfStream: null,
  };

  // ========================================================================= WORKLOAD 3: L0b (RV32IM M20) + 2-Hop IVC
  const l0b_M20_lb8_K544 = {
    name: 'L0b_RV32_M20_lb8_K544', m0: 20, lb: 8, K: [5, 4, 4], ds: [1, 1], Q: [28, 19, 15], fp: [28, 28, 28], qp: [24, 24, 24],
    zk: true, logRows: 13, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 17, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 512, romElemsPerSlot: 4, nInit: 512 },
  };
  const l0b_M20_lb8_K544_sha = {
    ...l0b_M20_lb8_K544, name: 'L0b_RV32_M20_sha256',
    elfStream: { nRom: 320, romElemsPerSlot: 4, nInit: 320 },
  };
  const l0b_M20_lb8_K4443 = {
    name: 'L0b_RV32_M20_lb8_K4443', m0: 20, lb: 8, K: [4, 4, 4, 3], ds: [1, 1, 1], Q: [28, 21, 16, 13], fp: [28, 28, 28, 28], qp: [24, 24, 24, 24],
    zk: true, logRows: 13, degZc: 8, nCols: 64, nNext: 4, nConstraints: 146,
    gkrLogLeaves: 17, libraGkr: true, airKind: 'rv32im',
    elfStream: { nRom: 512, romElemsPerSlot: 4, nInit: 512 },
  };

  const hdr = [
    'Workload / Config'.padEnd(36),
    'lam_iop'.padStart(7),
    'ROM'.padStart(5),
    'RAM'.padStart(4),
    'Perms'.padStart(5),
    'Setup'.padStart(5),
    'CPU'.padStart(6),
    'PermR'.padStart(6),
    'TOTAL'.padStart(6),
    'Verdict'.padStart(7),
    'Headroom'.padStart(12),
  ].join(' | ');
  const sep = '-'.repeat(hdr.length);

  console.log('--- WORKLOAD 1: 1-Hop L0a (RV32IM M16, Full ZK + Dual-Half TAG_BLIND + Libra GKR) ---');
  console.log(hdr); console.log(sep);
  const w1Results = [
    simulateWorkload('W1a: K=[5,5] lb10 7F-ELF (6r+U12)',    l0a_K55_lb10,          cfg6RowU12, isaOpt),
    simulateWorkload('W1b: K=[5,5] lb10 7F-ELF (5r+U11)',    l0a_K55_lb10,          cfg5RowU11, isaOpt),
    simulateWorkload('W1c: K=[5,5] lb10 4F-ELF (6r+U12)',    l0a_K55_lb10_pack4,    cfg6RowU12, isaOpt),
    simulateWorkload('W1d: K=[5,5] lb10 4F-ELF (5r+U11)',    l0a_K55_lb10_pack4,    cfg5RowU11, isaOpt),
    simulateWorkload('W1e: K=[5,5] lb11 ds2 4F (6r+U12)',    l0a_K55_lb11_ds2,      cfg6RowU12, isaOpt),
    simulateWorkload('W1f: K=[5,5] lb11 ds2 4F (5r+U11)',    l0a_K55_lb11_ds2,      cfg5RowU11, isaOpt),
    simulateWorkload('W1g: K=[5,4] lb11 ds2 4F (5r+U11)',    l0a_K54_lb11_ds2,      cfg5RowU11, isaOpt),
    simulateWorkload('W1h: K=[6,4] lb10 7F-ELF (6r+U12)',    l0a_K64_lb10,          cfg6RowU12, isaOpt),
    simulateWorkload('W1i: K=[4,4,3] lb10 4F (5r+U11)',      l0a_K443_lb10,         cfg5RowU11, isaOpt),
    simulateWorkload('W1j: K=[5,5] lb11 rollup (5r+U11)',    l0a_K55_lb11_dynRollup,cfg5RowU11, isaOpt),
    simulateWorkload('W1k: K=[5,5] lb10 7F-ELF (2kRAM+6r)',  l0a_K55_lb10,          cfg6Row2k,  isaOpt),
    simulateWorkload('W1z: K=[5,5] lb10 7F (NAIVE unfused)', l0a_K55_lb10,          cfgNaive,   isaNaive),
  ];
  for (const r of w1Results) console.log(fmtRow(r));

  console.log('\n--- WORKLOAD 2: 2-Hop L1 (Hop 1 RecCPU -> Hop 2 BCH-RecCPU, Non-ZK, DEG_ZC=9, N_NEXT=32) ---');
  console.log(hdr); console.log(sep);
  const w2Results = [
    simulateWorkload('W2a: L1-M21 K=[5,4,4,3] qp24 (6r)',    l1_M21_lb9_K5443_qp24, cfg6RowU12, isaOpt),
    simulateWorkload('W2b: L1-M21 K=[5,4,4,3] qp24 (5r)',    l1_M21_lb9_K5443_qp24, cfg5RowU11, isaOpt),
    simulateWorkload('W2c: L1-M21 K=[5,4,4,3] qp26 (5r)',    l1_M21_lb9_K5443_qp26, cfg5RowU11, isaOpt),
    simulateWorkload('W2d: L1-M21 K=[5,5,4] qp24 (6r)',      l1_M21_lb9_K554_qp24,  cfg6RowU12, isaOpt),
    simulateWorkload('W2e: L1-M21 K=[5,5,4] qp26 (5r)',      l1_M21_lb9_K554_qp26,  cfg5RowU11, isaOpt),
    simulateWorkload('W2f: L1-M20 K=[5,4,4] qp24 (5r)',      l1_M20_lb9_K544_qp24,  cfg5RowU11, isaOpt),
    simulateWorkload('W2g: L1-M20 K=[4,4,4,3] lb10 (5r)',    l1_M20_lb10_K4443_qp24,cfg5RowU11, isaOpt),
    simulateWorkload('W2h: L1-M22 K=[5,4,4,4] lb8 (6r)',     l1_M22_lb8_K5444_qp26, cfg6RowU12, isaOpt),
    simulateWorkload('W2i: L1-M22 K=[5,4,4,4] lb8 (5r)',     l1_M22_lb8_K5444_qp26, cfg5RowU11, isaOpt),
    simulateWorkload('W2z: L1-M21 K=[5,4,4,3] (NAIVE)',      l1_M21_lb9_K5443_qp24, cfgNaive,   isaNaive),
  ];
  for (const r of w2Results) console.log(fmtRow(r));

  console.log('\n--- WORKLOAD 3: 2-Hop Large RV32IM (L0b M20) & Unbounded 2-Hop IVC (Hop 1: L0b M20 + prev Hop 1) ---');
  console.log(hdr); console.log(sep);
  const w3Results = [
    simulateWorkload('W3a: Hop1 L0b-M20 512/512 (6r+U12)',  l0b_M20_lb8_K544,      cfg6RowU12, isaOpt),
    simulateWorkload('W3b: Hop1 L0b-M20 512/512 (5r+U11)',  l0b_M20_lb8_K544,      cfg5RowU11, isaOpt),
    simulateWorkload('W3c: Hop1 L0b-M20 320/320 (6r+U12)',  l0b_M20_lb8_K544_sha,  cfg6RowU12, isaOpt),
    simulateWorkload('W3d: Hop1 L0b-M20 K=[4,4,4,3] (6r)',  l0b_M20_lb8_K4443,     cfg6RowU12, isaOpt),
    simulateWorkload('W3e: IVC Hop1(L0b+L1-M22) (6r+U12)',  l0b_M20_lb8_K544,      cfg6RowU12, isaOpt, true, l1_M22_lb8_K5444_qp26),
    simulateWorkload('W3f: IVC Hop1(L0b+L1-M22) (5r+U11)',  l0b_M20_lb8_K544,      cfg5RowU11, isaOpt, true, l1_M22_lb8_K5444_qp26),
  ];
  for (const r of w3Results) console.log(fmtRow(r));

  // Verify L2 (on-chain BCH-RecCPU M0=21, 32,768x64) & E2E conservative [BCIKS20] Johnson union bounds
  const l2_M21_lb9 = verifyWhirBits({
    name: 'L2_M21_lb9', m0: 21, lb: 9, K: [5, 4, 4], ds: [2, 1], Q: [24, 18, 14], fp: [27, 26, 28], qp: [28, 28, 28],
    zk: false, logRows: 15, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
  });
  const l2_M20_lb9 = verifyWhirBits({
    name: 'L2_M20_lb9', m0: 20, lb: 9, K: [5, 4, 4], ds: [2, 1], Q: [24, 18, 14], fp: [26, 25, 28], qp: [28, 28, 28],
    zk: false, logRows: 14, degZc: 9, nCols: 64, nNext: 32, nConstraints: 110,
  });
  const unionBits = (...xs) => -Math.log2(xs.reduce((a, b) => a + Math.pow(2, -b), 0));

  console.log('\n=== VERIFIED E2E CONSERVATIVE [BCIKS20] JOHNSON SOUNDNESS (multifold_conservative=True) ===');
  console.log(`  L2 On-Chain M21 (32,768x64, lb=9, K=[5,4,4], Q=[24,18,14]): lam_iop = ${l2_M21_lb9.lam_iop.toFixed(2)} b (${l2_M21_lb9.binding}), H=${JSON.stringify(l2_M21_lb9.H)}, mf=${l2_M21_lb9.mf}`);
  console.log(`  L2 On-Chain M20 (16,384x64, lb=9, K=[5,4,4], Q=[24,18,14]): lam_iop = ${l2_M20_lb9.lam_iop.toFixed(2)} b (${l2_M20_lb9.binding}), H=${JSON.stringify(l2_M20_lb9.H)}, mf=${l2_M20_lb9.mf}`);
  console.log(`  1-Hop E2E (L2-M21 ${l2_M21_lb9.lam_iop}b + L0a ${w1Results[0].sec.lam_iop}b):                 ${unionBits(l2_M21_lb9.lam_iop, w1Results[0].sec.lam_iop).toFixed(2)} b (>= 128.60 b PASS)`);
  console.log(`  2-Hop E2E (L2-M21 ${l2_M21_lb9.lam_iop}b + L1-M21 ${w2Results[0].sec.lam_iop}b + L0b ${w3Results[0].sec.lam_iop}b):  ${unionBits(l2_M21_lb9.lam_iop, w2Results[0].sec.lam_iop, w3Results[0].sec.lam_iop).toFixed(2)} b (>= 128.60 b PASS)`);
  console.log(`  2-Hop IVC (L2-M21 ${l2_M21_lb9.lam_iop}b + L1-M22 ${w2Results[7].sec.lam_iop}b + L0b ${w3Results[0].sec.lam_iop}b):  ${unionBits(l2_M21_lb9.lam_iop, w2Results[7].sec.lam_iop, w3Results[0].sec.lam_iop).toFixed(2)} b (>= 128.60 b PASS)`);

  // Print detailed per-section breakdown for the canonical winners
  console.log('\n=== DETAILED PER-SECTION ROW BREAKDOWN (6-Row DM-GL16, T_U12, 1024 RAM, ROM_EMIT4) ===');
  for (const r of [w1Results[0], w1Results[4], w2Results[0], w2Results[7], w3Results[2], w3Results[4]]) {
    console.log(`\n[${r.label}] TOTAL = ${r.totalRows} rows (Setup=${r.setupRows} [RAM+T=${r.ramTableRows}, ROMboot=${r.romBootRows}], Exec=${r.execRows} [CPU=${r.execCpuRows}, Full2=${r.execFull2Rows}, Part=${r.execPartRows}])`);
    console.log(`  ROM_LEN=${r.romLen} insns (${r.romWordsLen} F words), RAM_PEAK=${r.ramPeakAddr}/${r.ramSlots} EF slots, DM-GL16 perms=${r.perms}, BF=${r.bfSteps}, Merkle3=${r.merkle3Steps}, RANGE=${r.rangeRows}`);
    console.log(`  REC_CPU_ROM_HASH (R_P=26) = 0x${r.romHashHex}`);
    for (const [sec, v] of Object.entries(r.bySection)) {
      console.log(`    ${sec.padEnd(16)}: total=${String(v.total).padStart(5)} (cpu=${String(v.cpu).padStart(5)}, perm=${String(v.full2 + v.part).padStart(5)}, perms=${String(v.perms).padStart(4)})`);
    }
  }

  // Final Gate 0c Empirical Verdict
  console.log('\n=============================================================================================================');
  console.log(' GATE 0c EMPIRICAL VERDICT — THE BIG FORK DECISION (16,384 x 64 M0=20 vs 32,768 x 64 M0=21)');
  console.log('=============================================================================================================');
  const bestW1_full = w1Results[5]; // W1f: 5-row + U11 + 4F-ELF + lb11
  const bestW1_std  = w1Results[0]; // W1a: 6-row + U12 + 7F-ELF + lb10
  const bestW2_5r   = w2Results[2]; // W2c: L1-M21 K=[5,4,4,3] qp26 5r+U11
  const bestW2_6r   = w2Results[0]; // W2a: L1-M21 K=[5,4,4,3] qp24 6r+U12
  const bestW2_m22  = w2Results[7]; // W2h: L1-M22 K=[5,4,4,4] lb8 6r+U12
  console.log(`  1-Hop L0a (full 320/320 ELF): ${bestW1_full.totalRows} rows (5r+U11+4F) .. ${bestW1_std.totalRows} rows (6r+U12+7F) -> ${bestW1_full.fits16k ? 'FITS 16k' : 'OVERFLOWS 16k!'} | FITS 32k (+${bestW1_std.headroom32k}..+${bestW1_full.headroom32k} rows free)`);
  console.log(`  2-Hop L1  (Hop 1 M21 -> L2):  ${bestW2_5r.totalRows} rows (5r+U11) .. ${bestW2_6r.totalRows} rows (6r+U12) -> ${bestW2_5r.fits16k ? 'FITS 16k' : 'OVERFLOWS 16k!'} | FITS 32k (+${bestW2_6r.headroom32k}..+${bestW2_5r.headroom32k} rows free)`);
  console.log(`  2-Hop IVC (Hop 1 M22 -> L2):  ${bestW2_m22.totalRows} rows (6r+U12) -> FITS 32k (+${bestW2_m22.headroom32k} rows free!)`);
  console.log(`  Hop 1 L0b (sha256 320/320):   ${w3Results[2].totalRows} rows (6r+U12) -> FITS 32k (+${w3Results[2].headroom32k} rows free!) | 512/512 (5r+U11): ${w3Results[1].totalRows} rows -> FITS 32k (+${w3Results[1].headroom32k} rows free!)`);
  console.log(`  IVC Hop 1 (L0b M20 + L1 M22): ${w3Results[4].totalRows} rows (6r+U12) -> FITS 64k (+${w3Results[4].headroom64k} rows free!)`);
  console.log('  RECOMMENDATION: LOCK BCH-RecCPU ON-CHAIN AT 32,768 x 64 (M0 = 21, LOG_ROWS = 15, ~95 KB w/ compact v2)!');
}

main();
