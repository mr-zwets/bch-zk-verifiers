// Exact Algebraic AIR Specification & Reference Evaluator for `BCH-RecCPU` (64-Column, N_NEXT=32, DEG_ZC=9):
//   - Hardened `DM-GL16` Poseidon2 (`t = 16, r = 11, c = 5`, `R_F = 8, R_P = 26`, S-box `x^7`)
//   - Exact `M_E^{-1} = (1/175) * ((5 I_4 - J_4) ⊗ circ(-4, 3, -11, 17))`
//   - Exact Sherman-Morrison `M_I^{-1}` (`1/40959` closed form, 0 scalar muls for lanes 1..15!)
//   - 6-Row `DM-GL16` Engine (`PERM_START` + 4 `is_full2` rows w/ 1-hot `f0..f3` + 1 `is_part` row for all 26 partial rounds!)
//   - 8 EF Registers (`R0..R7`) + Direct-VLIW Parallel `RAM LOAD(R1/R2/R5/R0)/STORE(R0/R5)`
//     + 1-cycle fused `BF_STEP`/`MAC`/`ADD`/`SUB`/`MUL` + `ROT_LO`/`SWAP_HI` + `DM_ABSORB`/`DM_FEEDFWD`
//     + `SET_SCALAR` + `RANGE_36` + `PUB_CONSUME` + `LOOP_DEC` + `HALT`
//   - Analytic `init` (`0..1023`) + `tail` (`N-1024..N-1`) windows: `2,048` EF RAM init/final + full `4,096` `T_U12` supply
//   - Boot window (`1024..2047`): hashes `N_ROM = 660` ROM instructions into `S[0..5] == REC_CPU_ROM_HASH[0..5]` at `BOOT_END_ROW = 2047`
//   - Zerocheck-Batched 4-Fraction GKR-LogUp Leaf (`m_0..m_3` deg 1, `d_0..d_3` strictly deg 1 -> `eq_leaf*(P + lam*Q)` deg 5 <= 9!)
import {
  P, INV_2, fMod, fAdd, fSub, fMul, fInv,
  efZero, efOne, efFromBase, efAdd, efSub, efScale, efAddBase, efMul, efSq, efEq,
  sha256, u32le, readU64le, evalEqJS,
} from '../../../recursive-rv32im/onchain/lib/js_ref.mjs';

export const T = 16;
export const RATE = 11;
export const CAP = 5;
export const R_F_HALF = 4;
export const R_P = 26;

export const N_COLS = 64;
export const N_NEXT = 32;
export const DEG_ZC = 9;
export const DEFAULT_LOG_ROWS = 15; // 32,768 rows (also supports 14 = 16,384 and 12 = 4,096 for toy traces)
export const N_ROM = 577;           // PC = 1..577 (64 boot blocks x 10 absorb w/ 1 overlap = 640 words -> 1,024 rows exact, lands on PC=1!)
export const BOOT_RATE = 10;
export const BOOT_BLOCKS = 64;
export const BOOT_START_ROW = 2048;
export const BOOT_END_ROW = 3071;
export const EXEC_START_ROW = 3072;

export const DOMAIN_ROM = 0x524543435055524fn; // "RECCPURO"
export const DOMAIN_NODE_3 = 0x524543334e4f4433n;

export const TAG_ROM = 1n;
export const TAG_RAM = 2n;
export const TAG_PUB = 3n;
export const TAG_U12 = 4n;

export const INV_175 = fInv(175n);
export const INV_40959 = fInv(40959n);

export const DIAG_16 = [
  P - 2n, 1n, 2n, 4n, 8n, 16n, 32n, 64n,
  128n, 256n, 512n, 1024n, 2048n, 4096n, 8192n, 16384n,
];
export const DIAG_16_INV = DIAG_16.map(fInv);

function deriveDmGl16Constants() {
  const total = 4 * T + R_P + 4 * T;
  const rcs = [];
  const prefix = Buffer.from('rec3-dm-gl16-rc-v1', 'ascii');
  let idx = 0;
  while (rcs.length < total) {
    const h = sha256(prefix, u32le(idx++));
    const v = readU64le(h, 0);
    if (v < P) rcs.push(v);
  }
  return {
    rcInit: Array.from({length: 4}, (_, r) => rcs.slice(r * T, (r + 1) * T)),
    rcInt: rcs.slice(4 * T, 4 * T + R_P),
    rcFinal: Array.from({length: 4}, (_, r) => rcs.slice(4 * T + R_P + r * T, 4 * T + R_P + (r + 1) * T)),
  };
}

const _RC = deriveDmGl16Constants();
export const RC_INIT = _RC.rcInit;
export const RC_INT = _RC.rcInt;
export const RC_FINAL = _RC.rcFinal;

// ========================================================================= Column Layout (`64` cols, `N_NEXT = 32`)
export const COL = {
  // Shifted cols 0..31:
  R0: 0, R1: 3, R2: 6, R3: 9, R4: 12, IDX: 15,
  PC: 16, PERM_STEP: 17, IS_FULL2: 18, IS_PART: 19,
  R5: 20, R6: 23, R7: 26,
  LOOP_CNT: 29, PTR0: 30, PTR1: 31,

  // Unshifted scratch cols 32..56 (reused by mode):
  //   is_full2: T[0..15] = 32..47, f0..f3 = 48..51
  //   is_part : y[0..24] = 32..56
  //   is_cpu  :
  S0: 32, S1: 33, RB0: 34, RB1: 35, RB2: 36,
  MEM_LD: 37, MEM_ST: 38, USE_PTR1: 39, INC_PTR: 40, IMM: 41,
  F1_A: 42, F1_V0: 43, F1_V1: 44, F1_V2: 45, F1_TS: 46,
  F2_A: 47, F2_V0: 48, F2_V1: 49, F2_V2: 50, F2_TS: 51,
  F3_A: 52, INSTR_PACK: 53,
  DT_B0: 54, DT_B1: 55, DT_B2: 56,

  // Persistent cols 57..63 (NEVER overwritten by is_full2 / is_part):
  M0: 57, M1: 58, M2: 59, M3: 60,
  C_ALU: 61, C_BF: 62, C_DM: 63,
};

// Direct-VLIW RAM LOAD target encoding (rb0):
//   0 = R1, 1 = R2  (STORE always writes R0!)
export const LD_REG = {R1: 0, R2: 1};
export const ST_REG = {R0: 0};

export const OP = {
  MAC:         {cls: 0, s0: 0, s1: 0}, // R0 += R1*R2 (shares 1 E3_MUL with MUL & BF_STEP!)
  ADD:         {cls: 0, s0: 1, s1: 0},
  SUB:         {cls: 0, s0: 0, s1: 1},
  MUL:         {cls: 0, s0: 1, s1: 1},
  NOP:         {cls: 1, s0: 0, s1: 0},
  BF_STEP:     {cls: 1, s0: 1, s1: 0}, // R0 = (R1+R2) + (R3*R4[0])*(R1-R2)
  ROT_6:       {cls: 1, s0: 0, s1: 1}, // (R0,R3,R4,R5,R6,R7) <- (R7,R0,R3,R4,R5,R6)
  SET_R0:      {cls: 1, s0: 1, s1: 1}, // R0 <- (imm, 0, 0) (VLIW-compatible with LOAD/STORE!)
  PERM_START:  {cls: 2, s0: 0, s1: 0},
  DM_ABSORB:   {cls: 2, s0: 1, s1: 0},
  DM_FEEDFWD:  {cls: 2, s0: 0, s1: 1},
  SET_SCALAR:  {cls: 2, s0: 1, s1: 1}, // (rb0,rb1): 00=idx, 10=lc, 01=ptr0, 11=ptr1
  RANGE_36:    {cls: 3, s0: 0, s1: 0},
  PUB_CONSUME: {cls: 3, s0: 1, s1: 0},
  LOOP_DEC:    {cls: 3, s0: 0, s1: 1},
  HALT:        {cls: 3, s0: 1, s1: 1}, // Hardcoded at PC = 0!
};

export function packInstr({
  op = OP.NOP, reg = 0, memLd = 0, memSt = 0, usePtr1 = 0, incPtr = 0, imm = 0n,
} = {}) {
  const cAlu = op.cls === 0 ? 1n : 0n;
  const cBf = op.cls === 1 ? 1n : 0n;
  const cDm = op.cls === 2 ? 1n : 0n;
  const s0 = BigInt(op.s0), s1 = BigInt(op.s1);
  const rb0 = BigInt(reg & 1), rb1 = BigInt((reg >> 1) & 1);
  const immF = fMod(BigInt(imm));
  return fMod(
    cAlu + 2n * cBf + 4n * cDm +
    8n * s0 + 16n * s1 +
    32n * rb0 + 64n * rb1 +
    128n * BigInt(memLd) + 256n * BigInt(memSt) +
    512n * BigInt(usePtr1) + 1024n * BigInt(incPtr) +
    2048n * immF,
  );
}

// ========================================================================= DM-GL16 (R_P = 26) Primitives
export function sbox7F(x) {
  const x2 = fMul(x, x);
  const x4 = fMul(x2, x2);
  return fMul(x4, fMul(x2, x));
}

export function sbox7EF(x) {
  const x2 = efSq(x);
  const x4 = efSq(x2);
  return efMul(x4, efMul(x2, x));
}

export function e3MulEF(a, b) {
  const p0 = efMul(a[0], b[0]);
  const p1 = efMul(a[1], b[1]);
  const p2 = efMul(a[2], b[2]);
  const m01 = efMul(efAdd(a[0], a[1]), efAdd(b[0], b[1]));
  const m02 = efMul(efAdd(a[0], a[2]), efAdd(b[0], b[2]));
  const m12 = efMul(efAdd(a[1], a[2]), efAdd(b[1], b[2]));
  const c0 = efAdd(p0, efScale(efSub(efSub(m12, p1), p2), 7n));
  const c1 = efAdd(efSub(efSub(m01, p0), p1), efScale(p2, 7n));
  const c2 = efAdd(efSub(efSub(m02, p0), p2), p1);
  return [c0, c1, c2];
}

export function applyM4F(c) {
  const [x0, x1, x2, x3] = c;
  const t01 = fAdd(x0, x1), t23 = fAdd(x2, x3), t0123 = fAdd(t01, t23);
  const t01123 = fAdd(t0123, x1), t01233 = fAdd(t0123, x3);
  return [fAdd(t01123, t01), fAdd(t01123, fAdd(x2, x2)), fAdd(t01233, t23), fAdd(t01233, fAdd(x0, x0))];
}

export function applyMeF(state) {
  const m = new Array(16);
  for (let g = 0; g < 4; g++) {
    const o = applyM4F([state[4 * g], state[4 * g + 1], state[4 * g + 2], state[4 * g + 3]]);
    for (let j = 0; j < 4; j++) m[4 * g + j] = o[j];
  }
  const s = [0n, 0n, 0n, 0n];
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) s[j] = fAdd(s[j], m[4 * g + j]);
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) m[4 * g + j] = fAdd(m[4 * g + j], s[j]);
  return m;
}

export function applyMeInvF(y) {
  const s = [0n, 0n, 0n, 0n];
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) s[j] = fAdd(s[j], y[4 * g + j]);
  const w = new Array(16);
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) w[4 * g + j] = fSub(fMul(5n, y[4 * g + j]), s[j]);
  const out = new Array(16);
  for (let g = 0; g < 4; g++) {
    const [w0, w1, w2, w3] = [w[4 * g], w[4 * g + 1], w[4 * g + 2], w[4 * g + 3]];
    out[4 * g]     = fMul(fMod(17n * w3 + 3n * w1 - 4n * w0 - 11n * w2), INV_175);
    out[4 * g + 1] = fMul(fMod(17n * w0 + 3n * w2 - 4n * w1 - 11n * w3), INV_175);
    out[4 * g + 2] = fMul(fMod(17n * w1 + 3n * w3 - 4n * w2 - 11n * w0), INV_175);
    out[4 * g + 3] = fMul(fMod(17n * w2 + 3n * w0 - 4n * w3 - 11n * w1), INV_175);
  }
  return out;
}

export function applyMiF(st) {
  let sum = 0n;
  for (let i = 0; i < 16; i++) sum = fAdd(sum, st[i]);
  return Array.from({length: 16}, (_, i) => fAdd(fMul(DIAG_16[i], st[i]), sum));
}

export function applyMiInvF(x) {
  let t = 0n;
  for (let j = 1; j < 16; j++) t = fAdd(t, fMul(1n << BigInt(15 - j), x[j]));
  t = fSub(t, fMul(8192n, x[0]));
  const s = fMul(t, INV_40959);
  return Array.from({length: 16}, (_, i) => fMul(DIAG_16_INV[i], fSub(x[i], s)));
}

export function applyM4EF(c) {
  const [x0, x1, x2, x3] = c;
  const t01 = efAdd(x0, x1), t23 = efAdd(x2, x3), t0123 = efAdd(t01, t23);
  const t01123 = efAdd(t0123, x1), t01233 = efAdd(t0123, x3);
  return [efAdd(t01123, t01), efAdd(t01123, efAdd(x2, x2)), efAdd(t01233, t23), efAdd(t01233, efAdd(x0, x0))];
}

export function applyMeEF(state) {
  const m = new Array(16);
  for (let g = 0; g < 4; g++) {
    const o = applyM4EF([state[4 * g], state[4 * g + 1], state[4 * g + 2], state[4 * g + 3]]);
    for (let j = 0; j < 4; j++) m[4 * g + j] = o[j];
  }
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], m[4 * g + j]);
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) m[4 * g + j] = efAdd(m[4 * g + j], s[j]);
  return m;
}

export function applyMeInvEF(y) {
  const s = [efZero(), efZero(), efZero(), efZero()];
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) s[j] = efAdd(s[j], y[4 * g + j]);
  const w = new Array(16);
  for (let g = 0; g < 4; g++) for (let j = 0; j < 4; j++) w[4 * g + j] = efSub(efScale(y[4 * g + j], 5n), s[j]);
  const out = new Array(16);
  for (let g = 0; g < 4; g++) {
    const [w0, w1, w2, w3] = [w[4 * g], w[4 * g + 1], w[4 * g + 2], w[4 * g + 3]];
    const comb = (a, b, c, d) => efScale(
      efSub(efSub(efAdd(efScale(d, 17n), efScale(b, 3n)), efScale(a, 4n)), efScale(c, 11n)),
      INV_175,
    );
    out[4 * g]     = comb(w0, w1, w2, w3);
    out[4 * g + 1] = comb(w1, w2, w3, w0);
    out[4 * g + 2] = comb(w2, w3, w0, w1);
    out[4 * g + 3] = comb(w3, w0, w1, w2);
  }
  return out;
}

export function applyMiEF(st) {
  let sum = efZero();
  for (let i = 0; i < 16; i++) sum = efAdd(sum, st[i]);
  const out = new Array(16);
  out[0] = efSub(sum, efAdd(st[0], st[0]));
  out[1] = efAdd(st[1], sum);
  for (let i = 2; i < 16; i++) out[i] = efAdd(efScale(st[i], 1n << BigInt(i - 1)), sum);
  return out;
}

export function applyMiInvShermanEF(x) {
  let t = efZero();
  for (let j = 1; j < 16; j++) t = efAdd(t, efScale(x[j], 1n << BigInt(15 - j)));
  t = efSub(t, efScale(x[0], 8192n));
  const sSm = efScale(t, INV_40959);
  const u0 = efScale(efSub(sSm, x[0]), INV_2);
  return {sSm, u0};
}

export function dmGl16Permute(input) {
  let st = applyMeF(input);
  for (let r = 0; r < 4; r++) {
    for (let i = 0; i < 16; i++) st[i] = sbox7F(fAdd(st[i], RC_INIT[r][i]));
    st = applyMeF(st);
  }
  for (let r = 0; r < R_P; r++) {
    st[0] = sbox7F(fAdd(st[0], RC_INT[r]));
    st = applyMiF(st);
  }
  for (let r = 0; r < 4; r++) {
    for (let i = 0; i < 16; i++) st[i] = sbox7F(fAdd(st[i], RC_FINAL[r][i]));
    st = applyMeF(st);
  }
  return st;
}

// romWords is 1-indexed (PC = 1..N_ROM): romWords[pc - 1]
export function computeRomHash(romWords, nRom = N_ROM) {
  if (nRom !== 577) throw new Error(`nRom must be 577 for 64-block decrementing boot`);
  let st = new Array(16).fill(0n);
  st[11] = DOMAIN_ROM;
  let pc = nRom;
  for (let blk = 0; blk < BOOT_BLOCKS; blk++) {
    for (let j = 0; j < BOOT_RATE; j++) {
      const w = pc - 1 < romWords.length ? romWords[pc - 1] : packInstr({op: OP.NOP});
      const s0 = st[0];
      for (let k = 0; k < 9; k++) st[k] = st[k + 1];
      st[9] = fAdd(s0, w);
      pc--;
    }
    st = dmGl16Permute(st);
    pc++; // bootPerm increments pc by +1 -> net -9/block -> 577 - 64*9 = 1!
  }
  return st.slice(0, 5);
}

// ========================================================================= Analytic Row Indicators
// ZERO lo10_1, ZERO hi12_1, ZERO eqBootLast, ZERO eqCpuEnd!
//   0..2047        (2,048 rows) : isTbl     (2,048 RAM_INIT/FINAL + full 4,096 T_U12: F0=clk, F3=clk+2048!)
//   2048..3071     (1,024 rows) : isBootWin (64 blocks x 16 rows: 10 dec-absorb + 1 inc-perm_start + 5 perm -> PC 577 -> 1!)
//   3072..N-1      (N-3072 rows): isExecWin (eqExecStart=row 3072 checks S[0..4]==romHash & PC==1; HALT at PC=0 wraps to row 0!)
export function evalRowIndicators(rZc) {
  const L = rZc.length;
  const one = efOne();
  const om = (x) => efSub(one, x);

  let lo10_0 = om(rZc[0]);
  let clk = rZc[0];
  for (let b = 1; b < 10; b++) {
    lo10_0 = efMul(lo10_0, om(rZc[b]));
    clk = efAdd(clk, efScale(rZc[b], 1n << BigInt(b)));
  }
  clk = efAdd(clk, efScale(rZc[10], 1024n));
  clk = efAdd(clk, efScale(rZc[11], 2048n));

  let hi12_0 = one;
  for (let b = 12; b < L; b++) {
    hi12_0 = efMul(hi12_0, om(rZc[b]));
    clk = efAdd(clk, efScale(rZc[b], 1n << BigInt(b)));
  }

  const r10 = rZc[10], r11 = rZc[11];
  const r11Hi0 = efMul(r11, hi12_0);
  const isTbl = efSub(hi12_0, r11Hi0);                     // (1 - r11) * hi12_0
  const isExecStartWin = efMul(r10, r11Hi0);               // r10 * r11 * hi12_0
  const isBootWin = efSub(r11Hi0, isExecStartWin);         // (1 - r10) * r11 * hi12_0
  const isExecWin = efAdd(efSub(one, hi12_0), isExecStartWin);

  const eqBootStart = efMul(lo10_0, isBootWin);            // row 2048
  const eqExecStart = efMul(lo10_0, isExecStartWin);       // row 3072

  return {clk, isTbl, isBootWin, isExecWin, eqBootStart, eqExecStart};
}

// ========================================================================= Exact AIR Evaluator (JS Reference)
// Matches CashVM `buildRecCpuAirBlob()` 100% bit-for-bit (forward Horner accumulation: acc = acc * alpha + c_i).
export function evalRecCpuAir(rZc, col, nxt, romHash, alphaAir, {nRom = N_ROM} = {}) {
  const one = efOne();
  const om = (x) => efSub(one, x);
  const {clk, isTbl, isBootWin, isExecWin, eqBootStart, eqExecStart} = evalRowIndicators(rZc);

  const cs = [];
  const push = (v) => cs.push(v);

  const isFull2 = col[COL.IS_FULL2];
  const isPart  = col[COL.IS_PART];
  const nonCpu  = efAdd(isFull2, isPart);
  const isCpu   = efSub(one, nonCpu);

  const cAlu = col[COL.C_ALU];
  const cBf  = col[COL.C_BF];
  const cDm  = col[COL.C_DM];
  const cSum = efAdd(efAdd(cAlu, cBf), cDm);

  const isExec = efMul(isCpu, isExecWin);
  const cSys   = efSub(isExec, cSum);

  // ---------------- Group 1: Global Mode & Class-Flag Invariants (10 constraints) ----------------
  push(efMul(isFull2, efSub(isFull2, one)));
  push(efMul(isPart, efSub(isPart, one)));
  push(efMul(isFull2, isPart));
  push(efMul(isCpu, col[COL.PERM_STEP]));
  push(efMul(isTbl, nonCpu));

  for (const cf of [cAlu, cBf, cDm, cSum]) push(efMul(cf, efSub(cf, one)));
  push(efMul(om(isExec), cSum));

  // Precompute Boot & Execution sub-selectors (needed by merged Group 2b `anyPerm` right after Group 2!)
  const s0 = col[COL.S0], s1 = col[COL.S1];
  const rb0 = col[COL.RB0], rb1 = col[COL.RB1];
  const memLd = col[COL.MEM_LD], memSt = col[COL.MEM_ST];
  const usePtr1 = col[COL.USE_PTR1], incPtr = col[COL.INC_PTR], imm = col[COL.IMM];
  const dtB0 = col[COL.DT_B0], dtB1 = col[COL.DT_B1], dtB2 = col[COL.DT_B2];
  const isMem = efAdd(memLd, memSt);

  const isBootCpu = efMul(isBootWin, isCpu);
  const bootAbs   = efMul(isBootCpu, s0);
  const bootPerm  = efSub(isBootCpu, bootAbs);

  const sub11 = efMul(s0, s1);
  const sub10 = efSub(s0, sub11);
  const sub01 = efSub(s1, sub11);
  const sub00 = efAdd(efSub(efSub(one, s0), s1), sub11);

  const opRot    = efMul(cBf, sub01);
  const opAbsorb = efMul(cDm, sub10);
  const opFeed   = efMul(cDm, sub01);
  const opSetSc  = efMul(cDm, sub11);
  const opAF     = efAdd(opAbsorb, opFeed);
  const opPerm   = efSub(efSub(cDm, opAF), opSetSc);
  const opPub    = efMul(cSys, sub10);
  const opLoop   = efMul(cSys, sub01);
  const opHalt   = efMul(cSys, sub11);
  const opRange  = efSub(efSub(efSub(cSys, opPub), opLoop), opHalt);

  // ---------------- Group 2: DM-GL16 Full-Round Mode (41) + Merged PERM_START (19, reusing M_E^{-1}(nxt)!) ----------------
  const f0 = col[48], f1 = col[49], f2 = col[50], f3 = col[51];
  for (const fk of [f0, f1, f2, f3]) push(efMul(isFull2, efMul(fk, efSub(fk, one))));
  push(efMul(isFull2, efSub(efAdd(efAdd(f0, f1), efAdd(f2, f3)), one)));
  const expPS = efAdd(efAdd(f0, efScale(f1, 2n)), efAdd(efScale(f2, 4n), efScale(f3, 5n)));
  push(efMul(isFull2, efSub(col[COL.PERM_STEP], expPS)));
  const nxtPS = efAdd(efAdd(efScale(f0, 2n), efScale(f1, 3n)), efScale(f2, 5n));
  push(efMul(isFull2, efSub(nxt[COL.PERM_STEP], nxtPS)));
  push(efMul(isFull2, efSub(nxt[COL.IS_FULL2], efAdd(f0, f2))));
  push(efMul(isFull2, efSub(nxt[COL.IS_PART], f1)));

  const Tvec = col.slice(32, 48);
  const MT = applyMeEF(Tvec);
  const MeInvNxt = applyMeInvEF(nxt.slice(0, 16));
  for (let i = 0; i < 16; i++) {
    const cA3 = RC_FINAL[2][i], cB3 = RC_FINAL[3][i];
    const rcA = efAdd(
      efAdd(efFromBase(cA3), efScale(f0, fSub(RC_INIT[0][i], cA3))),
      efAdd(efScale(f1, fSub(RC_INIT[2][i], cA3)), efScale(f2, fSub(RC_FINAL[0][i], cA3))),
    );
    const rcB = efAdd(
      efAdd(efFromBase(cB3), efScale(f0, fSub(RC_INIT[1][i], cB3))),
      efAdd(efScale(f1, fSub(RC_INIT[3][i], cB3)), efScale(f2, fSub(RC_FINAL[1][i], cB3))),
    );
    push(efMul(isFull2, efSub(sbox7EF(efAdd(col[i], rcA)), Tvec[i])));
    push(efMul(isFull2, efSub(sbox7EF(efAdd(MT[i], rcB)), MeInvNxt[i])));
  }

  // Group 2b: Merged PERM_START (bootPerm + opPerm: 19 constraints, algebraically S == M_E^{-1}(S_next)!)
  const anyPerm = efAdd(bootPerm, opPerm);
  for (let i = 0; i < 16; i++) push(efMul(anyPerm, efSub(col[i], MeInvNxt[i])));
  push(efMul(anyPerm, efSub(nxt[COL.PERM_STEP], one)));
  push(efMul(anyPerm, efSub(nxt[COL.IS_FULL2], one)));
  push(efMul(anyPerm, nxt[COL.IS_PART]));

  // ---------------- Group 3: DM-GL16 Partial-Round Mode (45 constraints, factored by isPart) ----------------
  push(efMul(isPart, efSub(col[COL.PERM_STEP], efFromBase(3n))));
  push(efMul(isPart, efSub(nxt[COL.PERM_STEP], efFromBase(4n))));
  push(efMul(isPart, efSub(nxt[COL.IS_FULL2], one)));
  push(efMul(isPart, nxt[COL.IS_PART]));

  let st = col.slice(0, 16);
  for (let k = 0; k < R_P - 1; k++) {
    const yk = col[32 + k];
    push(efMul(isPart, efSub(sbox7EF(efAddBase(st[0], RC_INT[k])), yk)));
    st[0] = yk;
    st = applyMiEF(st);
  }
  const {sSm, u0} = applyMiInvShermanEF(nxt.slice(0, 16));
  push(efMul(isPart, efSub(sbox7EF(efAddBase(st[0], RC_INT[R_P - 1])), u0)));
  for (let i = 1; i < 16; i++) {
    push(efMul(isPart, efSub(efSub(nxt[i], sSm), efScale(st[i], 1n << BigInt(i - 1)))));
  }

  // ---------------- Group 4: Single Contiguous Table Window (0..2047) & Boot Start (26 constraints) ----------------
  // 7 isTbl-factored constraints (F1_V0..F1_TS merged with opRange/opPub in Group 6!)
  push(efMul(isTbl, efSub(col[COL.PC], clk)));
  push(efMul(isTbl, efSub(col[COL.F1_A], clk)));
  push(efMul(isTbl, efSub(col[COL.F2_A], col[COL.F1_A])));
  push(efMul(isTbl, efSub(col[COL.F3_A], efAddBase(clk, 2048n))));
  push(efMul(isTbl, col[COL.INSTR_PACK]));
  push(efMul(isTbl, efSub(col[COL.M1], one)));
  push(efMul(isTbl, efAdd(col[COL.M2], one)));

  // 19 eqBootStart-factored constraints (row 2048: PC = 577!)
  for (let c = 0; c < 16; c++) {
    const target = c === 11 ? efSub(col[c], efFromBase(DOMAIN_ROM)) : col[c];
    push(efMul(eqBootStart, target));
  }
  push(efMul(eqBootStart, efSub(col[COL.PC], efFromBase(BigInt(nRom)))));
  push(efMul(eqBootStart, nonCpu));
  push(efMul(eqBootStart, col[COL.LOOP_CNT]));

  // ---------------- Group 5: 16-Row-Per-Block Boot Window + Merged nonCpu M0..M3 (25 constraints) ----------------
  // (s0 booleanity merged with isExec in Group 6 via (isBootCpu + isExec) * s0 * (s0 - 1) == 0!)
  push(efMul(efAdd(nonCpu, bootPerm), col[COL.M0]));
  const gM123 = efAdd(nonCpu, isBootCpu);
  push(efMul(gM123, col[COL.M1]));
  push(efMul(gM123, col[COL.M2]));
  push(efMul(gM123, col[COL.M3]));

  // 11 bootAbs-factored (S[0..8]<-S[1..9], S[9]<-S[0]+instr_pack, lc++; pc-- merged into unified PC!)
  for (let k = 0; k < 9; k++) push(efMul(bootAbs, efSub(nxt[k], col[k + 1])));
  push(efMul(bootAbs, efSub(nxt[9], efAdd(col[0], col[COL.INSTR_PACK]))));
  push(efMul(bootAbs, efSub(nxt[COL.LOOP_CNT], efAdd(col[COL.LOOP_CNT], one))));

  // 2 bootPerm-factored (lc == 10, lc_next == 0)
  push(efMul(bootPerm, efSub(col[COL.LOOP_CNT], efFromBase(BigInt(BOOT_RATE)))));
  push(efMul(bootPerm, nxt[COL.LOOP_CNT]));

  // 8 eqExecStart-factored (row 3072: S[0..4]==romHash, nonCpu==0, pc==1, lc==0!)
  for (let k = 0; k < 5; k++) push(efMul(eqExecStart, efSub(col[k], efFromBase(romHash[k]))));
  push(efMul(eqExecStart, nonCpu));
  push(efMul(eqExecStart, efSub(col[COL.PC], one)));
  push(efMul(eqExecStart, col[COL.LOOP_CNT]));

  // ---------------- Group 6: Razor-Sharp Direct-VLIW 8-EF-Reg Execution + Unified Transitions (96 constraints) ----------------
  // 13 execution/boot constraints: (isBootCpu+isExec)*s0*(s0-1) + 12 isExec-factored (10 bools + memLd*memSt + instrPack)
  push(efMul(efAdd(isBootCpu, isExec), efMul(s0, efSub(s0, one))));
  for (const v of [s1, rb0, rb1, memLd, memSt, usePtr1, incPtr, dtB0, dtB1, dtB2]) {
    push(efMul(isExec, efMul(v, efSub(v, one))));
  }
  push(efMul(isExec, efMul(memLd, memSt)));
  const packExp = efAdd(
    efAdd(efAdd(cAlu, efScale(cBf, 2n)), efAdd(efScale(cDm, 4n), efScale(s0, 8n))),
    efAdd(
      efAdd(efAdd(efScale(s1, 16n), efScale(rb0, 32n)), efAdd(efScale(rb1, 64n), efScale(memLd, 128n))),
      efAdd(
        efAdd(efScale(memSt, 256n), efScale(usePtr1, 512n)),
        efAdd(efScale(incPtr, 1024n), efScale(imm, 2048n)),
      ),
    ),
  );
  push(efMul(isExec, efSub(col[COL.INSTR_PACK], packExp)));

  // 1 conflict guard: (cDm + cSys + opRot) * isMem == 0
  push(efMul(efAdd(efAdd(cDm, cSys), opRot), isMem));

  // 4 Execution LogUp numerators
  const execLd  = efMul(isExec, memLd);
  const execSt  = efMul(isExec, memSt);
  const execMem = efAdd(execLd, execSt);
  push(efAdd(efMul(isExec, col[COL.M0]), efSub(isExec, opHalt)));
  push(efAdd(efAdd(efMul(isExec, col[COL.M1]), execMem), efAdd(opRange, opPub)));
  push(efAdd(efSub(efMul(isExec, col[COL.M2]), execMem), opRange));
  push(efAdd(efAdd(efMul(isExec, col[COL.M3]), execMem), opRange));

  // 4 RAM address & timestamp constraints
  const ptrVal = efAdd(efMul(om(usePtr1), col[COL.PTR0]), efMul(usePtr1, col[COL.PTR1]));
  const memAddr = efAdd(ptrVal, imm);
  push(efMul(execMem, efSub(col[COL.F1_A], memAddr)));
  push(efMul(execMem, efSub(col[COL.F2_A], col[COL.F1_A])));
  push(efMul(execMem, efSub(col[COL.F2_TS], efAdd(clk, one))));
  const dtRecon = efAdd(
    col[COL.F3_A],
    efAdd(efScale(dtB0, 4096n), efAdd(efScale(dtB1, 8192n), efScale(dtB2, 16384n))),
  );
  push(efMul(execMem, efSub(efSub(clk, col[COL.F1_TS]), dtRecon)));

  // 3 merged RAM value constraints (LOAD: f2_v == f1_v; STORE: f2_v == R0 -> execMem*f2_v - execLd*f1_v - execSt*R0 == 0!)
  for (let L = 0; L < 3; L++) {
    push(efSub(efSub(efMul(execMem, col[COL.F2_V0 + L]), efMul(execLd, col[COL.F1_V0 + L])), efMul(execSt, col[L])));
  }

  // Exact 2x E3_MUL: Pmul = E3_MUL(R1, R2), Pbf = E3_MUL(R1 - R2, R3 * R4[0]) (strictly DEG_ZC <= 9!)
  const R0 = [col[0], col[1], col[2]];
  const R1 = [col[3], col[4], col[5]];
  const R2 = [col[6], col[7], col[8]];
  const R3 = [col[9], col[10], col[11]];
  const R4_0 = col[12];
  const Pmul = e3MulEF(R1, R2);
  const diff12 = [0, 1, 2].map((L) => efSub(R1[L], R2[L]));
  const rw = [0, 1, 2].map((L) => efMul(R3[L], R4_0));
  const Pbf = e3MulEF(diff12, rw);

  // Unified R0, R1, R2 WITH DM_ABSORB, DM_FEEDFWD, and OP_ROT_6 ALL merged in! (9 constraints)
  //   gateR0  = isExec - opPerm (covers ALU/BF/RAM/SYS + DM_ABSORB/FEEDFWD + OP_ROT_6!)
  //   gateR12 = gateR0 (identical! R1 & R2 preserved on opRot, updated by LOAD / DM_ABSORB / DM_FEEDFWD)
  const gateR0  = efSub(isExec, opPerm);
  const gateR12 = gateR0;
  for (let L = 0; L < 3; L++) {
    const r1p2 = efAdd(R1[L], R2[L]);
    const r1m2 = diff12[L];
    const immL = L === 0 ? imm : efZero();
    const dAlu = efAdd(
      efAdd(efMul(sub00, Pmul[L]), efMul(sub10, efSub(r1p2, R0[L]))),
      efAdd(efMul(sub01, efSub(r1m2, R0[L])), efMul(sub11, efSub(Pmul[L], R0[L]))),
    );
    const dBf = efAdd(
      efAdd(efMul(sub10, efSub(efAdd(r1p2, Pbf[L]), R0[L])), efMul(sub01, efSub(col[26 + L], R0[L]))),
      efMul(sub11, efSub(immL, R0[L])),
    );
    const delta = efAdd(efAdd(efMul(cAlu, dAlu), efMul(cBf, dBf)), efMul(opAF, col[20 + L]));
    push(efSub(efMul(gateR0, efSub(nxt[L], R0[L])), delta));
  }
  const wLdR2 = efMul(execLd, rb0);
  const wLdR1 = efSub(execLd, wLdR2);
  for (let L = 0; L < 3; L++) {
    const dmTerm = efMul(L < 2 ? opAF : opAbsorb, col[23 + L]);
    push(efSub(efSub(efMul(gateR12, efSub(nxt[3 + L], col[3 + L])), efMul(wLdR1, efSub(col[COL.F1_V0 + L], col[3 + L]))), dmTerm));
  }
  for (let L = 0; L < 3; L++) {
    const dmTerm = efMul(opAbsorb, col[26 + L]);
    push(efSub(efSub(efMul(gateR12, efSub(nxt[6 + L], col[6 + L])), efMul(wLdR2, efSub(col[COL.F1_V0 + L], col[6 + L]))), dmTerm));
  }

  // Unified R3, R4 WITH OP_ROT_6 + DM_ABSORB/FEEDFWD + bootAbs ALL merged in! (6 constraints)
  //   R3_next = R0 on opRot; R4_next = R3 on opRot
  push(efSub(efMul(gateR0, efSub(nxt[9], col[9])), efMul(opRot, efSub(col[0], col[9]))));
  const gateS10_14 = efAdd(gateR0, bootAbs);
  for (let L = 1; L < 3; L++) {
    push(efSub(efMul(gateS10_14, efSub(nxt[9 + L], col[9 + L])), efMul(opRot, efSub(col[L], col[9 + L]))));
  }
  for (let L = 0; L < 3; L++) {
    push(efSub(efMul(gateS10_14, efSub(nxt[12 + L], col[12 + L])), efMul(opRot, efSub(col[9 + L], col[12 + L]))));
  }

  // Unified R5, R6, R7 WITH OP_ROT_6 + nonCpu + isBootCpu + opPerm/Abs/Feed ALL merged in! (9 constraints)
  //   (1 - isTbl)*(nxt[R_k] - col[R_k]) - opRot*(col[R_{k-1}] - col[R_k]) == 0
  const omTbl = om(isTbl);
  for (let L = 0; L < 3; L++) {
    push(efSub(efMul(omTbl, efSub(nxt[20 + L], col[20 + L])), efMul(opRot, efSub(col[12 + L], col[20 + L]))));
  }
  for (let i = 23; i < 29; i++) {
    push(efSub(efMul(omTbl, efSub(nxt[i], col[i])), efMul(opRot, efSub(col[i - 3], col[i]))));
  }

  // Unified F1_V0..F1_TS + OP_PUB_CONSUME + OP_RANGE_36 (10 constraints total!)
  //   (isTbl + opRange + opPub) * F1_V0 - opPub * R0[0] == 0
  //   (isTbl + opRange + opPub) * F1_V1..F1_TS == 0
  //   opPub * (F1_A - IDX) == 0
  const gTblRngPub = efAdd(efAdd(isTbl, opRange), opPub);
  push(efSub(efMul(gTblRngPub, col[COL.F1_V0]), efMul(opPub, R0[0])));
  for (const c of [COL.F1_V1, COL.F1_V2, COL.F1_TS]) push(efMul(gTblRngPub, col[c]));
  push(efMul(opPub, efSub(col[COL.F1_A], col[COL.IDX])));

  const r36Recon = efAdd(col[COL.F1_A], efAdd(efScale(col[COL.F2_A], 4096n), efScale(col[COL.F3_A], 16777216n)));
  push(efMul(opRange, efSub(R0[0], r36Recon)));
  for (const c of [COL.F2_V0, COL.F2_V1, COL.F2_V2, COL.F2_TS]) push(efMul(opRange, col[c]));

  // OP_LOOP_DEC (5 constraints)
  const invLc = col[COL.F1_V0], lcZero = col[COL.F1_V1];
  const omLcZ = om(lcZero);
  push(efMul(opLoop, efMul(lcZero, efSub(lcZero, one))));
  push(efMul(opLoop, efMul(lcZero, col[COL.LOOP_CNT])));
  push(efMul(opLoop, efSub(efMul(col[COL.LOOP_CNT], invLc), omLcZ)));
  push(efMul(opLoop, efSub(nxt[COL.LOOP_CNT], efMul(omLcZ, efSub(col[COL.LOOP_CNT], one)))));
  const loopNxtPc = efAdd(efMul(lcZero, efAdd(col[COL.PC], one)), efMul(omLcZ, imm));
  push(efMul(opLoop, efSub(nxt[COL.PC], loopNxtPc)));

  // Unified mode (3 constraints)
  const gateMode = efAdd(efSub(isExec, opPerm), bootAbs);
  push(efMul(gateMode, nxt[COL.PERM_STEP]));
  push(efMul(gateMode, nxt[COL.IS_FULL2]));
  push(efMul(gateMode, nxt[COL.IS_PART]));

  // Unified OP_HALT + PC + 4 scalar transitions (6 constraints; opHalt included in sPc so PC==0 => nxt[PC]==0!)
  push(efMul(opHalt, col[COL.PC]));
  const gatePc = efAdd(efSub(efSub(isExec, opLoop), opHalt), bootPerm);
  push(efAdd(efSub(efMul(efAdd(efAdd(efAdd(nonCpu, gatePc), bootAbs), opHalt), efSub(nxt[COL.PC], col[COL.PC])), gatePc), bootAbs));

  // Direct 3-MUL opSetSc scalar selector (ZERO rb00..rb11!)
  const setRb1 = efMul(opSetSc, rb1);
  const setRb0 = efMul(opSetSc, rb0);
  const wSc11 = efMul(setRb1, rb0);
  const wSc01 = efSub(setRb1, wSc11);
  const wSc10 = efSub(setRb0, wSc11);
  const wSc00 = efSub(efSub(opSetSc, setRb0), wSc01);

  push(efSub(
    efSub(efMul(gateMode, efSub(nxt[COL.IDX], col[COL.IDX])), opPub),
    efMul(wSc00, efSub(imm, col[COL.IDX])),
  ));
  const gateLc = efSub(efAdd(nonCpu, isExec), opLoop);
  push(efSub(
    efMul(gateLc, efSub(nxt[COL.LOOP_CNT], col[COL.LOOP_CNT])),
    efMul(wSc10, efSub(imm, col[COL.LOOP_CNT])),
  ));
  const gatePtr = efAdd(nonCpu, isExec);
  const execInc = efMul(execMem, incPtr);
  push(efSub(
    efSub(efMul(gatePtr, efSub(nxt[COL.PTR0], col[COL.PTR0])), efMul(execInc, om(usePtr1))),
    efMul(wSc01, efSub(imm, col[COL.PTR0])),
  ));
  push(efSub(
    efSub(efMul(gatePtr, efSub(nxt[COL.PTR1], col[COL.PTR1])), efMul(execInc, usePtr1)),
    efMul(wSc11, efSub(imm, col[COL.PTR1])),
  ));

  let acc = efZero();
  for (let i = 0; i < cs.length; i++) acc = efAdd(efMul(acc, alphaAir), cs[i]);
  return {airV: acc, constraints: cs, count: cs.length};
}

// ========================================================================= Zerocheck-Batched 4-Fraction GKR Leaf
export function evalRecCpuLeaf(rZc, col, gamma, beta, lam) {
  const {isTbl} = evalRowIndicators(rZc);
  const g1 = gamma;
  const g2 = efSq(g1);
  const g3 = efMul(g2, g1);
  const g4 = efSq(g2);
  const g5 = efMul(g4, g1);

  const m0 = col[COL.M0], m1 = col[COL.M1], m2 = col[COL.M2], m3 = col[COL.M3];
  const tag12 = efSub(efFromBase(2n), efAdd(m1, m2));

  const d0 = efSub(beta, efAdd(
    efAdd(efFromBase(1n), efScale(isTbl, 3n)),
    efAdd(efMul(g1, col[COL.PC]), efMul(g2, col[COL.INSTR_PACK])),
  ));
  const d1 = efSub(beta, efAdd(
    efAdd(tag12, efMul(g1, col[COL.F1_A])),
    efAdd(
      efAdd(efMul(g2, col[COL.F1_V0]), efMul(g3, col[COL.F1_V1])),
      efAdd(efMul(g4, col[COL.F1_V2]), efMul(g5, col[COL.F1_TS])),
    ),
  ));
  const d2 = efSub(beta, efAdd(
    efAdd(tag12, efMul(g1, col[COL.F2_A])),
    efAdd(
      efAdd(efMul(g2, col[COL.F2_V0]), efMul(g3, col[COL.F2_V1])),
      efAdd(efMul(g4, col[COL.F2_V2]), efMul(g5, col[COL.F2_TS])),
    ),
  ));
  const d3 = efSub(beta, efAdd(efFromBase(4n), efMul(g1, col[COL.F3_A])));

  const d01 = efMul(d0, d1);
  const d23 = efMul(d2, d3);
  const p01 = efAdd(efMul(m0, d1), efMul(m1, d0));
  const p23 = efAdd(efMul(m2, d3), efMul(m3, d2));
  const Pval = efAdd(efMul(d23, p01), efMul(d01, p23));
  const Qval = efMul(d01, d23);
  const leafComb = efAdd(efMul(d23, efAdd(p01, efMul(lam, d01))), efMul(d01, p23));

  return {p: Pval, q: Qval, leafComb, m: [m0, m1, m2, m3], d: [d0, d1, d2, d3]};
}

// IN 3 evaluator output: {airV, leafEqComb = eq(r_leaf, r_zc) * (P + lam * Q)}
// Plus full Zerocheck terminal = eq(tau, r_zc) * airV + gammaLeaf * leafEqComb (when tau & gammaLeaf supplied)
export function evalRecCpuCombined(rZc, rLeaf, col, nxt, romHash, chals, {tau = null, nRom = N_ROM} = {}) {
  const {alphaAir, gamma, beta, lam, gammaLeaf} = chals;
  const air = evalRecCpuAir(rZc, col, nxt, romHash, alphaAir, {nRom});
  const leaf = evalRecCpuLeaf(rZc, col, gamma, beta, lam);
  const eqLeaf = evalEqJS(rLeaf, rZc);
  const leafEqComb = efMul(eqLeaf, leaf.leafComb);
  const eqTau = tau ? evalEqJS(tau, rZc) : null;
  const terminal = (tau && gammaLeaf) ? efAdd(efMul(eqTau, air.airV), efMul(gammaLeaf, leafEqComb)) : null;
  return {airV: air.airV, leafEqComb, leafComb: leaf.leafComb, eqLeaf, eqTau, terminal, count: air.count, constraints: air.constraints};
}

// ========================================================================= Toy 64-Col Trace Generator (Real Execution!)
export function buildToyTrace({logRows = 12} = {}) {
  if (logRows < 12) throw new Error('logRows must be >= 12');
  const nRows = 1 << logRows;
  const execStart = EXEC_START_ROW;
  const execEnd = nRows;

  // Program (1-indexed: PC = 1..prog.length; PC = 0 is hardcoded HALT!)
  // Exercises EVERY opcode & VLIW combination!
  const prog = [
    // PC 1: SET_SCALAR idx = 0 (clears DM-GL16 boot digest lane 15)
    {op: OP.SET_SCALAR, reg: 0, imm: 0n},
    // PC 2: SET_SCALAR ptr0 = 10
    {op: OP.SET_SCALAR, reg: 2, imm: 10n},
    // PC 3: SET_SCALAR ptr1 = 1025
    {op: OP.SET_SCALAR, reg: 3, imm: 1025n},
    // PC 4: SET_R0 = 123456789
    {op: OP.SET_R0, imm: 123456789n},
    // PC 5: RANGE_36 on R0[0]
    {op: OP.RANGE_36},
    // PC 6: PUB_CONSUME word 0 (idx=0 -> 1)
    {op: OP.PUB_CONSUME},
    // PC 7: SET_R0 = 42 || STORE R0 (123456789) -> [ptr0++] (addr 10!)
    {op: OP.SET_R0, imm: 42n, memSt: 1, usePtr1: 0, incPtr: 1},
    // PC 8: SET_R0 = 7 || STORE R0 (42) -> [ptr0++] (addr 11!)
    {op: OP.SET_R0, imm: 7n, memSt: 1, usePtr1: 0, incPtr: 1},
    // PC 9: ROT_6 -> R3 = 7
    {op: OP.ROT_6},
    // PC 10: SET_R0 = 13
    {op: OP.SET_R0, imm: 13n},
    // PC 11: ROT_6 -> R4 = 7, R3 = 13
    {op: OP.ROT_6},
    // PC 12: SET_SCALAR ptr0 = 10
    {op: OP.SET_SCALAR, reg: 2, imm: 10n},
    // PC 13: NOP || LOAD R1 <- [ptr0++] (reads 123456789)
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0, incPtr: 1},
    // PC 14: NOP || LOAD R2 <- [ptr0++] (reads 42)
    {op: OP.NOP, reg: LD_REG.R2, memLd: 1, usePtr1: 0, incPtr: 1},
    // PC 15: VLIW ADD (R0 = R1 + R2) || STORE R0 -> [ptr0++]
    {op: OP.ADD, memSt: 1, usePtr1: 0, incPtr: 1},
    // PC 16: VLIW SUB (R0 = R1 - R2) || STORE R0 -> [ptr0++]
    {op: OP.SUB, memSt: 1, usePtr1: 0, incPtr: 1},
    // PC 17: VLIW MUL (R0 = R1 * R2) || STORE R0 -> [ptr1++]
    {op: OP.MUL, memSt: 1, usePtr1: 1, incPtr: 1},
    // PC 18: VLIW MAC (R0 += R1 * R2) || LOAD R1 <- [ptr0]
    {op: OP.MAC, reg: LD_REG.R1, memLd: 1, usePtr1: 0, incPtr: 0},
    // PC 19: VLIW BF_STEP || STORE R0 -> [ptr1++]
    {op: OP.BF_STEP, memSt: 1, usePtr1: 1, incPtr: 1},
    // PC 20..22: ROT_6 x 3 -> populates R5, R6, R7!
    {op: OP.ROT_6},
    {op: OP.ROT_6},
    {op: OP.ROT_6},
    // PC 23: DM_ABSORB (S[0..8] += R5..R7)
    {op: OP.DM_ABSORB},
    // PC 24: PERM_START (full 6-row DM-GL16 R_P=26 permutation!)
    {op: OP.PERM_START},
    // PC 25: DM_FEEDFWD (S[0..4] += R5, R6[0..1])
    {op: OP.DM_FEEDFWD},
    // PC 26: PUB_CONSUME word 1 (idx=1 -> 2)
    {op: OP.PUB_CONSUME},
    // PC 27: SET_SCALAR loop_cnt = 3
    {op: OP.SET_SCALAR, reg: 1, imm: 3n},
    // PC 28: Loop body: BF_STEP || STORE R0 -> [ptr0++]
    {op: OP.BF_STEP, memSt: 1, usePtr1: 0, incPtr: 1},
    // PC 29: LOOP_DEC -> jump to PC 28 while loop_cnt != 0
    {op: OP.LOOP_DEC, imm: 28n},
    // PC 30: SET_SCALAR loop_cnt = 1 (branch to hardcoded HALT at PC = 0!)
    {op: OP.SET_SCALAR, reg: 1, imm: 1n},
    // PC 31: LOOP_DEC -> jump to PC 0 (HALT!)
    {op: OP.LOOP_DEC, imm: 0n},
  ];

  const romWords = prog.map(packInstr);
  while (romWords.length < N_ROM) romWords.push(packInstr({op: OP.NOP}));
  const romHash = computeRomHash(romWords, N_ROM);

  const rows = Array.from({length: nRows}, () => new Array(N_COLS).fill(0n));
  const romMult = new BigInt64Array(N_ROM + 1); // 1-indexed PC = 1..577
  const u12Mult = new BigInt64Array(4096);
  const ramState = Array.from({length: 2048}, () => ({v: [0n, 0n, 0n], ts: 0n}));
  const pubConsumed = [];

  function emitPerm5(r0, sStart, saved) {
    let st = [...sStart];
    const emitFull2 = (rowIdx, pStep, fIdx, rcA, rcB) => {
      const row = rows[rowIdx];
      for (let i = 0; i < 16; i++) row[i] = st[i];
      row[COL.PC] = saved.pc;
      row[COL.PERM_STEP] = BigInt(pStep);
      row[COL.IS_FULL2] = 1n;
      for (let i = 0; i < 12; i++) row[20 + i] = saved.hi[i];
      const Tvec = Array.from({length: 16}, (_, i) => sbox7F(fAdd(st[i], rcA[i])));
      for (let i = 0; i < 16; i++) row[32 + i] = Tvec[i];
      row[48 + fIdx] = 1n;
      const MT = applyMeF(Tvec);
      const SB = Array.from({length: 16}, (_, i) => sbox7F(fAdd(MT[i], rcB[i])));
      st = applyMeF(SB);
    };
    emitFull2(r0,     1, 0, RC_INIT[0],  RC_INIT[1]);
    emitFull2(r0 + 1, 2, 1, RC_INIT[2],  RC_INIT[3]);
    {
      const row = rows[r0 + 2];
      for (let i = 0; i < 16; i++) row[i] = st[i];
      row[COL.PC] = saved.pc;
      row[COL.PERM_STEP] = 3n;
      row[COL.IS_PART] = 1n;
      for (let i = 0; i < 12; i++) row[20 + i] = saved.hi[i];
      for (let k = 0; k < R_P - 1; k++) {
        const yk = sbox7F(fAdd(st[0], RC_INT[k]));
        row[32 + k] = yk;
        st[0] = yk;
        st = applyMiF(st);
      }
      st[0] = sbox7F(fAdd(st[0], RC_INT[R_P - 1]));
      st = applyMiF(st);
    }
    emitFull2(r0 + 3, 4, 2, RC_FINAL[0], RC_FINAL[1]);
    emitFull2(r0 + 4, 5, 3, RC_FINAL[2], RC_FINAL[3]);
    return st;
  }

  // 1. Boot Window (2048..3071: 64 blocks x 16 rows = 1,024 rows exact, PC 577 -> 1!)
  const romRowIdx = new Int32Array(N_ROM + 1);
  let bootFinalS = null;
  {
    let r = BOOT_START_ROW;
    let st = new Array(16).fill(0n);
    st[11] = DOMAIN_ROM;
    let pc = BigInt(N_ROM), lc = 0n;
    for (let blk = 0; blk < BOOT_BLOCKS; blk++) {
      for (let j = 0; j < BOOT_RATE; j++) {
        const pcNum = Number(pc);
        const w = romWords[pcNum - 1];
        const row = rows[r];
        for (let i = 0; i < 16; i++) row[i] = st[i];
        row[COL.PC] = pc;
        row[COL.LOOP_CNT] = lc;
        row[COL.S0] = 1n;
        row[COL.INSTR_PACK] = w;
        romRowIdx[pcNum] = r; // latest row absorbing pcNum gets full multiplicity
        const s0 = st[0];
        for (let k = 0; k < 9; k++) st[k] = st[k + 1];
        st[9] = fAdd(s0, w);
        pc -= 1n; lc += 1n; r++;
      }
      const row = rows[r];
      for (let i = 0; i < 16; i++) row[i] = st[i];
      row[COL.PC] = pc;
      row[COL.LOOP_CNT] = lc;
      const sMe = applyMeF(st);
      pc += 1n; // bootPerm increments pc by +1!
      r++;
      st = emitPerm5(r, sMe, {pc, hi: new Array(12).fill(0n)});
      lc = 0n; r += 5;
    }
    bootFinalS = st;
  }

  // 2. Execution Window (3072..nRows-1; starts at PC = 1, halts at PC = 0 wrapping seamlessly into row 0!)
  let finalS = null, finalHi = null;
  {
    let r = execStart;
    let S = [...bootFinalS];
    let pc = 1n;
    let hi = new Array(12).fill(0n);

    const getReg = (k) => k < 5
      ? [S[3 * k], S[3 * k + 1], S[3 * k + 2]]
      : [hi[3 * (k - 5)], hi[3 * (k - 5) + 1], hi[3 * (k - 5) + 2]];
    const setReg = (k, val) => {
      if (k < 5) { S[3 * k] = val[0]; S[3 * k + 1] = val[1]; S[3 * k + 2] = val[2]; }
      else { const o = 3 * (k - 5); hi[o] = val[0]; hi[o + 1] = val[1]; hi[o + 2] = val[2]; }
    };

    while (r < execEnd) {
      const pcNum = Number(pc);
      const ins = pcNum === 0 ? {op: OP.HALT} : (pcNum <= prog.length ? prog[pcNum - 1] : {op: OP.NOP});
      const op = ins.op;
      const reg = ins.reg ?? 0;
      const memLd = ins.memLd ?? 0;
      const memSt = ins.memSt ?? 0;
      const usePtr1 = ins.usePtr1 ?? 0;
      const incPtr = ins.incPtr ?? 0;
      const imm = BigInt(ins.imm ?? 0n);
      const isMem = memLd + memSt;

      const row = rows[r];
      for (let i = 0; i < 16; i++) row[i] = S[i];
      row[COL.PC] = pc;
      for (let i = 0; i < 12; i++) row[20 + i] = hi[i];

      row[COL.C_ALU] = op.cls === 0 ? 1n : 0n;
      row[COL.C_BF]  = op.cls === 1 ? 1n : 0n;
      row[COL.C_DM]  = op.cls === 2 ? 1n : 0n;
      row[COL.S0] = BigInt(op.s0);
      row[COL.S1] = BigInt(op.s1);
      row[COL.RB0] = BigInt(reg & 1);
      row[COL.RB1] = BigInt((reg >> 1) & 1);
      row[COL.MEM_LD] = BigInt(memLd);
      row[COL.MEM_ST] = BigInt(memSt);
      row[COL.USE_PTR1] = BigInt(usePtr1);
      row[COL.INC_PTR] = BigInt(incPtr);
      row[COL.IMM] = fMod(imm);
      row[COL.INSTR_PACK] = packInstr(ins);

      if (op !== OP.HALT) {
        romMult[pcNum] += 1n;
        row[COL.M0] = P - 1n;
      }

      const curRegs = Array.from({length: 8}, (_, k) => getReg(k));
      const curIdx = S[15], curLc = hi[9], curP0 = hi[10], curP1 = hi[11];

      let loadedVal = null;
      if (isMem) {
        const ptrVal = usePtr1 ? curP1 : curP0;
        const addr = Number(fAdd(ptrVal, fMod(imm)));
        const cell = ramState[addr];
        const dt = BigInt(r) - cell.ts;
        const dtLo = Number(dt & 0xfffn);
        const dtHi = Number(dt >> 12n);
        row[COL.F1_A] = BigInt(addr);
        row[COL.F1_V0] = cell.v[0]; row[COL.F1_V1] = cell.v[1]; row[COL.F1_V2] = cell.v[2];
        row[COL.F1_TS] = cell.ts;
        row[COL.F2_A] = BigInt(addr);
        const newVal = memSt ? [...curRegs[0]] : [...cell.v];
        row[COL.F2_V0] = newVal[0]; row[COL.F2_V1] = newVal[1]; row[COL.F2_V2] = newVal[2];
        row[COL.F2_TS] = BigInt(r + 1);
        row[COL.F3_A] = BigInt(dtLo);
        row[COL.DT_B0] = BigInt(dtHi & 1);
        row[COL.DT_B1] = BigInt((dtHi >> 1) & 1);
        row[COL.DT_B2] = BigInt((dtHi >> 2) & 1);
        row[COL.M1] = P - 1n; row[COL.M2] = 1n; row[COL.M3] = P - 1n;
        u12Mult[dtLo] += 1n;
        ramState[addr] = {v: newVal, ts: BigInt(r + 1)};
        if (memLd) loadedVal = [...cell.v];
        if (incPtr) {
          if (usePtr1) hi[11] = fAdd(curP1, 1n);
          else hi[10] = fAdd(curP0, 1n);
        }
      }

      if (loadedVal) setReg((reg & 1) ? 2 : 1, loadedVal);

      if (op === OP.NOP) {
        pc += 1n; r++;
      } else if (op === OP.ADD) {
        setReg(0, [fAdd(curRegs[1][0], curRegs[2][0]), fAdd(curRegs[1][1], curRegs[2][1]), fAdd(curRegs[1][2], curRegs[2][2])]);
        pc += 1n; r++;
      } else if (op === OP.SUB) {
        setReg(0, [fSub(curRegs[1][0], curRegs[2][0]), fSub(curRegs[1][1], curRegs[2][1]), fSub(curRegs[1][2], curRegs[2][2])]);
        pc += 1n; r++;
      } else if (op === OP.MUL) {
        setReg(0, efMul(curRegs[1], curRegs[2]));
        pc += 1n; r++;
      } else if (op === OP.MAC) {
        setReg(0, efAdd(curRegs[0], efMul(curRegs[1], curRegs[2])));
        pc += 1n; r++;
      } else if (op === OP.BF_STEP) {
        const sum = efAdd(curRegs[1], curRegs[2]);
        const diff = efSub(curRegs[1], curRegs[2]);
        const rw = efScale(curRegs[3], curRegs[4][0]);
        setReg(0, efAdd(sum, efMul(rw, diff)));
        pc += 1n; r++;
      } else if (op === OP.ROT_6) {
        setReg(0, curRegs[7]); setReg(3, curRegs[0]); setReg(4, curRegs[3]);
        setReg(5, curRegs[4]); setReg(6, curRegs[5]); setReg(7, curRegs[6]);
        pc += 1n; r++;
      } else if (op === OP.SET_R0) {
        setReg(0, [fMod(imm), 0n, 0n]);
        pc += 1n; r++;
      } else if (op === OP.PERM_START) {
        const sMe = applyMeF(S);
        pc += 1n; r++;
        S = emitPerm5(r, sMe, {pc, hi});
        r += 5;
      } else if (op === OP.DM_ABSORB) {
        for (let i = 0; i < 9; i++) S[i] = fAdd(S[i], hi[i]);
        pc += 1n; r++;
      } else if (op === OP.DM_FEEDFWD) {
        for (let i = 0; i < 5; i++) S[i] = fAdd(S[i], hi[i]);
        pc += 1n; r++;
      } else if (op === OP.SET_SCALAR) {
        if ((reg & 3) === 0) S[15] = fMod(imm);
        else if ((reg & 3) === 1) hi[9] = fMod(imm);
        else if ((reg & 3) === 2) hi[10] = fMod(imm);
        else hi[11] = fMod(imm);
        pc += 1n; r++;
      } else if (op === OP.RANGE_36) {
        const v = curRegs[0][0];
        const l0 = Number(v & 0xfffn), l1 = Number((v >> 12n) & 0xfffn), l2 = Number((v >> 24n) & 0xfffn);
        if ((v >> 36n) !== 0n) throw new Error('RANGE_36 overflow');
        row[COL.F1_A] = BigInt(l0); row[COL.F2_A] = BigInt(l1); row[COL.F3_A] = BigInt(l2);
        row[COL.M1] = P - 1n; row[COL.M2] = P - 1n; row[COL.M3] = P - 1n;
        u12Mult[l0] += 1n; u12Mult[l1] += 1n; u12Mult[l2] += 1n;
        pc += 1n; r++;
      } else if (op === OP.PUB_CONSUME) {
        row[COL.F1_A] = curIdx; row[COL.F1_V0] = curRegs[0][0]; row[COL.M1] = P - 1n;
        pubConsumed.push([curIdx, curRegs[0][0]]);
        S[15] = fAdd(curIdx, 1n);
        pc += 1n; r++;
      } else if (op === OP.LOOP_DEC) {
        if (curLc === 0n) {
          row[COL.F1_V0] = 0n; row[COL.F1_V1] = 1n; pc += 1n;
        } else {
          row[COL.F1_V0] = fInv(curLc); row[COL.F1_V1] = 0n; hi[9] = fSub(curLc, 1n); pc = fMod(imm);
        }
        r++;
      } else if (op === OP.HALT) {
        pc = 0n; r++;
      }
    }
    finalS = S; finalHi = hi;
  }

  for (let i = 1; i <= N_ROM; i++) rows[romRowIdx[i]][COL.M0] = fMod(romMult[i]);

  // 3. Single Contiguous Table Window (0..2047: 2,048 RAM_INIT/FINAL + 4,096 T_U12!)
  // Row 0 also holds finalS/finalHi so HALT at row N-1 wraps cleanly with ZERO eqCpuEnd!
  for (let i = 0; i < 16; i++) rows[0][i] = finalS[i];
  for (let i = 0; i < 12; i++) rows[0][20 + i] = finalHi[i];
  for (let addr = 0; addr < 2048; addr++) {
    const ri = rows[addr], c0 = ramState[addr];
    ri[COL.PC] = BigInt(addr); ri[COL.F1_A] = BigInt(addr); ri[COL.F2_A] = BigInt(addr);
    ri[COL.F2_V0] = c0.v[0]; ri[COL.F2_V1] = c0.v[1]; ri[COL.F2_V2] = c0.v[2]; ri[COL.F2_TS] = c0.ts;
    ri[COL.F3_A] = BigInt(2048 + addr);
    ri[COL.M0] = fMod(u12Mult[addr]); ri[COL.M1] = 1n; ri[COL.M2] = P - 1n; ri[COL.M3] = fMod(u12Mult[2048 + addr]);
  }

  return {rows, romHash, romWords, pubConsumed, logRows, nRows};
}
