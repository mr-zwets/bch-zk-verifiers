// Exact Algebraic AIR Specification & Reference Evaluator for `BCH-RecCPU` (64-Column, N_NEXT=32, DEG_ZC=9):
//   - Hardened `DM-GL16` Poseidon2 (`t = 16, r = 11, c = 5`, `R_F = 8, R_P = 26`, S-box `x^7`)
//   - Exact `M_E^{-1} = (1/175) * ((5 I_4 - J_4) ⊗ circ(-4, 3, -11, 17))`
//   - Exact Sherman-Morrison `M_I^{-1}` (`1/40959` closed form, 0 scalar muls for lanes 1..15!)
//   - 6-Row `DM-GL16` Engine (`PERM_START` / `DM_ABSORB(_ADV)_PERM` / `MERKLE3_STEP` / `bootP` + 4 `is_full2` rows w/ 1-hot `f0..f3` + 1 `is_part` row for all 26 partial rounds!)
//   - 8 EF Registers (`R0..R7`) + Direct-VLIW Parallel `RAM LOAD(R1/R2)/STORE(R0)`
//     + 1-cycle fused `BF_STEP` (w/ ROM `IMM` rot_m + VLIW RAM) / `EQ_STEP` (`R0 *= 1-R1-R2+2*R1*R2`) / `MAC`/`ADD`/`SUB`/`MUL`
//     + `ROT_6` + `SET_R0`/`ADV_EF` + `NOP`/`ASSERT_ZERO`/`ASSERT_EQ_PTR0`
//     + `PERM_START`/`DM_ABSORB(_ADV)(_PERM)`/`MERKLE3_STEP` (w/ fused `y_base_inv` in `R7`)/`SET_SCALAR` + `RANGE_36`/`PUB_CONSUME`/`LOOP_DEC`/`HALT`
//   - Analytic `isTbl` (`0..2047`) window: `2,048` EF RAM init/final + full `4,096` `T_U12` supply
//   - `ROM_EMIT4` Boot window (`2048..3071`, `128` blocks x `8` rows): hashes `N_ROM = 1,408` ROM instructions
//     (ascending `PC = 1..1408`) into `S[0..4] == REC_CPU_ROM_HASH[0..4]` at `EXEC_START_ROW = 3072`
//   - Zerocheck-Batched 4-Fraction GKR-LogUp Leaf (`m_0..m_3` deg 1, `d_0..d_3` strictly deg 1 -> `eq_leaf*(P + lam*Q)` deg 5 <= 9!)
import {
  P, INV_2, fMod, fAdd, fSub, fMul, fPow, fInv,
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
export const DEFAULT_LOG_ROWS = 15; // 32,768 rows (also supports 12 = 4,096 for toy tests, 16 = 65,536 for IVC Hop 1)
export const BOOT_BLOCKS = 128;
export const N_ROM = BOOT_BLOCKS * RATE; // 1,408 instructions (PC = 1..1408), 128 blocks x 8 rows = 1,024 rows exact!
export const BOOT_START_ROW = 2048;
export const BOOT_END_ROW = 3071;
export const EXEC_START_ROW = 3072;

export const DOMAIN_ROM = 0x524543435055524fn;    // "RECCPURO"
export const DOMAIN_NODE_3 = 0x524543334e4f4433n; // "REC3NOD3"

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
  S0: 32, S1: 33, RB0: 34, RB1: 35, F3_V0: 35, TAG12: 36,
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
  MAC:          {cls: 0, s0: 0, s1: 0}, // R0 += R1*R2 (VLIW LOAD/STORE)
  ADD:          {cls: 0, s0: 1, s1: 0}, // R0 = R1 + R2 (VLIW LOAD/STORE)
  SUB:          {cls: 0, s0: 0, s1: 1}, // R0 = R1 - R2 (VLIW LOAD/STORE)
  MUL:          {cls: 0, s0: 1, s1: 1}, // R0 = R1 * R2 (VLIW LOAD/STORE)
  NOP:          {cls: 1, s0: 0, s1: 0}, // (rb0,rb1): 00=NOP (VLIW LOAD R1/STORE), 10=EQ_STEP (R0*=1-R1-R2+2*R1*R2, VLIW LOAD R2/STORE), 01=ASSERT_ZERO/ASSERT_EQ_PTR0
  BF_STEP:      {cls: 1, s0: 1, s1: 0}, // R0 = (R1+R2) + (R3*IMM)*(R1-R2) (VLIW LOAD/STORE at addr=ptr, offset 0!)
  ROT_6:        {cls: 1, s0: 0, s1: 1}, // (R0,R3,R4,R5,R6,R7) <- (R7,R0,R3,R4,R5,R6)
  SET_R0:       {cls: 1, s0: 1, s1: 1}, // rb0=0: R0 <- (imm,0,0) (VLIW LOAD R1/STORE); rb0=1: ADV_EF (witness R0_next, VLIW LOAD R2/STORE)
  PERM_START:   {cls: 2, s0: 0, s1: 0}, // S_next = M_E(S), enter perm_step=1, is_full2=1
  DM_ABSORB:    {cls: 2, s0: 1, s1: 0}, // rb0=0: S[0..8]+=R5..R7; rb0=1 (DM_ABSORB_ADV): S[0..8]+=cols[42..50]; rb1=1: fused PERM_START (S_next=M_E(S_abs))!
  MERKLE3_STEP: {cls: 2, s0: 0, s1: 1}, // Fused 6-row/level 3-ary DM Merkle step (folded feedforward + mux + save R5_R6 + ptr0/ptr1 + fused R7 y_base_inv + M_E)
  SET_SCALAR:   {cls: 2, s0: 1, s1: 1}, // (rb0,rb1): 00=idx, 10=lc, 01=ptr0, 11=ptr1 <- imm
  RANGE_36:     {cls: 3, s0: 0, s1: 0}, // R0[0] = l0 + 2^12*l1 + 2^24*l2 via 3x T_U12
  PUB_CONSUME:  {cls: 3, s0: 1, s1: 0}, // emit (TAG_PUB, idx, R0[0]), idx++
  LOOP_DEC:     {cls: 3, s0: 0, s1: 1}, // if lc==0 then pc++ else lc--, pc=imm
  HALT:         {cls: 3, s0: 1, s1: 1}, // Hardcoded at PC = 0!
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

// 3-ary Davies-Meyer compression (matches dm_gl16.rs::compress3 w/ hardened R_P = 26):
// x = [c0(5), c1(5), c2(5), DOMAIN_NODE_3], out[i] = P_16(x)[i] + x[i] for i = 0..4
export function compress3(c0, c1, c2) {
  const x = [...c0, ...c1, ...c2, DOMAIN_NODE_3];
  const s = dmGl16Permute(x);
  return [0, 1, 2, 3, 4].map((i) => fAdd(s[i], x[i]));
}

// romWords is 1-indexed (PC = 1..N_ROM): romWords[pc - 1], add-into-rate sponge (128 blocks x 11 = 1,408 words)
export function computeRomHash(romWords, nRom = N_ROM) {
  if (nRom !== N_ROM) throw new Error(`nRom must be ${N_ROM} for 128-block ROM_EMIT4 boot`);
  let st = new Array(16).fill(0n);
  st[11] = DOMAIN_ROM;
  for (let blk = 0; blk < BOOT_BLOCKS; blk++) {
    for (let j = 0; j < RATE; j++) {
      const idx = blk * RATE + j;
      const w = idx < romWords.length ? romWords[idx] : packInstr({op: OP.NOP});
      st[j] = fAdd(st[j], w);
    }
    st = dmGl16Permute(st);
  }
  return st.slice(0, 5);
}

// ========================================================================= Analytic Row Indicators
//   0..2047        (2,048 rows) : isTbl     (2,048 RAM_INIT/FINAL + full 4,096 T_U12: F0=clk, F3=clk+2048!)
//   2048..3071     (1,024 rows) : isBootWin (128 blocks x 8 rows: sub=0,1 ROM_EMIT4, sub=2 BOOT_PERM_EMIT3, sub=3..7 perm -> 1,408 ROM words!)
//   3072..N-1      (N-3072 rows): isExecWin (eqExecStart=row 3072 checks S[0..4]==romHash & PC==1 & LC==0; HALT at PC=0 wraps to row 0!)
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

  return {clk, r0: rZc[0], r1: rZc[1], isTbl, isBootWin, isExecWin, eqBootStart, eqExecStart};
}

// ========================================================================= Exact AIR Evaluator (JS Reference)
// Matches CashVM `buildRecCpuAirBlob()` 100% bit-for-bit (forward Horner accumulation: acc = acc * alpha + c_i).
export function evalRecCpuAir(rZc, col, nxt, romHash, alphaAir) {
  const one = efOne();
  const om = (x) => efSub(one, x);
  const {clk, r0, r1, isTbl, isBootWin, isExecWin, eqBootStart, eqExecStart} = evalRowIndicators(rZc);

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

  // Precompute Boot (`128 x 8` analytic mod-8) & Execution sub-selectors
  const s0 = col[COL.S0], s1 = col[COL.S1];
  const rb0 = col[COL.RB0], rb1 = col[COL.RB1];
  const memLd = col[COL.MEM_LD], memSt = col[COL.MEM_ST];
  const usePtr1 = col[COL.USE_PTR1], incPtr = col[COL.INC_PTR], imm = col[COL.IMM];
  const dtB0 = col[COL.DT_B0], dtB1 = col[COL.DT_B1], dtB2 = col[COL.DT_B2];
  const isMem = efAdd(memLd, memSt);

  const isBootCpu = efMul(isBootWin, isCpu);
  const bootP     = efMul(isBootCpu, r1);                  // sub = 2 (BOOT_PERM_EMIT3)
  const bootAB    = efSub(isBootCpu, bootP);               // sub = 0, 1 (ROM_EMIT4_A/B)
  const bootB     = efMul(bootAB, r0);                     // sub = 1 (ROM_EMIT4_B)
  const bootA     = efSub(bootAB, bootB);                  // sub = 0 (ROM_EMIT4_A)

  const sub11 = efMul(s0, s1);
  const sub10 = efSub(s0, sub11);
  const sub01 = efSub(s1, sub11);
  const sub00 = efAdd(efSub(efSub(one, s0), s1), sub11);

  const opBf      = efMul(cBf, sub10);
  const opRot     = efMul(cBf, sub01);
  const opAbsorb  = efMul(cDm, sub10);
  const opAbsPerm = efMul(opAbsorb, rb1);                  // DM_ABSORB w/ fused PERM_START (rb1=1)
  const opAbsStay = efSub(opAbsorb, opAbsPerm);            // DM_ABSORB staying in is_cpu (rb1=0)
  const opM3      = efMul(cDm, sub01);
  const opSetSc   = efMul(cDm, sub11);
  const opPerm    = efSub(efSub(efSub(cDm, opAbsorb), opM3), opSetSc);
  const opPub     = efMul(cSys, sub10);
  const opLoop    = efMul(cSys, sub01);
  const opHalt    = efMul(cSys, sub11);
  const opRange   = efSub(efSub(efSub(cSys, opPub), opLoop), opHalt);

  // DM_ABSORB delta absD[0..8]: rb0=0 -> R5..R7 (cols[20..28]); rb0=1 (DM_ABSORB_ADV) -> cols[42..50]
  const absD = Array.from({length: 9}, (_, i) =>
    efAdd(col[20 + i], efMul(rb0, efSub(col[42 + i], col[20 + i]))),
  );

  // MERKLE3_STEP child mux x[0..15] (deg <= 2 in col! Shared by Group 2b and Group 6 R5_R6 save)
  const t0 = dtB0, t1 = dtB1, t01 = efAdd(t0, t1);
  const m3X = new Array(16);
  for (let j = 0; j < 5; j++) {
    const cur = efAdd(col[j], col[20 + j]);
    const sb0 = col[COL.F1_A + j];
    const sb1 = col[COL.F2_A + j];
    m3X[j]      = efAdd(cur, efMul(t01, efSub(sb0, cur)));
    m3X[5 + j]  = efAdd(sb0, efAdd(efMul(t0, efSub(cur, sb0)), efMul(t1, efSub(sb1, sb0))));
    m3X[10 + j] = efAdd(sb1, efMul(t1, efSub(cur, sb1)));
  }
  m3X[15] = efFromBase(DOMAIN_NODE_3);

  // ---------------- Group 2: DM-GL16 Full-Round Mode (41) + Merged Group 2b anyPerm (19) ----------------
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

  // Group 2b: Merged PERM_START + BOOT_PERM_EMIT3 + MERKLE3_STEP + DM_ABSORB(_ADV)_PERM (19 constraints, reuses M_E^{-1}(S_next)!)
  const w0 = col[COL.INSTR_PACK], w1 = col[COL.F1_V0], w2 = col[COL.F2_V0], w3 = col[COL.F3_V0];
  const bootPDelta = [w0, w1, w2];
  const anyPerm = efAdd(efAdd(bootP, opPerm), efAdd(opM3, opAbsPerm));
  for (let i = 0; i < 16; i++) {
    let c = efAdd(
      efMul(anyPerm, efSub(col[i], MeInvNxt[i])),
      efMul(opM3, efSub(m3X[i], col[i])),
    );
    if (i < 9) c = efAdd(c, efMul(opAbsPerm, absD[i]));
    if (i >= 8 && i <= 10) c = efAdd(c, efMul(bootP, bootPDelta[i - 8]));
    push(c);
  }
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

  // ---------------- Group 4: Single Contiguous Table Window (0..2047) & Boot Start (24 constraints) ----------------
  push(efMul(isTbl, efSub(col[COL.PC], clk)));
  push(efMul(isTbl, efSub(col[COL.F1_A], clk)));
  push(efMul(isTbl, efSub(col[COL.F2_A], col[COL.F1_A])));
  push(efMul(isTbl, efSub(col[COL.F3_A], efAddBase(clk, 2048n))));
  push(efMul(isTbl, col[COL.INSTR_PACK]));
  push(efMul(isTbl, efSub(col[COL.M1], one)));
  push(efMul(isTbl, efAdd(col[COL.M2], one)));

  // 17 eqBootStart-factored constraints (row 2048: S[0..10]=0, S[11]=DOMAIN_ROM, S[12..15]=0, nonCpu=0)
  for (let c = 0; c < 16; c++) {
    const target = c === 11 ? efSub(col[c], efFromBase(DOMAIN_ROM)) : col[c];
    push(efMul(eqBootStart, target));
  }
  push(efMul(eqBootStart, nonCpu));

  // ---------------- Group 5: 128x8 ROM_EMIT4 Boot Window + nonCpu M0..M3 + eqExecStart (17 constraints) ----------------
  // 4 M0..M3 zeros (nonCpu on M0..M2, nonCpu+bootP on M3)
  push(efMul(nonCpu, col[COL.M0]));
  push(efMul(nonCpu, col[COL.M1]));
  push(efMul(nonCpu, col[COL.M2]));
  push(efMul(efAdd(nonCpu, bootP), col[COL.M3]));

  // 5 isBootCpu-factored constraints: analytic PC = 11*blk + 1 + 4*r0 + 8*r1 (scaled x8), F1..F3_A, TAG12==1
  const pc8Err = efAddBase(
    efSub(
      efScale(col[COL.PC], 8n),
      efAdd(efScale(clk, 11n), efAdd(efScale(r0, 21n), efScale(r1, 42n))),
    ),
    22520n,
  );
  push(efMul(isBootCpu, pc8Err));
  push(efMul(isBootCpu, efSub(efSub(col[COL.F1_A], col[COL.PC]), one)));
  push(efMul(isBootCpu, efSub(efSub(col[COL.F2_A], col[COL.PC]), efFromBase(2n))));
  push(efMul(isBootCpu, efSub(efSub(col[COL.F3_A], col[COL.PC]), efFromBase(3n))));
  push(efMul(isBootCpu, efSub(col[COL.TAG12], one)));

  // 8 eqExecStart-factored constraints (row 3072: S[0..4]==romHash, nonCpu==0, pc==1, lc==0)
  for (let k = 0; k < 5; k++) push(efMul(eqExecStart, efSub(col[k], efFromBase(romHash[k]))));
  push(efMul(eqExecStart, nonCpu));
  push(efMul(eqExecStart, efSub(col[COL.PC], one)));
  push(efMul(eqExecStart, col[COL.LOOP_CNT]));

  // ---------------- Group 6: Direct-VLIW Execution + MERKLE3_STEP + ADV_EF + ASSERT_ZERO + Unified Transitions (79 constraints) ----------------
  // 13 isExec-factored: 11 bools (s0..dtB2) + memLd*memSt + instrPack
  for (const v of [s0, s1, rb0, rb1, memLd, memSt, usePtr1, incPtr, dtB0, dtB1, dtB2]) {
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

  // 8 guards + LogUp numerators + global TAG12/F3_V0 invariants
  const execLd  = efMul(isExec, memLd);
  const execSt  = efMul(isExec, memSt);
  const execMem = efAdd(execLd, execSt);
  push(efMul(efAdd(efAdd(cDm, cSys), opRot), isMem));
  push(efMul(opM3, efMul(t0, t1)));
  push(efMul(efAdd(isTbl, isExec), efSub(efAdd(col[COL.TAG12], efAdd(col[COL.M1], col[COL.M2])), efFromBase(2n))));
  push(efMul(efAdd(efAdd(isTbl, execMem), opRange), col[COL.F3_V0]));
  push(efAdd(efMul(isExec, col[COL.M0]), efSub(isExec, opHalt)));
  push(efAdd(efAdd(efMul(isExec, col[COL.M1]), execMem), efAdd(opRange, opPub)));
  push(efAdd(efSub(efMul(isExec, col[COL.M2]), execMem), opRange));
  push(efAdd(efAdd(efMul(isExec, col[COL.M3]), execMem), opRange));

  // 7 RAM address, timestamp & value constraints (addr = ptr + (1 - opBf)*imm so BF_STEP frees IMM as rot_m!)
  const ptrVal = efAdd(efMul(om(usePtr1), col[COL.PTR0]), efMul(usePtr1, col[COL.PTR1]));
  const memAddr = efAdd(ptrVal, efMul(om(opBf), imm));
  push(efMul(execMem, efSub(col[COL.F1_A], memAddr)));
  push(efMul(execMem, efSub(col[COL.F2_A], col[COL.F1_A])));
  push(efMul(execMem, efSub(col[COL.F2_TS], efAdd(clk, one))));
  const dtRecon = efAdd(
    col[COL.F3_A],
    efAdd(efScale(dtB0, 4096n), efAdd(efScale(dtB1, 8192n), efScale(dtB2, 16384n))),
  );
  push(efMul(execMem, efSub(efSub(clk, col[COL.F1_TS]), dtRecon)));
  for (let L = 0; L < 3; L++) {
    push(efSub(efSub(efMul(execMem, col[COL.F2_V0 + L]), efMul(execLd, col[COL.F1_V0 + L])), efMul(execSt, col[L])));
  }

  // Exact 3x E3_MUL: Pmul = E3_MUL(R1, R2), Peq = E3_MUL(R0, 1 - R1 - R2 + 2*Pmul), Pbf = E3_MUL(R1 - R2, R3 * IMM) (strictly DEG_ZC <= 9!)
  const R0 = [col[0], col[1], col[2]];
  const R1 = [col[3], col[4], col[5]];
  const R2 = [col[6], col[7], col[8]];
  const R3 = [col[9], col[10], col[11]];
  const Pmul = e3MulEF(R1, R2);
  const eqTerm = [0, 1, 2].map((L) =>
    efAdd(efSub(efSub(L === 0 ? one : efZero(), R1[L]), R2[L]), efAdd(Pmul[L], Pmul[L])),
  );
  const Peq = e3MulEF(R0, eqTerm);
  const diff12 = [0, 1, 2].map((L) => efSub(R1[L], R2[L]));
  const rw = [0, 1, 2].map((L) => efMul(R3[L], imm));
  const Pbf = e3MulEF(diff12, rw);

  // Unified R0, R1, R2 WITH ALU, BF_STEP, EQ_STEP, ROT_6, SET_R0, ADV_EF, DM_ABSORB(_ADV), LOAD, AND ROM_EMIT4 bootA/bootB! (9 constraints)
  //   gateR0  = isExec - opPerm - opM3 - opAbsPerm + bootAB (also equals gateMode!)
  //   opAdv   = cBf * sub11 * rb0 (leaves R0_next unconstrained for witness EF load!)
  const gateR0  = efAdd(efSub(efSub(efSub(isExec, opPerm), opM3), opAbsPerm), bootAB);
  const s00Rb0  = efMul(sub00, rb0);
  const s11Rb0  = efMul(sub11, rb0);
  const s11Imm  = efSub(sub11, s11Rb0);
  const opAdv   = efMul(cBf, s11Rb0);
  const gateR0R = efSub(gateR0, opAdv);
  const bootAW  = [w0, w1, w2];
  for (let L = 0; L < 3; L++) {
    const r1p2 = efAdd(R1[L], R2[L]);
    const r1m2 = diff12[L];
    const immL = L === 0 ? imm : efZero();
    const dAlu = efAdd(
      efAdd(efMul(sub00, Pmul[L]), efMul(sub10, efSub(r1p2, R0[L]))),
      efAdd(efMul(sub01, efSub(r1m2, R0[L])), efMul(sub11, efSub(Pmul[L], R0[L]))),
    );
    const dBf = efAdd(
      efAdd(efMul(s00Rb0, efSub(Peq[L], R0[L])), efMul(sub10, efSub(efAdd(r1p2, Pbf[L]), R0[L]))),
      efAdd(efMul(sub01, efSub(col[26 + L], R0[L])), efMul(s11Imm, efSub(immL, R0[L]))),
    );
    const delta = efAdd(
      efAdd(efMul(cAlu, dAlu), efMul(cBf, dBf)),
      efAdd(efMul(opAbsStay, absD[L]), efMul(bootA, bootAW[L])),
    );
    push(efSub(efMul(gateR0R, efSub(nxt[L], R0[L])), delta));
  }
  const wLdR2 = efMul(execLd, rb0);
  const wLdR1 = efSub(execLd, wLdR2);
  for (let L = 0; L < 3; L++) {
    let bootTerm = efZero();
    if (L === 0) bootTerm = efMul(bootA, w3);
    else if (L === 1) bootTerm = efMul(bootB, w0);
    else bootTerm = efMul(bootB, w1);
    push(efSub(
      efSub(efMul(gateR0, efSub(nxt[3 + L], col[3 + L])), efMul(wLdR1, efSub(col[COL.F1_V0 + L], col[3 + L]))),
      efAdd(efMul(opAbsStay, absD[3 + L]), bootTerm),
    ));
  }
  for (let L = 0; L < 3; L++) {
    let bootTerm = efZero();
    if (L === 0) bootTerm = efMul(bootB, w2);
    else if (L === 1) bootTerm = efMul(bootB, w3);
    push(efSub(
      efSub(efMul(gateR0, efSub(nxt[6 + L], col[6 + L])), efMul(wLdR2, efSub(col[COL.F1_V0 + L], col[6 + L]))),
      efAdd(efMul(opAbsStay, absD[6 + L]), bootTerm),
    ));
  }

  // Unified R3, R4 (6 constraints: covers bootAB preservation + OP_ROT_6!)
  for (let L = 0; L < 3; L++) {
    push(efSub(efMul(gateR0, efSub(nxt[9 + L], col[9 + L])), efMul(opRot, efSub(col[L], col[9 + L]))));
  }
  for (let L = 0; L < 3; L++) {
    push(efSub(efMul(gateR0, efSub(nxt[12 + L], col[12 + L])), efMul(opRot, efSub(col[9 + L], col[12 + L]))));
  }

  // Unified R5, R6, R7 WITH OP_ROT_6 + MERKLE3_STEP x[0..4] save into R5_R6 + fused y_base_inv in R7[0..1]! (9 constraints)
  const omTbl = om(isTbl);
  for (let L = 0; L < 3; L++) {
    push(efSub(
      efSub(efMul(omTbl, efSub(nxt[20 + L], col[20 + L])), efMul(opRot, efSub(col[12 + L], col[20 + L]))),
      efMul(opM3, efSub(m3X[L], col[20 + L])),
    ));
  }
  const m3W = col[27];
  const m3W2 = efSq(m3W);
  const m3W3 = efMul(m3W2, m3W);
  const m3Fac = efAdd(efAdd(efSub(one, t01), efMul(t0, m3W)), efMul(t1, m3W2));
  const m3YNext = efMul(col[26], m3Fac);
  for (let i = 23; i < 29; i++) {
    let c = efSub(efMul(omTbl, efSub(nxt[i], col[i])), efMul(opRot, efSub(col[i - 3], col[i])));
    if (i < 25) c = efSub(c, efMul(opM3, efSub(m3X[i - 20], col[i])));
    else if (i === 26) c = efSub(c, efMul(opM3, efSub(m3YNext, col[26])));
    else if (i === 27) c = efSub(c, efMul(opM3, efSub(m3W3, col[27])));
    push(c);
  }

  // ASSERT_ZERO / ASSERT_EQ_PTR0 (3 constraints: opAssertZ = cBf * rb1; rb1=0 on all other cBf ops!)
  const opAssertZ = efMul(cBf, rb1);
  push(efMul(opAssertZ, efSub(R0[0], efMul(usePtr1, col[COL.PTR0]))));
  push(efMul(opAssertZ, R0[1]));
  push(efMul(opAssertZ, R0[2]));

  // Unified F1_V0..F1_TS + OP_PUB_CONSUME + isBootCpu F1_V1..F1_TS (5 constraints)
  const gTRP = efAdd(efAdd(isTbl, opRange), opPub);
  const gTRPB = efAdd(gTRP, isBootCpu);
  push(efSub(efMul(gTRP, col[COL.F1_V0]), efMul(opPub, R0[0])));
  for (const c of [COL.F1_V1, COL.F1_V2, COL.F1_TS]) push(efMul(gTRPB, col[c]));
  push(efMul(opPub, efSub(col[COL.F1_A], col[COL.IDX])));

  // OP_RANGE_36 + isBootCpu F2_V1..F2_TS (5 constraints)
  const r36Recon = efAdd(col[COL.F1_A], efAdd(efScale(col[COL.F2_A], 4096n), efScale(col[COL.F3_A], 16777216n)));
  push(efMul(opRange, efSub(R0[0], r36Recon)));
  push(efMul(opRange, col[COL.F2_V0]));
  const gRngB = efAdd(opRange, isBootCpu);
  for (const c of [COL.F2_V1, COL.F2_V2, COL.F2_TS]) push(efMul(gRngB, col[c]));

  // OP_LOOP_DEC (5 constraints)
  const invLc = col[COL.F1_V0], lcZero = col[COL.F1_V1];
  const omLcZ = om(lcZero);
  push(efMul(opLoop, efMul(lcZero, efSub(lcZero, one))));
  push(efMul(opLoop, efMul(lcZero, col[COL.LOOP_CNT])));
  push(efMul(opLoop, efSub(efMul(col[COL.LOOP_CNT], invLc), omLcZ)));
  push(efMul(opLoop, efSub(nxt[COL.LOOP_CNT], efMul(omLcZ, efSub(col[COL.LOOP_CNT], one)))));
  const loopNxtPc = efAdd(efMul(lcZero, efAdd(col[COL.PC], one)), efMul(omLcZ, imm));
  push(efMul(opLoop, efSub(nxt[COL.PC], loopNxtPc)));

  // Unified mode (3 constraints; gateMode === gateR0!)
  push(efMul(gateR0, nxt[COL.PERM_STEP]));
  push(efMul(gateR0, nxt[COL.IS_FULL2]));
  push(efMul(gateR0, nxt[COL.IS_PART]));

  // Unified OP_HALT + PC + 4 scalar transitions (6 constraints; uses isExecWin directly!)
  push(efMul(opHalt, col[COL.PC]));
  const gatePcInc = efSub(efSub(isExec, opLoop), opHalt);
  const gateExNoLoop = efSub(isExecWin, opLoop);
  push(efSub(efMul(gateExNoLoop, efSub(nxt[COL.PC], col[COL.PC])), gatePcInc));

  const setRb1 = efMul(opSetSc, rb1);
  const setRb0 = efMul(opSetSc, rb0);
  const wSc11 = efMul(setRb1, rb0);
  const wSc01 = efSub(setRb1, wSc11);
  const wSc10 = efSub(setRb0, wSc11);
  const wSc00 = efSub(efSub(opSetSc, setRb0), wSc01);

  push(efSub(
    efSub(efMul(gateR0, efSub(nxt[COL.IDX], col[COL.IDX])), opPub),
    efMul(wSc00, efSub(imm, col[COL.IDX])),
  ));
  push(efSub(
    efMul(gateExNoLoop, efSub(nxt[COL.LOOP_CNT], col[COL.LOOP_CNT])),
    efMul(wSc10, efSub(imm, col[COL.LOOP_CNT])),
  ));
  const execInc = efMul(execMem, incPtr);
  const tritVal = efAdd(t0, efScale(t1, 2n));
  push(efSub(
    efSub(
      efSub(efMul(isExecWin, efSub(nxt[COL.PTR0], col[COL.PTR0])), efMul(execInc, om(usePtr1))),
      efMul(wSc01, efSub(imm, col[COL.PTR0])),
    ),
    efMul(opM3, efMul(tritVal, col[COL.PTR1])),
  ));
  push(efSub(
    efSub(
      efSub(efMul(isExecWin, efSub(nxt[COL.PTR1], col[COL.PTR1])), efMul(execInc, usePtr1)),
      efMul(wSc11, efSub(imm, col[COL.PTR1])),
    ),
    efMul(opM3, efScale(col[COL.PTR1], 2n)),
  ));

  let acc = efZero();
  for (let i = 0; i < cs.length; i++) acc = efAdd(efMul(acc, alphaAir), cs[i]);
  return {airV: acc, constraints: cs, count: cs.length};
}

// ========================================================================= Zerocheck-Batched 4-Fraction GKR Leaf
export function evalRecCpuLeaf(rZc, col, gamma, beta, lam) {
  const {isTbl, isBootWin} = evalRowIndicators(rZc);
  const g1 = gamma;
  const g2 = efSq(g1);
  const g3 = efMul(g2, g1);
  const g4 = efSq(g2);
  const g5 = efMul(g4, g1);

  const m0 = col[COL.M0], m1 = col[COL.M1], m2 = col[COL.M2], m3 = col[COL.M3];
  const tag12 = col[COL.TAG12];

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
  const d3 = efSub(beta, efAdd(
    efSub(efFromBase(4n), efScale(isBootWin, 3n)),
    efAdd(efMul(g1, col[COL.F3_A]), efMul(g2, col[COL.F3_V0])),
  ));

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
export function evalRecCpuCombined(rZc, rLeaf, col, nxt, romHash, chals, {tau = null} = {}) {
  const {alphaAir, gamma, beta, lam, gammaLeaf} = chals;
  const air = evalRecCpuAir(rZc, col, nxt, romHash, alphaAir);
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

  // Deterministic 3-level 3-ary Merkle test vectors (trits [2, 0, 1] -> leafIdx = 2 + 0*3 + 1*9 = 11!)
  const merkleLeaf = [101n, 202n, 303n, 404n, 505n];
  const wHInv = 0x123456789abcdef1n;
  const merkleLevels = [
    {trit: 2, sib0: [11n, 12n, 13n, 14n, 15n], sib1: [21n, 22n, 23n, 24n, 25n]},
    {trit: 0, sib0: [31n, 32n, 33n, 34n, 35n], sib1: [41n, 42n, 43n, 44n, 45n]},
    {trit: 1, sib0: [51n, 52n, 53n, 54n, 55n], sib1: [61n, 62n, 63n, 64n, 65n]},
  ];
  let expectedMerkleRoot = merkleLeaf;
  let expectedLeafIdx = 0n, p3 = 1n;
  for (const lv of merkleLevels) {
    const ch = lv.trit === 0
      ? [expectedMerkleRoot, lv.sib0, lv.sib1]
      : lv.trit === 1
        ? [lv.sib0, expectedMerkleRoot, lv.sib1]
        : [lv.sib0, lv.sib1, expectedMerkleRoot];
    expectedMerkleRoot = compress3(ch[0], ch[1], ch[2]);
    expectedLeafIdx += BigInt(lv.trit) * p3;
    p3 *= 3n;
  }
  const expectedYBaseInv = fPow(wHInv, expectedLeafIdx);
  const expectedWCurEnd = fPow(wHInv, 27n);

  // Witness advice queues for ADV_EF & DM_ABSORB_ADV instructions
  const eqA = [3n, 5n, 7n];
  const eqB = [11n, 13n, 17n];
  const eqAcc = [19n, 23n, 29n];
  const eqTermExp = efAdd(efSub(efSub([1n, 0n, 0n], eqA), eqB), efScale(efMul(eqA, eqB), 2n));
  const expectedEqRes = efMul(eqAcc, eqTermExp);

  const advEfQueue = [
    eqA,                 // stored to RAM[60] -> R1 for EQ_STEP test
    eqB,                 // stored to RAM[61] -> R2 for EQ_STEP test
    eqAcc,               // R0 for EQ_STEP test
    [1n, wHInv, 999n],   // R7 = [1, wHInv, 999] for fused MERKLE3_STEP y_base_inv!
    [101n, 202n, 303n],  // leaf[0..2] -> R0
    [404n, 505n, 0n],    // leaf[3..4] -> stored to RAM, loaded into R1
    [777n, 888n, 999n],  // arbitrary EF test for ADV_EF || STORE
  ];
  const dmAdvQueue = [
    [1001n, 1002n, 1003n, 1004n, 1005n, 1006n, 1007n, 1008n, 1009n], // DM_ABSORB_ADV (plain, reg=1)
    [2001n, 2002n, 2003n, 2004n, 2005n, 2006n, 2007n, 2008n, 2009n], // DM_ABSORB_ADV_PERM (fused, reg=3)
  ];
  let advIdx = 0;
  let dmAdvIdx = 0;
  let merkleIdx = 0;

  // Program (1-indexed: PC = 1..prog.length; PC = 0 is hardcoded HALT!)
  // Exercises EVERY opcode, VLIW combination, DM_ABSORB(_ADV)(_PERM), MERKLE3_STEP (w/ fused R7 y_base_inv),
  // BF_STEP (w/ IMM rot_m + VLIW LOAD/STORE), EQ_STEP (w/ VLIW LOAD R2), ADV_EF, ASSERT_ZERO, ASSERT_EQ_PTR0!
  const prog = [
    // PC 1..3: Setup scalars
    {op: OP.SET_SCALAR, reg: 0, imm: 0n},          // idx = 0
    {op: OP.SET_SCALAR, reg: 2, imm: 10n},         // ptr0 = 10
    {op: OP.SET_SCALAR, reg: 3, imm: 1025n},       // ptr1 = 1025
    // PC 4..6: SET_R0 + RANGE_36 + PUB_CONSUME
    {op: OP.SET_R0, imm: 123456789n},
    {op: OP.RANGE_36},
    {op: OP.PUB_CONSUME},
    // PC 7..11: VLIW STORE + ROT_6
    {op: OP.SET_R0, imm: 42n, memSt: 1, usePtr1: 0, incPtr: 1},
    {op: OP.SET_R0, imm: 7n, memSt: 1, usePtr1: 0, incPtr: 1},
    {op: OP.ROT_6},
    {op: OP.SET_R0, imm: 13n},
    {op: OP.ROT_6},
    // PC 12..20: VLIW LOAD + ALU (ADD, SUB, MUL, MAC) + BF_STEP (IMM rot_m + parallel STORE & LOAD!)
    {op: OP.SET_SCALAR, reg: 2, imm: 10n},
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0, incPtr: 1},
    {op: OP.NOP, reg: LD_REG.R2, memLd: 1, usePtr1: 0, incPtr: 1},
    {op: OP.ADD, memSt: 1, usePtr1: 0, incPtr: 1},
    {op: OP.SUB, memSt: 1, usePtr1: 0, incPtr: 1},
    {op: OP.MUL, memSt: 1, usePtr1: 1, incPtr: 1},
    {op: OP.MAC, reg: LD_REG.R1, memLd: 1, usePtr1: 0, incPtr: 0},
    {op: OP.BF_STEP, imm: 12345n, memSt: 1, usePtr1: 1, incPtr: 1},                  // PC 19: BF_STEP(IMM) || STORE [ptr1++]
    {op: OP.BF_STEP, reg: LD_REG.R1, imm: 54321n, memLd: 1, usePtr1: 0, incPtr: 1}, // PC 20: BF_STEP(IMM) || LOAD R1 [ptr0++]
    // PC 21..28: ROT_6 x 3 + DM_ABSORB (reg=0,1,2,3) + PERM_START
    {op: OP.ROT_6},
    {op: OP.ROT_6},
    {op: OP.ROT_6},
    {op: OP.DM_ABSORB, reg: 0},                    // plain DM_ABSORB (R5..R7)
    {op: OP.PERM_START},
    {op: OP.DM_ABSORB, reg: 1},                    // DM_ABSORB_ADV (cols[42..50], stays in is_cpu)
    {op: OP.DM_ABSORB, reg: 2},                    // DM_ABSORB_PERM (R5..R7 + fused PERM_START)
    {op: OP.DM_ABSORB, reg: 3},                    // DM_ABSORB_ADV_PERM (cols[42..50] + fused PERM_START)
    // PC 29: PUB_CONSUME word 1
    {op: OP.PUB_CONSUME},
    // PC 30..36: Full 1-cycle EQ_STEP (NOP w/ rb0=1, rb1=0) + parallel LOAD R2!
    {op: OP.SET_SCALAR, reg: 2, imm: 60n},         // PC 30: ptr0 = 60
    {op: OP.SET_R0, reg: 1},                       // PC 31: ADV_EF -> R0 = eqA
    {op: OP.SET_R0, reg: 1, memSt: 1, usePtr1: 0, incPtr: 1}, // PC 32: STORE [60]=eqA; ADV_EF -> R0 = eqB
    {op: OP.SET_R0, reg: 1, memSt: 1, usePtr1: 0, incPtr: 1}, // PC 33: STORE [61]=eqB; ADV_EF -> R0 = eqAcc
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0, imm: P - 2n}, // PC 34: LOAD R1 = eqA (R0 preserved = eqAcc!)
    {op: OP.NOP, reg: LD_REG.R2, memLd: 1, usePtr1: 0, imm: P - 1n}, // PC 35: LOAD R2 = eqB (note: rb0=1 runs EQ_STEP on old R1,R2, R0 reloaded next!)
    {op: OP.SET_SCALAR, reg: 2, imm: 60n},         // PC 36: reset ptr0 = 60
  ];
  // Reload R0 = eqAcc cleanly without clobbering R1, R2:
  advEfQueue.splice(3, 0, eqAcc); // insert extra eqAcc right after first eqAcc!
  const pcEqTest = prog.length + 2; // PC 38!
  prog.push(
    {op: OP.SET_R0, reg: 1},                       // PC 37: ADV_EF -> R0 = eqAcc (R1=eqA, R2=eqB!)
    {op: OP.NOP, reg: 1, memLd: 1, usePtr1: 0, incPtr: 1}, // PC 38: EQ_STEP || LOAD R2 [60++] -> R0_next = expectedEqRes!
    // PC 39..41: Loop test (LOOP_DEC + BF_STEP w/ IMM)
    {op: OP.SET_SCALAR, reg: 1, imm: 2n},
    {op: OP.BF_STEP, imm: 77n, memSt: 1, usePtr1: 0, incPtr: 1}, // PC 40
    {op: OP.LOOP_DEC, imm: 40n},                                 // PC 41
    // Real 3-level 3-ary MERKLE3_STEP path test WITH fused y_base_inv in R7!
    //   1. Initialize R7 = [1, wHInv, 999], R6 = 0, R5 = 0 (via ADV_EF + ROT_6 x 5)
    {op: OP.SET_R0, reg: 1},                       // ADV_EF: R0 <- [1, wHInv, 999]
    {op: OP.ROT_6}, // R3 = [1, wHInv, 999]
    {op: OP.SET_R0, imm: 0n},
    {op: OP.ROT_6}, // R4 = [1, wHInv, 999]
    {op: OP.SET_R0, imm: 0n},
    {op: OP.ROT_6}, // R5 = [1, wHInv, 999]
    {op: OP.SET_R0, imm: 0n},
    {op: OP.ROT_6}, // R6 = [1, wHInv, 999], R5 = 0
    {op: OP.SET_R0, imm: 0n},
    {op: OP.ROT_6}, // R7 = [1, wHInv, 999], R6 = 0, R5 = 0!
    //   2. Load leaf digest [101,202,303,404,505] into S[0..4] = (R0, R1[0..1]) via ADV_EF!
    {op: OP.SET_SCALAR, reg: 2, imm: 50n},         // ptr0 = 50
    {op: OP.SET_R0, reg: 1},                       // ADV_EF: R0 <- [101, 202, 303]
    {op: OP.SET_R0, reg: 1, memSt: 1, usePtr1: 0, incPtr: 1}, // ADV_EF || STORE [50] = [101,202,303]; R0 <- [404,505,0]
    {op: OP.SET_R0, reg: 1, memSt: 1, usePtr1: 0, incPtr: 1}, // ADV_EF || STORE [51] = [404,505,0]; R0 <- [777,888,999]
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0, imm: P - 1n}, // LOAD R1 <- [51] = [404,505,0]
    {op: OP.NOP, reg: LD_REG.R2, memLd: 1, usePtr1: 0, imm: P - 2n}, // LOAD R2 <- [50] = [101,202,303]
    {op: OP.SET_R0, imm: 0n},                      // R0 = 0
    {op: OP.NOP, reg: 2},                          // ASSERT_ZERO (rb1=1, usePtr1=0): verifies R0 == (0,0,0)!
    {op: OP.SET_SCALAR, reg: 2, imm: 0n},          // ptr0 = 0 (RAM[0] = [0,0,0])
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0}, // R1 = [0,0,0]
    {op: OP.ADD},                                  // R0 = R1 + R2 = [101,202,303]
    {op: OP.NOP, reg: LD_REG.R1, memLd: 1, usePtr1: 0, imm: 51n}, // R1 = [404,505,0] -> S[0..4] == merkleLeaf!
    //   3. Initialize ptr0 = 0, ptr1 = 1, loop_cnt = 2 (3 iterations: lc = 2, 1, 0 -> 3 levels!)
    {op: OP.SET_SCALAR, reg: 2, imm: 0n},          // ptr0 = 0
    {op: OP.SET_SCALAR, reg: 3, imm: 1n},          // ptr1 = 1
    {op: OP.SET_SCALAR, reg: 1, imm: 2n},          // loop_cnt = 2
  );
  const pcMerkleLoop = prog.length + 1;
  prog.push(
    //   4. Loop body: MERKLE3_STEP + LOOP_DEC -> pcMerkleLoop
    {op: OP.MERKLE3_STEP},
    {op: OP.LOOP_DEC, imm: BigInt(pcMerkleLoop)},
  );
  const pcMerkleFeedforward = prog.length + 1;
  prog.push(
    //   5. Final Davies-Meyer feedforward: DM_ABSORB (reg=0) computes S[0..4] += R5_R6[0..4] == expectedMerkleRoot!
    {op: OP.DM_ABSORB, reg: 0},
    //   6. Check root[0] & R7[0] == expectedYBaseInv via PUB_CONSUME & check ptr0 == expectedLeafIdx via ASSERT_EQ_PTR0!
    {op: OP.PUB_CONSUME},                          // consumes root[0]
    {op: OP.ROT_6},                                // R0 <- R7 = [expectedYBaseInv, expectedWCurEnd, 999]
    {op: OP.PUB_CONSUME},                          // consumes expectedYBaseInv
    {op: OP.SET_R0, imm: expectedLeafIdx},         // R0 = (11, 0, 0)
    {op: OP.NOP, reg: 2, usePtr1: 1},              // ASSERT_EQ_PTR0 (rb1=1, usePtr1=1): verifies R0 == (ptr0, 0, 0)!
    //   7. Branch to hardcoded HALT at PC = 0!
    {op: OP.SET_SCALAR, reg: 1, imm: 1n},
    {op: OP.LOOP_DEC, imm: 0n},
  );

  const romWords = prog.map(packInstr);
  while (romWords.length < N_ROM) romWords.push(packInstr({op: OP.NOP}));
  const romHash = computeRomHash(romWords, N_ROM);

  const rows = Array.from({length: nRows}, () => new Array(N_COLS).fill(0n));
  const romMult = new BigInt64Array(N_ROM + 1); // 1-indexed PC = 1..1408
  const u12Mult = new BigInt64Array(4096);
  const ramState = Array.from({length: 2048}, () => ({v: [0n, 0n, 0n], ts: 0n}));
  const pubConsumed = [];

  function emitPerm5(r0Idx, sStart, saved) {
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
    emitFull2(r0Idx,     1, 0, RC_INIT[0],  RC_INIT[1]);
    emitFull2(r0Idx + 1, 2, 1, RC_INIT[2],  RC_INIT[3]);
    {
      const row = rows[r0Idx + 2];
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
    emitFull2(r0Idx + 3, 4, 2, RC_FINAL[0], RC_FINAL[1]);
    emitFull2(r0Idx + 4, 5, 3, RC_FINAL[2], RC_FINAL[3]);
    return st;
  }

  // 1. Execution Window FIRST? No, Boot Window structure is fixed; fill Boot multiplicities after Execution!
  const romSlotLoc = new Array(N_ROM + 1); // [rowIdx, fracIdx 0..3]
  let bootFinalS = null;
  {
    let r = BOOT_START_ROW;
    let st = new Array(16).fill(0n);
    st[11] = DOMAIN_ROM;
    for (let blk = 0; blk < BOOT_BLOCKS; blk++) {
      const basePc = blk * RATE + 1;
      // sub = 0 (bootA): emit 4 words basePc..basePc+3, absorb into S[0..3]
      {
        const row = rows[r];
        for (let i = 0; i < 16; i++) row[i] = st[i];
        row[COL.PC] = BigInt(basePc);
        row[COL.F1_A] = BigInt(basePc + 1);
        row[COL.F2_A] = BigInt(basePc + 2);
        row[COL.F3_A] = BigInt(basePc + 3);
        row[COL.TAG12] = TAG_ROM;
        const ws = [0, 1, 2, 3].map((k) => romWords[basePc - 1 + k]);
        row[COL.INSTR_PACK] = ws[0];
        row[COL.F1_V0] = ws[1];
        row[COL.F2_V0] = ws[2];
        row[COL.F3_V0] = ws[3];
        for (let k = 0; k < 4; k++) {
          romSlotLoc[basePc + k] = [r, k];
          st[k] = fAdd(st[k], ws[k]);
        }
        r++;
      }
      // sub = 1 (bootB): emit 4 words basePc+4..basePc+7, absorb into S[4..7]
      {
        const row = rows[r];
        for (let i = 0; i < 16; i++) row[i] = st[i];
        row[COL.PC] = BigInt(basePc + 4);
        row[COL.F1_A] = BigInt(basePc + 5);
        row[COL.F2_A] = BigInt(basePc + 6);
        row[COL.F3_A] = BigInt(basePc + 7);
        row[COL.TAG12] = TAG_ROM;
        const ws = [4, 5, 6, 7].map((k) => romWords[basePc - 1 + k]);
        row[COL.INSTR_PACK] = ws[0];
        row[COL.F1_V0] = ws[1];
        row[COL.F2_V0] = ws[2];
        row[COL.F3_V0] = ws[3];
        for (let k = 0; k < 4; k++) {
          romSlotLoc[basePc + 4 + k] = [r, k];
          st[4 + k] = fAdd(st[4 + k], ws[k]);
        }
        r++;
      }
      // sub = 2 (bootP): emit 3 words basePc+8..basePc+10, absorb into S[8..10], enter M_E(S_abs)
      {
        const row = rows[r];
        for (let i = 0; i < 16; i++) row[i] = st[i];
        row[COL.PC] = BigInt(basePc + 8);
        row[COL.F1_A] = BigInt(basePc + 9);
        row[COL.F2_A] = BigInt(basePc + 10);
        row[COL.F3_A] = BigInt(basePc + 11);
        row[COL.TAG12] = TAG_ROM;
        const ws = [8, 9, 10].map((k) => romWords[basePc - 1 + k]);
        row[COL.INSTR_PACK] = ws[0];
        row[COL.F1_V0] = ws[1];
        row[COL.F2_V0] = ws[2];
        for (let k = 0; k < 3; k++) {
          romSlotLoc[basePc + 8 + k] = [r, k];
          st[8 + k] = fAdd(st[8 + k], ws[k]);
        }
        const sMe = applyMeF(st);
        r++;
        st = emitPerm5(r, sMe, {pc: 0n, hi: new Array(12).fill(0n)});
        r += 5;
      }
    }
    bootFinalS = st;
  }

  // 2. Execution Window (3072..nRows-1; starts at PC = 1, halts at PC = 0 wrapping seamlessly into row 0!)
  let finalS = null, finalHi = null;
  let computedMerkleRoot = null, computedYBaseInv = null, computedWCurEnd = null, computedR7_2 = null;
  let computedEqRes = null, computedAdvPermOut = null, expectedAdvPermOut = null;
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
      row[COL.TAG12] = TAG_RAM; // default when M1 = M2 = 0 (updated below for PUB / RANGE)

      if (op !== OP.HALT) {
        romMult[pcNum] += 1n;
        row[COL.M0] = P - 1n;
      }

      const curRegs = Array.from({length: 8}, (_, k) => getReg(k));
      const curIdx = S[15], curLc = hi[9], curP0 = hi[10], curP1 = hi[11];

      let loadedVal = null;
      if (isMem) {
        const ptrVal = usePtr1 ? curP1 : curP0;
        const addr = op === OP.BF_STEP ? Number(ptrVal) : Number(fAdd(ptrVal, fMod(imm)));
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
        row[COL.TAG12] = TAG_RAM;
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
        if ((reg >> 1) & 1) {
          const exp0 = usePtr1 ? curP0 : 0n;
          if (curRegs[0][0] !== exp0 || curRegs[0][1] !== 0n || curRegs[0][2] !== 0n) {
            throw new Error(`ASSERT_${usePtr1 ? 'EQ_PTR0' : 'ZERO'} failed at pc=${pcNum}: R0=${curRegs[0]} exp0=${exp0}`);
          }
        }
        if (reg & 1) {
          const eqT = efAdd(efSub(efSub([1n, 0n, 0n], curRegs[1]), curRegs[2]), efScale(efMul(curRegs[1], curRegs[2]), 2n));
          const res = efMul(curRegs[0], eqT);
          setReg(0, res);
          if (pcNum === pcEqTest) computedEqRes = [...res];
        }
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
        const rw = efScale(curRegs[3], fMod(imm));
        setReg(0, efAdd(sum, efMul(rw, diff)));
        pc += 1n; r++;
      } else if (op === OP.ROT_6) {
        setReg(0, curRegs[7]); setReg(3, curRegs[0]); setReg(4, curRegs[3]);
        setReg(5, curRegs[4]); setReg(6, curRegs[5]); setReg(7, curRegs[6]);
        pc += 1n; r++;
      } else if (op === OP.SET_R0) {
        if (reg & 1) {
          setReg(0, advEfQueue[advIdx++] ?? [0n, 0n, 0n]);
        } else {
          setReg(0, [fMod(imm), 0n, 0n]);
        }
        pc += 1n; r++;
      } else if (op === OP.PERM_START) {
        const sMe = applyMeF(S);
        pc += 1n; r++;
        S = emitPerm5(r, sMe, {pc, hi});
        r += 5;
      } else if (op === OP.DM_ABSORB) {
        const useAdv = (reg & 1) !== 0;
        const doPerm = ((reg >> 1) & 1) !== 0;
        const adv = useAdv ? (dmAdvQueue[dmAdvIdx++] ?? new Array(9).fill(0n)) : null;
        if (useAdv) {
          for (let i = 0; i < 9; i++) row[COL.F1_A + i] = adv[i];
        }
        const sAbs = [...S];
        for (let i = 0; i < 9; i++) sAbs[i] = fAdd(sAbs[i], useAdv ? adv[i] : hi[i]);
        if (doPerm) {
          const sMe = applyMeF(sAbs);
          pc += 1n; r++;
          S = emitPerm5(r, sMe, {pc, hi});
          r += 5;
          if (useAdv) {
            expectedAdvPermOut = dmGl16Permute(sAbs);
            computedAdvPermOut = [...S];
          }
        } else {
          S = sAbs;
          if (pcNum === pcMerkleFeedforward) {
            computedMerkleRoot = S.slice(0, 5);
            computedYBaseInv = hi[6];
            computedWCurEnd = hi[7];
            computedR7_2 = hi[8];
          }
          pc += 1n; r++;
        }
      } else if (op === OP.MERKLE3_STEP) {
        const lv = merkleLevels[merkleIdx++];
        const t0v = lv.trit === 1 ? 1n : 0n;
        const t1v = lv.trit === 2 ? 1n : 0n;
        row[COL.DT_B0] = t0v;
        row[COL.DT_B1] = t1v;
        for (let j = 0; j < 5; j++) {
          row[COL.F1_A + j] = lv.sib0[j];
          row[COL.F2_A + j] = lv.sib1[j];
        }
        const cur = [0, 1, 2, 3, 4].map((j) => fAdd(S[j], hi[j]));
        const ch = lv.trit === 0
          ? [cur, lv.sib0, lv.sib1]
          : lv.trit === 1
            ? [lv.sib0, cur, lv.sib1]
            : [lv.sib0, lv.sib1, cur];
        const x = [...ch[0], ...ch[1], ...ch[2], DOMAIN_NODE_3];
        for (let j = 0; j < 5; j++) hi[j] = x[j]; // save x[0..4] into R5, R6[0..1]
        // Fused y_base_inv radix-3 powering in R7[0..1] (hi[6..7]):
        const curW = hi[7];
        const curW2 = fMul(curW, curW);
        const fac = lv.trit === 0 ? 1n : (lv.trit === 1 ? curW : curW2);
        hi[6] = fMul(hi[6], fac);
        hi[7] = fMul(curW2, curW);
        hi[10] = fAdd(curP0, fMul(BigInt(lv.trit), curP1));
        hi[11] = fMul(curP1, 3n);
        const sMe = applyMeF(x);
        pc += 1n; r++;
        S = emitPerm5(r, sMe, {pc, hi});
        r += 5;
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
        row[COL.TAG12] = TAG_U12;
        u12Mult[l0] += 1n; u12Mult[l1] += 1n; u12Mult[l2] += 1n;
        pc += 1n; r++;
      } else if (op === OP.PUB_CONSUME) {
        row[COL.F1_A] = curIdx; row[COL.F1_V0] = curRegs[0][0]; row[COL.M1] = P - 1n;
        row[COL.TAG12] = TAG_PUB;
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

  for (let i = 1; i <= N_ROM; i++) {
    const [rIdx, fIdx] = romSlotLoc[i];
    rows[rIdx][COL.M0 + fIdx] = fMod(romMult[i]);
  }

  // 3. Single Contiguous Table Window (0..2047: 2,048 RAM_INIT/FINAL + 4,096 T_U12!)
  for (let i = 0; i < 16; i++) rows[0][i] = finalS[i];
  for (let i = 0; i < 12; i++) rows[0][20 + i] = finalHi[i];
  for (let addr = 0; addr < 2048; addr++) {
    const ri = rows[addr], c0 = ramState[addr];
    ri[COL.PC] = BigInt(addr); ri[COL.F1_A] = BigInt(addr); ri[COL.F2_A] = BigInt(addr);
    ri[COL.F2_V0] = c0.v[0]; ri[COL.F2_V1] = c0.v[1]; ri[COL.F2_V2] = c0.v[2]; ri[COL.F2_TS] = c0.ts;
    ri[COL.F3_A] = BigInt(2048 + addr);
    ri[COL.TAG12] = TAG_RAM;
    ri[COL.M0] = fMod(u12Mult[addr]); ri[COL.M1] = 1n; ri[COL.M2] = P - 1n; ri[COL.M3] = fMod(u12Mult[2048 + addr]);
  }

  return {
    rows, romHash, romWords, pubConsumed, logRows, nRows,
    expectedMerkleRoot, computedMerkleRoot, expectedLeafIdx,
    expectedYBaseInv, computedYBaseInv, expectedWCurEnd, computedWCurEnd, computedR7_2,
    expectedEqRes, computedEqRes, expectedAdvPermOut, computedAdvPermOut,
  };
}
