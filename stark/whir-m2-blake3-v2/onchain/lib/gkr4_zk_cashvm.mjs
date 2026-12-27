// CashVM (BCH-2026) 100% Zero-Leak 4-ary ZK-GKR4 Verifier (`CODE_GKR4` on IN 3).
//   - Verifies ALL 7 layers of ZK-GKR4 (Layer 0 4-ary root + Layers k=1..6 masked deg-9/deg-5 SC + boundaries)
//   - Streams `gkr_claims_batched` = sum_{k=0}^5 (U_{k+1}*eta^{2k} + v_{g,k+1}*eta^{2k+1})
//   - Uses COLSK + MUL_COL17_PK inside SC_DEG5_LOOP (36 rds) & SC_DEG9_ONE (6 rds) -> ~4.8M ops (~61% of IN 3 budget!)
//   - Emits HANDOFF_GKR (1,520 B) =
//       st_after(32) || r_leaf(336) || s_leaf_hat(24) || lambda_lu(24) || gkr_claims_batched(24)
//       || r_primes_0..4(720) || s_pairs_0..4(240) || mu_next_0..4(120)
//     so IN 1 computes W0_ALL (blk0 + blk1 + blk2 + blk3) in ONE shared EXPAND_EQ_7 pass!
//   - Uses Tier-0 Global 1-Byte IDs (GID 0..9) + compact_v2 Local 1-Byte Pool (10..16)!
import {asm} from './asm.mjs';
import {GID, P_PACKED} from './air_v2.mjs';

const B0 = Uint8Array.of(0);

// Shared IDs from CODE_CORE (above 16, pinned in CODE_CORE!)
export const CID_EXT = Object.freeze({
  MUL_COL17_PK: 41,
  SQZ_EF_PK: 50,
});

// Local helper IDs inside CODE_GKR4 (remapped into 10..16 + 17.. by compact_v2!)
export const GKID = Object.freeze({
  ADD_FRAC: 60,
  COMBINE4_KEEP: 61,
  LERP_PK: 62,
  UNP_EFS_CANON: 63,
  EVAL_EQ2_PQ: 64,
  SC_DEG5_LOOP: 65,
  SC_DEG9_ONE: 66,
  EVAL_EQ_PK51: 67,
  PK51_TO_24_BLOB: 68,
  GKR4_ZK_MAIN: 98,
});

export const HANDOFF_GKR_BYTES = 32 + 336 + 24 + 24 + 24 + 720 + 240 + 120; // 1,520 B

/**
 * Build raw `CODE_GKR4` blob (defining local helpers + `GKR4_ZK_MAIN`, then invoking `GKR4_ZK_MAIN`).
 *
 * Stack in:  [st_before_gkr(32B), gkr4_proof(7272B), eta_24B]
 * Stack out: [handoff_1520B]
 */
export function buildGkr4ZkRawBlob() {
  const defs = [];
  const def = (id, ...body) => defs.push(asm(asm(...body), id, 'DEFINE'));

  const mul = [GID.MULE_PK, 'INVOKE'];
  const mraw = [GID.MULE_RAW, 'INVOKE'];
  const canon = [GID.CANON17, 'INVOKE'];
  const ppk = [GID.P_PK, 'INVOKE'];
  const unp = [GID.UNP_PK_CANON, 'INVOKE'];
  const pk24 = [GID.PK17_TO_24, 'INVOKE'];
  const unpk = [GID.UNPK_SK, 'INVOKE'];
  const colsk = [GID.COLSK, 'INVOKE'];
  const mcol = [CID_EXT.MUL_COL17_PK, 'INVOKE'];
  const sqz = [CID_EXT.SQZ_EF_PK, 'INVOKE'];

  // ADD_FRAC: [p0, q0, p1, q1] -> [p_out, q_out]
  def(GKID.ADD_FRAC,
    2, 'PICK', 'OVER', ...mul, 'TOALTSTACK',
    3, 'ROLL', ...mraw,
    'ROT', 'ROT', ...mraw,
    'ADD', ...canon,
    'FROMALTSTACK',
  );

  // COMBINE4_KEEP: [p0, q0, p1, q1, p2, q2, p3, q3] -> [p0..q3, p_out, q_out]
  def(GKID.COMBINE4_KEEP,
    7, 'PICK', 7, 'PICK', 7, 'PICK', 7, 'PICK',
    7, 'PICK', 7, 'PICK', 7, 'PICK', 7, 'PICK',
    GKID.ADD_FRAC, 'INVOKE', 'TOALTSTACK', 'TOALTSTACK',
    GKID.ADD_FRAC, 'INVOKE', 'FROMALTSTACK', 'FROMALTSTACK',
    GKID.ADD_FRAC, 'INVOKE',
  );

  // LERP_PK: [a, b, s] -> [canon(a + s*(b - a))]
  def(GKID.LERP_PK,
    'ROT', 'DUP', 'TOALTSTACK',
    'ROT', 'SWAP', 'SUB', ...ppk, 'ADD',
    ...mraw, 'FROMALTSTACK', 'ADD', ...canon,
  );

  // UNP_EFS_CANON: [blob_24kB] -> [e_0, ..., e_{k-1}]
  def(GKID.UNP_EFS_CANON,
    'BEGIN',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // EVAL_EQ2_PQ: [p0, q0, p1, q1, p2, q2, p3, q3, s0, s1] -> [p_next, q_next]
  def(GKID.EVAL_EQ2_PQ,
    9, 'ROLL', 8, 'ROLL', 3, 'PICK', GKID.LERP_PK, 'INVOKE', 'TOALTSTACK',
    5, 'ROLL', 4, 'ROLL', 3, 'PICK', GKID.LERP_PK, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 2, 'PICK', GKID.LERP_PK, 'INVOKE', 'TOALTSTACK',
    5, 'ROLL', 5, 'ROLL', 3, 'PICK', GKID.LERP_PK, 'INVOKE', 'TOALTSTACK',
    3, 'ROLL', 3, 'ROLL', 3, 'ROLL', GKID.LERP_PK, 'INVOKE',
    'FROMALTSTACK', 'SWAP', 'ROT', GKID.LERP_PK, 'INVOKE',
    'FROMALTSTACK', 'SWAP',
  );

  // EVAL_EQ_PK51: [a_51kB, b_51kB] -> [eq_pk]
  def(GKID.EVAL_EQ_PK51,
    1, 'ROT', 'ROT',
    'BEGIN',
      51, 'SPLIT', 'TOALTSTACK', 'SWAP', 51, 'SPLIT', 'TOALTSTACK',
      'BIN2NUM', 'SWAP', 'BIN2NUM',
      '2DUP', ...mul, 'DUP', 'ADD',
      'SWAP', 'SUB', 'SWAP', 'SUB', ...ppk, 'DUP', 'ADD', 'ADD', '1ADD',
      ...mul,
      'FROMALTSTACK', 'FROMALTSTACK',
      'SIZE', 'NOT',
    'UNTIL',
    '2DROP',
  );

  // PK51_TO_24_BLOB: [blob_51kB] -> [blob_24kB]
  def(GKID.PK51_TO_24_BLOB,
    new Uint8Array(0), 'SWAP',
    'BEGIN',
      51, 'SPLIT', 'TOALTSTACK', 'BIN2NUM', ...pk24, 'CAT',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL', 'DROP',
  );

  // SC_DEG9_ONE (COLSK + MUL_COL17_PK!): [st(2), cl_pk(1), msg216(0)] -> [st'(2), cl_new(1), r0_pk(0)]
  def(GKID.SC_DEG9_ONE,
    2, 'ROLL', B0, 'CAT', 1, 'PICK', 'CAT', 'SHA256',         // [cl(2), msg(1), st'(0)]
    ...sqz,                                                   // [cl(3), msg(2), st''(1), r0(0)]
    'SWAP', 'TOALTSTACK',                                     // alt: [st'']
    'DUP', 'TOALTSTACK',                                      // alt: [st'', r0]
    ...unpk, ...colsk,                                        // [cl(4), msg(3), R0(2), R1(1), R2(0)]
    3, 'ROLL', 24, 'SPLIT', 'SWAP', ...unp, 'TOALTSTACK',     // alt: [st'', r0, c0] | [cl(4), R0(3), R1(2), R2(1), rem192(0)]
    0, 0, 'ROT',                                              // [cl(6), R0(5), R1(4), R2(3), sumHi(2), acc(1), rem192(0)]
    'BEGIN',
      'SIZE', 24, 'SUB', 'SPLIT', 'SWAP', 'TOALTSTACK',
      ...unp,
      'DUP', 3, 'ROLL', 'ADD', 'ROT', 'ROT',                  // [cl(6), R0(5), R1(4), R2(3), sumHi'(2), acc(1), cd(0)]
      5, 'PICK', 5, 'PICK', 5, 'PICK', 4, 'ROLL', ...mcol, 'ADD',
      'FROMALTSTACK', 'SIZE', 'NOT',
    'UNTIL',
    'DROP',                                                   // [cl(5), R0(4), R1(3), R2(2), sumHi(1), acc(0)]
    'SWAP', 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'DUP', 'ADD', 'ADD',
    5, 'ROLL', 'SWAP', 'SUB', 10n * P_PACKED, 'ADD', ...canon,// [R0(4), R1(3), R2(2), acc(1), c1(0)]
    4, 'PICK', 4, 'PICK', 4, 'PICK', 4, 'ROLL', ...mcol, 'ADD',// [R0(3), R1(2), R2(1), h1(0)]
    ...mcol, 'FROMALTSTACK', 'ADD', ...canon,                 // [cl_new(0)]
    'FROMALTSTACK', 'FROMALTSTACK', 'ROT', 'ROT',             // [st''(2), cl_new(1), r0(0)]
  );

  // SC_DEG5_LOOP (COLSK + MUL_COL17_PK! 0 CANON17 in Horner, ~35% faster than MULE_PK!):
  //   Stack in:  [st(2), cl_pk(1), sc_blob_120kB(0)]
  //   Stack out: [st'(2), cl_new(1), r_tail_51kB(0)]
  def(GKID.SC_DEG5_LOOP,
    new Uint8Array(0), 'TOALTSTACK',
    'BEGIN',
      120, 'SPLIT',                                           // [st(3), cl(2), msg120(1), rem(0)]
      3, 'ROLL', B0, 'CAT', 2, 'PICK', 'CAT', 'SHA256',       // [cl(3), msg(2), rem(1), st'(0)]
      ...sqz,                                                 // [cl(4), msg(3), rem(2), st''(1), r(0)]
      'DUP', 51, 'NUM2BIN', 'FROMALTSTACK', 'SWAP', 'CAT', 'TOALTSTACK',
      ...unpk, ...colsk,                                      // [cl(6), msg(5), rem(4), st''(3), R0(2), R1(1), R2(0)]
      5, 'ROLL',                                              // [cl(6), rem(5), st''(4), R0(3), R1(2), R2(1), msg(0)]
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      24, 'SPLIT', 'SWAP', ...unp, 'SWAP',
      ...unp,                                                 // [cl(10), rem(9), st''(8), R0(7), R1(6), R2(5), c0(4), c2(3), c3(2), c4(1), c5(0)]
      '2DUP', 'ADD', 3, 'PICK', 'ADD', 4, 'PICK', 'ADD', 5, 'PICK', 'DUP', 'ADD', 'ADD',
      11, 'ROLL', 'SWAP', 'SUB', 6n * P_PACKED, 'ADD', 'TOALTSTACK',
      // [rem(9), st''(8), R0(7), R1(6), R2(5), c0(4), c2(3), c3(2), c4(1), c5(0)]
      7, 'PICK', 7, 'PICK', 7, 'PICK', 3, 'ROLL', ...mcol, 'ADD', // h4 = c5*r + c4
      6, 'PICK', 6, 'PICK', 6, 'PICK', 3, 'ROLL', ...mcol, 'ADD', // h3 = h4*r + c3
      5, 'PICK', 5, 'PICK', 5, 'PICK', 3, 'ROLL', ...mcol, 'ADD', // h2 = h3*r + c2
      4, 'PICK', 4, 'PICK', 4, 'PICK', 3, 'ROLL', ...mcol, 'FROMALTSTACK', 'ADD', // h1 = h2*r + c1
      // [rem(5), st''(4), R0(3), R1(2), R2(1), c0(0? wait: c0(1), h1(0))]
      // Reorder [R0(4), R1(3), R2(2), c0(1), h1(0)] -> c0 to alt, then MUL_COL17_PK(R0,R1,R2,h1) + c0!
      'SWAP', 'TOALTSTACK', ...mcol, 'FROMALTSTACK', 'ADD', ...canon, // [rem(2), st''(1), cl_new(0)]
      'ROT', 'SIZE', 'NOT',
    'UNTIL',
    'DROP', 'FROMALTSTACK',
  );

  // =========================================================================
  // Main Body: GKR4_ZK_MAIN
  // Stack in: [st(2), proof(1), eta_24B(0)]
  // =========================================================================
  const ops = [
    1, 'PICK', 'SIZE', 'NIP', 7272, 'NUMEQUALVERIFY',
    ...unp,
  ];
  const frame = ['st', 'proof', 'eta'];
  const dep = (name, ex = 0) => {
    const idx = frame.lastIndexOf(name);
    if (idx < 0) throw new Error('missing gkr frame var: ' + name);
    return (frame.length - 1 - idx) + ex;
  };
  const roll = (name) => {
    const d = dep(name);
    if (d === 1) ops.push('SWAP');
    else if (d === 2) ops.push('ROT');
    else if (d > 0) ops.push(d, 'ROLL');
    const idx = frame.lastIndexOf(name);
    frame.splice(idx, 1);
    frame.push(name);
  };
  const pick = (name, ex = 0) => ops.push(dep(name, ex), 'PICK');
  const pop = (n = 1) => { for (let i = 0; i < n; i++) frame.pop(); };
  const push = (...names) => frame.push(...names);

  // Running accumulators + handoff logs for IN 1 (W0_GKR):
  ops.push(0); push('claimsAcc');
  ops.push(1); push('cPow');
  ops.push(new Uint8Array(0)); push('rpLog');  // rPrimes[0..4] (30 x 51B -> converted to 720 B at end!)
  ops.push(new Uint8Array(0)); push('spLog');  // sPairs[0..4]  (10 x 51B -> converted to 240 B at end!)
  ops.push(new Uint8Array(0)); push('muLog');  // muNext[0..4]  (5  x 51B -> converted to 120 B at end!)

  // 1. Layer 0 (4-ary root: 192 B ch0 + 24 B invDen0)
  roll('proof'); ops.push(192, 'SPLIT'); pop(1); push('ch0B', 'proof');
  roll('proof'); ops.push(24, 'SPLIT'); pop(1); push('inv24', 'proof');
  roll('st'); pick('ch0B'); ops.push(GID.OBS, 'INVOKE'); pop(1); push('st');
  roll('ch0B'); ops.push(GKID.UNP_EFS_CANON, 'INVOKE'); pop(1);
  push('p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3');
  ops.push(GKID.COMBINE4_KEEP, 'INVOKE'); push('pRoot', 'qRoot');
  roll('pRoot'); ops.push(0, 'NUMEQUALVERIFY'); pop(1);
  roll('qRoot'); roll('inv24'); ops.push(...unp, ...mul, 1, 'NUMEQUALVERIFY'); pop(2);

  roll('st'); ops.push(...sqz); pop(1); push('st', 's0');
  pick('s0'); ops.push(51, 'NUM2BIN'); push('s0b');
  roll('st'); ops.push(...sqz); pop(1); push('st', 's1');
  pick('s1'); ops.push(51, 'NUM2BIN'); push('s1b');
  roll('s0b'); roll('s1b'); ops.push('CAT'); pop(2); push('rCur');

  for (const n of ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 's0', 's1']) roll(n);
  ops.push(GKID.EVAL_EQ2_PQ, 'INVOKE'); pop(10); push('pHat', 'qHat');

  roll('st'); ops.push(...sqz); pop(1); push('st', 'mu');
  roll('pHat'); roll('qHat'); pick('mu'); ops.push(...mraw, 'ADD', ...canon); pop(2); push('sHat');

  // 2. Layers k = 1..6
  const layerVars = [2, 4, 6, 8, 10, 12];
  for (let k = 0; k < 6; k++) {
    const nVars = layerVars[k];

    // Read U_k (24 B)
    roll('proof'); ops.push(24, 'SPLIT'); pop(1); push('uB', 'proof');
    roll('st'); pick('uB'); ops.push(GID.OBS, 'INVOKE'); pop(1); push('st');
    roll('uB'); ops.push(...unp); pop(1); push('uK');
    roll('claimsAcc'); pick('uK'); pick('cPow', 1); ops.push(...mraw, 'ADD', ...canon); pop(1); push('claimsAcc');
    roll('cPow'); pick('eta'); ops.push(...mul); pop(1); push('cPow');
    roll('sHat'); roll('uK'); ops.push('ADD', ...canon); pop(2); push('claim');

    // Round 0 (deg 9, 216 B)
    roll('proof'); ops.push(216, 'SPLIT'); pop(1); push('msg0', 'proof');
    roll('st'); roll('claim'); roll('msg0');
    ops.push(GKID.SC_DEG9_ONE, 'INVOKE'); pop(3); push('st', 'claim', 'r0');

    // Rounds 1..nVars-1 (deg 5)
    roll('proof'); ops.push((nVars - 1) * 120, 'SPLIT'); pop(1); push('scRest', 'proof');
    roll('st'); roll('claim'); roll('scRest');
    ops.push(GKID.SC_DEG5_LOOP, 'INVOKE'); pop(3); push('st', 'claim', 'rTail');

    // Full rSc51 = 51B(r0) || rTail
    roll('r0'); ops.push(51, 'NUM2BIN'); pop(1); push('r0b');
    roll('r0b'); roll('rTail'); ops.push('CAT'); pop(2); push('rSc51');

    // Terminal boundary (216 B)
    roll('proof'); ops.push(216, 'SPLIT'); pop(1); push('bnd216', 'proof');
    pick('bnd216'); ops.push(GKID.UNP_EFS_CANON, 'INVOKE');
    push('p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3', 'vgK');
    roll('vgK'); ops.push('TOALTSTACK'); pop(1);
    ops.push(GKID.COMBINE4_KEEP, 'INVOKE'); push('po', 'qo');
    roll('po'); roll('qo'); roll('mu'); ops.push(...mraw, 'ADD', ...canon); pop(3); push('comb');
    roll('rCur'); pick('rSc51'); ops.push(GKID.EVAL_EQ_PK51, 'INVOKE'); pop(1); push('eqV');
    roll('eqV'); roll('comb'); ops.push(...mraw, 'FROMALTSTACK', 'DUP', 'TOALTSTACK', 'ADD', ...canon);
    pop(2); push('expCl');
    roll('expCl'); roll('claim'); ops.push('NUMEQUALVERIFY'); pop(2);

    // Observe bnd216; claimsAcc += cPow * vgK; cPow *= eta
    roll('st'); roll('bnd216'); ops.push(GID.OBS, 'INVOKE'); pop(2); push('st');
    ops.push('FROMALTSTACK'); push('vgK');
    roll('claimsAcc'); roll('vgK'); pick('cPow'); ops.push(...mraw, 'ADD', ...canon); pop(2); push('claimsAcc');
    roll('cPow'); pick('eta'); ops.push(...mul); pop(1); push('cPow');

    // Squeeze (sk0, sk1) & mu_next
    roll('st'); ops.push(...sqz); pop(1); push('st', 'sk0');
    roll('st'); ops.push(...sqz); pop(1); push('st', 'sk1');
    roll('st'); ops.push(...sqz); pop(1); push('st', 'mu');

    // Log rPrimes[k], sPairs[k], muNext[k] for k=0..4 (layer 5's are ALREADY in rLeaf & lambdaLu!)
    if (k < 5) {
      roll('rpLog'); pick('rSc51'); ops.push('CAT'); pop(1); push('rpLog');
      roll('spLog'); pick('sk0'); ops.push(51, 'NUM2BIN', 'CAT'); pick('sk1'); ops.push(51, 'NUM2BIN', 'CAT'); pop(1); push('spLog');
      roll('muLog'); pick('mu'); ops.push(51, 'NUM2BIN', 'CAT'); pop(1); push('muLog');
    }

    // Next layer pHat, qHat, sHat
    for (const n of ['p0', 'q0', 'p1', 'q1', 'p2', 'q2', 'p3', 'q3']) roll(n);
    pick('sk0'); pick('sk1', 1);
    ops.push(GKID.EVAL_EQ2_PQ, 'INVOKE'); pop(8); push('pHat', 'qHat');
    roll('pHat'); roll('qHat'); pick('mu'); ops.push(...mraw, 'ADD', ...canon); pop(2); push('sHat');

    // Update rCur = 51B(sk0) || 51B(sk1) || rSc51
    roll('sk0'); ops.push(51, 'NUM2BIN'); pop(1); push('sk0b');
    roll('sk1'); ops.push(51, 'NUM2BIN'); pop(1); push('sk1b');
    roll('sk0b'); roll('sk1b'); ops.push('CAT'); pop(2); push('skB');
    roll('skB'); roll('rSc51'); ops.push('CAT'); pop(2); push('rCur');
  }

  // 3. Verify proof is fully consumed; assemble HANDOFF_GKR (1,520 B)
  roll('proof'); ops.push('SIZE', 'NIP', 'NOT', 'VERIFY'); pop(1);
  roll('st');
  roll('rCur'); ops.push(GKID.PK51_TO_24_BLOB, 'INVOKE', 'CAT'); pop(2); push('out');
  roll('out'); roll('sHat'); ops.push(...pk24, 'CAT'); pop(2); push('out');
  roll('out'); roll('mu'); ops.push(...pk24, 'CAT'); pop(2); push('out');
  roll('out'); roll('claimsAcc'); ops.push(...pk24, 'CAT'); pop(2); push('out');
  roll('out'); roll('rpLog'); ops.push(GKID.PK51_TO_24_BLOB, 'INVOKE', 'CAT'); pop(2); push('out');
  roll('out'); roll('spLog'); ops.push(GKID.PK51_TO_24_BLOB, 'INVOKE', 'CAT'); pop(2); push('out');
  roll('out'); roll('muLog'); ops.push(GKID.PK51_TO_24_BLOB, 'INVOKE', 'CAT'); pop(2); push('out');

  ops.push('TOALTSTACK'); pop(1);
  const np = Math.floor(frame.length / 2);
  for (let i = 0; i < np; i++) ops.push('2DROP');
  if (frame.length % 2 === 1) ops.push('DROP');
  ops.push('FROMALTSTACK');

  def(GKID.GKR4_ZK_MAIN, ...ops);
  const tail = asm(GKID.GKR4_ZK_MAIN, 'INVOKE');
  return Uint8Array.from([...defs.flatMap((d) => [...d]), ...tail]);
}
