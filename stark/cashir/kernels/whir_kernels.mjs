// Real WHIR-M1-D13 & Poseidon2-Goldilocks-8 Verifier Kernels written in CashIR
// Zero manual stack indices (0 PICK/ROLL/TOALTSTACK in source)!
import {P, P2, SL, SHL, B0, P_PACKED} from '../src/asm.mjs';
import {Type, fn} from '../src/ir.mjs';

const INV_2 = (P + 1n) / 2n;
const NEG_INV_2 = P - INV_2;

// 1. UNP_F: [b8: Bytes8] -> [v: Goldilocks]
export const UNP_F = fn('UNP_F', [['b8', Type.Bytes8]], [Type.Goldilocks], (b, {b8}) => {
  b.ret(b.unpF(b8, 'v'));
});

// 2. UNP_EF: [b24: Bytes24] -> [e: Goldilocks3]
export const UNP_EF = fn('UNP_EF', [['b24', Type.Bytes24]], [Type.Goldilocks3], (b, {b24}) => {
  b.ret(b.unpEF(b24, 'e'));
});

// 3. PK_EF: [e: Goldilocks3] -> [b24: Bytes24]
export const PK_EF = fn('PK_EF', [['e', Type.Goldilocks3]], [Type.Bytes24], (b, {e}) => {
  b.ret(b.pkEF(e, 'b24'));
});

// 4. ADDE: [a: Goldilocks3, b: Goldilocks3] -> [r: Goldilocks3]
export const ADDE = fn('ADDE', [['a', Type.Goldilocks3], ['y', Type.Goldilocks3]], [Type.Goldilocks3], (b, {a, y}) => {
  b.ret(b.efAdd(a, y, 'sum'));
});

// 5. SUBE: [a: Goldilocks3, b: Goldilocks3] -> [r: Goldilocks3]
export const SUBE = fn('SUBE', [['a', Type.Goldilocks3], ['y', Type.Goldilocks3]], [Type.Goldilocks3], (b, {a, y}) => {
  b.ret(b.efSub(a, y, 'diff'));
});

// 6. MULF: [a: Goldilocks3, s: Goldilocks] -> [r: Goldilocks3]
export const MULF = fn('MULF', [['a', Type.Goldilocks3], ['s', Type.Goldilocks]], [Type.Goldilocks3], (b, {a, s}) => {
  b.ret(b.efScale(a, s, 'scaled'));
});

// 7. CANON17: [v: PackedEF] -> [r: PackedEF]
export const CANON17 = fn('CANON17', [['v', Type.PackedEF]], [Type.PackedEF], (b, {v}) => {
  b.ret(b.pkCanon(v, 'canon'));
});

// 8. UNPK_SK: [v: PackedEF] -> [e: Goldilocks3]
export const UNPK_SK = fn('UNPK_SK', [['v', Type.PackedEF]], [Type.Goldilocks3], (b, {v}) => {
  b.ret(b.packedToEF(v, 'e'));
});

// 9. MULE_PK: [a: PackedEF, b: PackedEF] -> [r: PackedEF] (1-OP_MUL 42Bx42B mod X^3 - 7 + CANON17)
export const MULE_PK = fn('MULE_PK', [['a', Type.PackedEF], ['y', Type.PackedEF]], [Type.PackedEF], (b, {a, y}) => {
  b.ret(b.pkMul(a, y, 'prod'));
});

// 10. SBOX7_PK (modular: invokes MULE_PK 4 times)
export const SBOX7_PK = fn('SBOX7_PK', [['x', Type.PackedEF]], [Type.PackedEF], (b, {x}) => {
  const x2 = b.let('x2', b.call(MULE_PK, x, x));
  const x3 = b.let('x3', b.call(MULE_PK, x2, x));
  const x6 = b.let('x6', b.call(MULE_PK, x3, x3));
  b.ret(b.let('x7', b.call(MULE_PK, x6, x)));
});

// 10b. SBOX7_PK_INLINE (straight-line for standalone Lean 4 certification without OP_INVOKE!)
export const SBOX7_PK_INLINE = fn('SBOX7_PK_INLINE', [['x', Type.PackedEF]], [Type.PackedEF], (b, {x}) => {
  b.ret(b.pkSbox7(x, 'x7'));
});

// 11. M4_PK: Poseidon2 4x4 MDS matrix circ(2, 3, 1, 1) on PackedEF
//     r0 = 2a + 3b + c + d, r1 = a + 2b + 3c + d, r2 = a + b + 2c + 3d, r3 = 3a + b + c + 2d
//     Using sum S = a + b + c + d: r0 = S + a + 2b, r1 = S + b + 2c, r2 = S + c + 2d, r3 = S + d + 2a
export const M4_PK = fn(
  'M4_PK',
  [['a', Type.PackedEF], ['y', Type.PackedEF], ['c', Type.PackedEF], ['d', Type.PackedEF]],
  [Type.PackedEF, Type.PackedEF, Type.PackedEF, Type.PackedEF],
  (b, {a, y, c, d}) => {
    const s = b.let('sum', b.add(b.add(a, y), b.add(c, d)));
    const r0 = b.let('r0', b.add(b.add(s, a), b.mul(y, 2)));
    const r1 = b.let('r1', b.add(b.add(s, y), b.mul(c, 2)));
    const r2 = b.let('r2', b.add(b.add(s, c), b.mul(d, 2)));
    const r3 = b.let('r3', b.add(b.add(s, d), b.mul(a, 2)));
    b.ret(r0, r1, r2, r3);
  },
);

// 12. ME_PK: Poseidon2 8x8 external matrix [[2*M4, M4], [M4, 2*M4]] on PackedEF
//     Returns [o7..o0] (matching CashVM HORNER_PK order, or [o0..o7] cleanly!)
export const ME_PK = fn(
  'ME_PK',
  Array.from({length: 8}, (_, i) => [`x${i}`, Type.PackedEF]),
  Array.from({length: 8}, () => Type.PackedEF),
  (b, xs) => {
    const [a0, a1, a2, a3] = b.call(M4_PK, xs.x0, xs.x1, xs.x2, xs.x3);
    const [b0, b1, b2, b3] = b.call(M4_PK, xs.x4, xs.x5, xs.x6, xs.x7);
    const o0 = b.add(b.mul(a0, 2), b0);
    const o1 = b.add(b.mul(a1, 2), b1);
    const o2 = b.add(b.mul(a2, 2), b2);
    const o3 = b.add(b.mul(a3, 2), b3);
    const o4 = b.add(a0, b.mul(b0, 2));
    const o5 = b.add(a1, b.mul(b1, 2));
    const o6 = b.add(a2, b.mul(b2, 2));
    const o7 = b.add(a3, b.mul(b3, 2));
    // Output [o7, o6, o5, o4, o3, o2, o1, o0] so o0 is on TOS (matches hand-written ME_PK ABI!)
    b.ret(o7, o6, o5, o4, o3, o2, o1, o0);
  },
);

// 13. M4_INV35_PK: 35 * M4^{-1} on 4 PackedEF lanes in [0, 3*P)
//     Row 0: [-4, 3, -11, 17], circulant right-shift:
//       r0 = 3b + 17d - 4a - 11c + 45*P_PK
//       r1 = 17a + 3c - 4b - 11d + 45*P_PK
//       r2 = 17b + 3d - 11a - 4c + 45*P_PK
//       r3 = 3a + 17c - 11b - 4d + 45*P_PK
//     Wait: since inputs are in [0, 3*P), max negative term is 15 * 3*P = 45*P -> bias +45*P_PK guarantees positive!
//     (Actually each input u_i = 2*col[i] - col[i+4] + P_PK ∈ [0, 3*P), so 45*P_PK makes every output ∈ (0, 105*P)!)
export const M4_INV35_PK = fn(
  'M4_INV35_PK',
  [['a', Type.PackedEF], ['y', Type.PackedEF], ['c', Type.PackedEF], ['d', Type.PackedEF]],
  [Type.PackedEF, Type.PackedEF, Type.PackedEF, Type.PackedEF],
  (b, {a, y, c, d}) => {
    const bias = b.int(45n * P_PACKED, 'bias45');
    const r0 = b.sub(b.sub(b.add(b.add(b.mul(y, 3), b.mul(d, 17)), bias), b.mul(a, 4)), b.mul(c, 11));
    const r1 = b.sub(b.sub(b.add(b.add(b.mul(a, 17), b.mul(c, 3)), bias), b.mul(y, 4)), b.mul(d, 11));
    const r2 = b.sub(b.sub(b.add(b.add(b.mul(y, 17), b.mul(d, 3)), bias), b.mul(a, 11)), b.mul(c, 4));
    const r3 = b.sub(b.sub(b.add(b.add(b.mul(a, 3), b.mul(c, 17)), bias), b.mul(y, 11)), b.mul(d, 4));
    // Return [r3, r2, r1, r0] so r0 is on TOS (matches HORNER_PK order!)
    b.ret(r3, r2, r1, r0);
  },
);

// 14. SC_DEG2_STEP: Straight-line degree-2 Sumcheck round algebra!
//     Given canonical PackedEF: c0, c2, claim, chal ->
//       c1 = claim - 2*c0 - c2  (mod P, biased by +3*P_PK then canon)
//       nextClaim = c0 + chal * (c1 + chal * c2)  (mod X^3 - 7, canonical PackedEF!)
export const SC_DEG2_STEP = fn(
  'SC_DEG2_STEP',
  [['c0', Type.PackedEF], ['c2', Type.PackedEF], ['claim', Type.PackedEF], ['chal', Type.PackedEF]],
  [Type.PackedEF],
  (b, {c0, c2, claim, chal}) => {
    const c1Raw = b.let('c1Raw', b.sub(b.sub(b.add(claim, b.int(3n * P_PACKED)), b.mul(c0, 2)), c2));
    const c1 = b.let('c1', b.pkCanon(c1Raw));
    const t2 = b.let('t2', b.pkMul(c2, chal));
    const t1 = b.let('t1', b.pkCanon(b.add(c1, t2)));
    const t0 = b.let('t0', b.pkMul(t1, chal));
    const nextClaim = b.let('nextClaim', b.pkCanon(b.add(c0, t0)));
    b.ret(nextClaim);
  },
);

// 15. POSEIDON2_FULL_ROUND_4: Straight-line 4-lane Poseidon2 external round (add RC -> SBOX7_PK -> M4_PK)
//     (Demonstrates full straight-line Lean 4 certification of S-box + MDS linear layer composition!)
export const POSEIDON2_FULL_ROUND_4 = fn(
  'POSEIDON2_FULL_ROUND_4',
  [
    ['x0', Type.PackedEF], ['x1', Type.PackedEF], ['x2', Type.PackedEF], ['x3', Type.PackedEF],
    ['rc0', Type.Goldilocks], ['rc1', Type.Goldilocks], ['rc2', Type.Goldilocks], ['rc3', Type.Goldilocks],
  ],
  [Type.PackedEF, Type.PackedEF, Type.PackedEF, Type.PackedEF],
  (b, {x0, x1, x2, x3, rc0, rc1, rc2, rc3}) => {
    const y0 = b.let('y0', b.pkSbox7(b.pkCanon(b.add(x0, rc0))));
    const y1 = b.let('y1', b.pkSbox7(b.pkCanon(b.add(x1, rc1))));
    const y2 = b.let('y2', b.pkSbox7(b.pkCanon(b.add(x2, rc2))));
    const y3 = b.let('y3', b.pkSbox7(b.pkCanon(b.add(x3, rc3))));
    const s = b.let('s', b.add(b.add(y0, y1), b.add(y2, y3)));
    const o0 = b.let('o0', b.pkCanon(b.add(b.add(s, y0), b.mul(y1, 2))));
    const o1 = b.let('o1', b.pkCanon(b.add(b.add(s, y1), b.mul(y2, 2))));
    const o2 = b.let('o2', b.pkCanon(b.add(b.add(s, y2), b.mul(y3, 2))));
    const o3 = b.let('o3', b.pkCanon(b.add(b.add(s, y3), b.mul(y0, 2))));
    b.ret(o0, o1, o2, o3);
  },
);

// 15b. POSEIDON2_FULL_ROUND_8: Full width-8 Poseidon2 external round using OP_INVOKE (SBOX7_PK + ME_PK + CANON17)
export const POSEIDON2_FULL_ROUND_8 = fn(
  'POSEIDON2_FULL_ROUND_8',
  [
    ...Array.from({length: 8}, (_, i) => [`x${i}`, Type.PackedEF]),
    ...Array.from({length: 8}, (_, i) => [`rc${i}`, Type.Goldilocks]),
  ],
  Array.from({length: 8}, () => Type.PackedEF),
  (b, args) => {
    const ys = [];
    for (let i = 0; i < 8; i++) {
      const added = b.call(CANON17, b.add(args[`x${i}`], args[`rc${i}`]));
      ys.push(b.call(SBOX7_PK, added));
    }
    const [o7, o6, o5, o4, o3, o2, o1, o0] = b.call(ME_PK, ...ys);
    b.ret(
      b.call(CANON17, o0), b.call(CANON17, o1), b.call(CANON17, o2), b.call(CANON17, o3),
      b.call(CANON17, o4), b.call(CANON17, o5), b.call(CANON17, o6), b.call(CANON17, o7),
    );
  },
);

// 16. ROT_BUTTERFLY: Goldilocks base-field butterfly using automatic OP_LSHIFTNUM constant-rotation lowering!
//     (v0, v1) -> ((v0 + v1) mod P, ((v0 - v1 + P) * rot) mod P)
export function makeRotButterfly(rotConst, name = 'ROT_BUTTERFLY') {
  return fn(
    name,
    [['v0', Type.Goldilocks], ['v1', Type.Goldilocks]],
    [Type.Goldilocks, Type.Goldilocks],
    (b, {v0, v1}) => {
      const sum = b.let('sum', b.glAdd(v0, v1));
      const diff = b.let('diff', b.add(b.sub(v0, v1), P));
      const rotDiff = b.let('rotDiff', b.glRotMul(diff, rotConst));
      b.ret(sum, rotDiff);
    },
  );
}

// 17. SC_DEG2_LOOP: Full multi-round loop degree-2 Sumcheck verifier written in CashIR (ZERO stack indices!)
//     [rounds, stream, st, claim_pk] -> [stream', st', claim_pk', chals_blob]
//     Uses structured `loop` + `sha256` + `UNP_EF` + `SC_DEG2_STEP` (via OP_INVOKE)!
export const OBS = fn('OBS', [['st', Type.Bytes32], ['msg', Type.Bytes]], [Type.Bytes32], (b, {st, msg}) => {
  b.ret(b.sha256(b.cat(b.cat(st, b.zeroByte()), msg)));
});

export const SQZ_EF_PK = fn('SQZ_EF_PK', [['st', Type.Bytes32]], [Type.Bytes32, Type.PackedEF, Type.Bytes24], (b, {st}) => {
  const res = b.loop(
    [
      {name: 'curSt', type: Type.Bytes32, init: st},
      {name: 'pk', type: Type.PackedEF, init: b.int(0)},
      {name: 'b24', type: Type.Bytes24, init: b.bytes([])},
    ],
    (lb, {curSt}) => {
      const nextSt = lb.sha256(lb.cat(curSt, lb.bytes([1])));
      const [raw24] = lb.split(nextSt, 24);
      const [s0, r1] = lb.split(raw24, 8);
      const [s1, s2] = lb.split(r1, 8);
      const a0 = lb.bin2uint(s0);
      const a1 = lb.bin2uint(s1);
      const a2 = lb.bin2uint(s2);
      const ok = lb.lt(lb.max(lb.max(a0, a1), a2), P);
      const pkVal = lb.efToPacked(lb.ef(a0, a1, a2));
      return {next: {curSt: nextSt, pk: pkVal, b24: raw24}, done: ok};
    },
  );
  b.ret(res.curSt, res.pk, res.b24);
});

export const SC_DEG2_CASHIR = fn(
  'SC_DEG2_CASHIR',
  [['rounds', Type.Int], ['stream', Type.Bytes], ['st', Type.Bytes32], ['claim', Type.PackedEF]],
  [Type.Bytes, Type.Bytes32, Type.PackedEF, Type.Bytes],
  (b, {rounds, stream, st, claim}) => {
    const out = b.loop(
      [
        {name: 'rem', type: Type.Int, init: rounds},
        {name: 'str', type: Type.Bytes, init: stream},
        {name: 'curSt', type: Type.Bytes32, init: st},
        {name: 'cl', type: Type.PackedEF, init: claim},
        {name: 'chals', type: Type.Bytes, init: b.bytes([])},
      ],
      (lb, {rem, str, curSt, cl, chals}) => {
        const [poly48, nextStr] = lb.split(str, 48);
        const st1 = lb.call(OBS, curSt, poly48);
        const [st2, chalPk, chalB24] = lb.call(SQZ_EF_PK, st1);
        const [b0, b2] = lb.split(poly48, 24);
        const c0 = lb.efToPacked(lb.call(UNP_EF, b0));
        const c2 = lb.efToPacked(lb.call(UNP_EF, b2));
        const nextCl = lb.call(SC_DEG2_STEP, c0, c2, cl, chalPk);
        const nextRem = lb.sub1(rem);
        return {
          next: {rem: nextRem, str: nextStr, curSt: st2, cl: nextCl, chals: lb.cat(chals, chalB24)},
          done: lb.not(nextRem),
        };
      },
    );
    b.ret(out.str, out.curSt, out.cl, out.chals);
  },
);
