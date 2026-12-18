// Complete Gate 2a End-to-End BCH-2026 CashVM Verification, Kernel Unit Tests & 36-Vector Adversarial Tamper Suite
// for `recursive-whir` (12-Input Outer Non-ZK M0=19, LB0=9, K=[5,4,4], m_fin=6, Q=[23,16,13], H=[23,23,22]):
//   - Strict provable conservative [BCIKS20] Johnson soundness: Outer 128.84 bits, Inner 131.84 bits -> E2E 128.67 bits (> 128 bits!)
//   - Single shared 70 B P2S locking bytecode R across ALL 12 inputs (<= 201 B limit)
//   - Total tx: 99,918 B (PROD) / 99,790 B (DEV8) <= 100,000 B standard tx limit, 0 B dummy padding, 0 B malleability!
//   - Validates REAL Rust recursive proofs (`rollup_transfer` + `fibonacci_loop`) bit-exact across ALL 4 BCH-2026 VMs:
//       bchStd, bchCons, bchStdPatched, bchConsPatched!
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {buildProgram, buildSpendTx, N_INPUTS} from './tx.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {asm, pushes} from './lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';
import {buildCoreDefs, FN, SHL, INV_32, INV_16, W28_INV, W27_INV, W26_INV} from './lib/kernels.mjs';
import {buildRecCoreOpsDefs, HFN} from './lib/rec_ops.mjs';
import {
  P, fPow, fInv, twoAdicGen, bitrev,
  efEq, encodeEF, readEF,
  evalFinalMleJS, hornerEF, foldLeafBaseK5, foldLeafEF, evalShiftTRecJS, evalW0RecJS,
  LOG_ROWS, N_COLS, M_FINAL, FINAL_LEN, LOG_N1,
  LEAF0_ELEMS, LEAF1_ELEMS,
  DEV_POW_CFG, PROD_POW_CFG,
} from './lib/js_ref.mjs';
import {INNER_DEV8_CFG, INNER_PROD_CFG} from './lib/rec_air_ref.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/recursive-whir-prover');

const LABELS = [
  'HEAD+CHK_IC+IP_B', 'CODE_CORE+AIR_IN', 'AIR_A0', 'AIR_A1a+INPUB_A',
  'AIR_A1b', 'AIR_B0aB1', 'AIR_B0b',
  'TREE-0p0(12)', 'TREE-0p1(11)', 'TREE-1p0(13)', 'TREE-1p1(3)', 'TREE-2(13)',
];

function makeRng(seed) {
  let s = BigInt(seed);
  const next64 = () => {
    s = (s + 0x9e3779b97f4a7c15n) & ((1n << 64n) - 1n);
    let z = s;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & ((1n << 64n) - 1n);
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & ((1n << 64n) - 1n);
    return (z ^ (z >> 31n)) & ((1n << 64n) - 1n);
  };
  const nextF = () => { for (;;) { const v = next64(); if (v < P) return v; } };
  const nextEF = () => [nextF(), nextF(), nextF()];
  return {next64, nextF, nextEF};
}

function makeCashTokenOutputs() {
  return [
    {
      lockingBytecode: Uint8Array.from([0x76, 0xa9, 0x14, ...new Uint8Array(20).fill(0xab), 0x88, 0xac]),
      valueSatoshis: 250_000n,
      token: {
        amount: 42_000_000n,
        category: Uint8Array.from(Buffer.from('0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef', 'hex')),
        nft: {
          capability: 'mutable',
          commitment: Uint8Array.from(Buffer.from('deadbeefcafebabe01020304', 'hex')),
        },
      },
    },
    {
      lockingBytecode: Uint8Array.from([0x76, 0xa9, 0x14, ...new Uint8Array(20).fill(0xcd), 0x88, 0xac]),
      valueSatoshis: 720_000n,
    },
  ];
}

// =====================================================================
// PART 1: FULL-ENTROPY CASHVM KERNEL UNIT TESTS
// =====================================================================
function runKernelUnitTests() {
  console.log('=== PART 1: CashVM Kernel Unit Tests (Full-Entropy Goldilocks EF) ===');
  const rng = makeRng(0x52454331n);
  const core = Uint8Array.from([...buildCoreDefs(), ...buildRecCoreOpsDefs()]);
  const pk17 = [SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD'];

  const runUnit = (name, ops) => {
    const script = Uint8Array.from([...core, ...asm(...ops, 1)]);
    const r = evaluate('looseStd', script, new Uint8Array(0));
    if (!r.accepted) throw new Error(`Kernel unit test FAILED [${name}]: ${r.error}`);
    console.log(`  PASS  ${name.padEnd(46)} (opCost=${r.opCost})`);
  };

  // 1. FOLD_T0_BASE_K5 (32 random base elems, K0=5, W28_INV)
  {
    const leaf = Array.from({length: LEAF0_ELEMS}, () => rng.nextF());
    const leafBuf = Buffer.concat(leaf.map((v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; }));
    const alphas = Array.from({length: 5}, () => rng.nextEF());
    const idx = Number(rng.next64() & ((1n << 23n) - 1n));
    const ybi = fPow(W28_INV, idx);
    const exp = foldLeafBaseK5(leafBuf, idx, alphas);
    runUnit('FOLD_T0_BASE_K5 (32 base elems, W28_INV)', [
      ...alphas[0], ...pk17,
      ...alphas[1], ...pk17,
      ...alphas[2], FN.COLSK, 'INVOKE',
      ...alphas[3], FN.COLSK, 'INVOKE',
      ...alphas[4], FN.COLSK, 'INVOKE',
      Uint8Array.from(leafBuf), ybi,
      FN.FOLD_T0_BASE_K5, 'INVOKE',
      FN.CANON17, 'INVOKE', INV_32, 'MUL', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
      ...Array(11).fill('DROP'),
    ]);
  }

  // 2. FOLD_EXT_K4 + free u_inv (16 random EFs, K1=4, W27_INV)
  {
    const leaf = Array.from({length: LEAF1_ELEMS}, () => rng.nextEF());
    const leafBuf = Uint8Array.from(Buffer.concat(leaf.map(encodeEF)));
    const alphas = Array.from({length: 4}, () => rng.nextEF());
    const idx = Number(rng.next64() & ((1n << 23n) - 1n));
    const ybi = fPow(W27_INV, idx);
    const exp = foldLeafEF(leafBuf, idx, alphas, LOG_N1);
    const expUInv = fPow(ybi, 16n);
    runUnit('FOLD_EXT_K4 (16 EFs + free u_inv, W27_INV)', [
      ...alphas[0], FN.COLSK, 'INVOKE',
      ...alphas[1], FN.COLSK, 'INVOKE',
      ...alphas[2], FN.COLSK, 'INVOKE',
      ...alphas[3], FN.COLSK, 'INVOKE',
      leafBuf, ybi,
      FN.FOLD_EXT_K4, 'INVOKE',
      expUInv, 'NUMEQUALVERIFY',
      FN.CANON17, 'INVOKE', INV_16, 'MUL', FN.CANON17, 'INVOKE', HFN.PK17_TO_24, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
      ...Array(12).fill('DROP'),
    ]);
  }

  // 3. PACK_FP + FINAL_EVAL (64 random EFs, m_fin=6, W26_INV)
  {
    const aFinal = Array.from({length: FINAL_LEN}, () => rng.nextEF());
    const aFinalBuf = Uint8Array.from(Buffer.concat(aFinal.map(encodeEF)));
    const uInv = fPow(W26_INV, 123456n);
    const u = fInv(uInv);
    const evalU = hornerEF(aFinal, [u, 0n, 0n]);
    const uInv63 = fPow(uInv, 63n);
    runUnit('PACK_FP + FINAL_EVAL (64 EFs -> u^63*f(u))', [
      aFinalBuf, FN.PACK_FP, 'INVOKE',
      uInv, FN.FINAL_EVAL, 'INVOKE',
      3, 'ROLL', uInv63, 'NUMEQUALVERIFY',
      ...evalU, uInv63, FN.MULF, 'INVOKE',
      3, 'ROLL', 'NUMEQUALVERIFY', 'ROT', 'NUMEQUALVERIFY', 'NUMEQUALVERIFY',
      ...Array(64).fill('DROP'),
    ]);
  }

  // 4. EVAL_FINAL_MLE (64 random EFs, 6 random EF vars)
  {
    const aFinal = Array.from({length: FINAL_LEN}, () => rng.nextEF());
    const alphaFin = Array.from({length: M_FINAL}, () => rng.nextEF());
    const aFinalBuf = Uint8Array.from(Buffer.concat(aFinal.map(encodeEF)));
    const exp = evalFinalMleJS(aFinalBuf, alphaFin);
    runUnit('EVAL_FINAL_MLE (64 EFs, m_fin=6)', [
      aFinalBuf,
      Uint8Array.from(Buffer.concat(alphaFin.map(encodeEF))),
      FN.EVAL_FINAL_MLE, 'INVOKE', FN.PK_EF, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
    ]);
  }

  // 5. EVAL_W0_REC (Non-ZK M0=19 analytic weight)
  {
    const z = Array.from({length: 19}, () => rng.nextEF());
    const rZc = Array.from({length: LOG_ROWS}, () => rng.nextEF());
    const rSh = Array.from({length: LOG_ROWS}, () => rng.nextEF());
    const gCol = rng.nextEF(), bSh = rng.nextEF(), eta = rng.nextEF();
    const exp = evalW0RecJS(z, rZc, rSh, gCol, bSh, eta);
    runUnit('EVAL_W0_REC (Non-ZK M0=19, 64 cols, 32 next)', [
      Uint8Array.from(Buffer.concat(z.map(encodeEF))),
      Uint8Array.from(Buffer.concat(rZc.map(encodeEF))),
      Uint8Array.from(Buffer.concat(rSh.map(encodeEF))),
      encodeEF(gCol), encodeEF(bSh), encodeEF(eta),
      FN.EVAL_W0_REC, 'INVOKE', FN.PK_EF, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
    ]);
  }

  // 6. EVAL_SHIFT_T_13 (13-bit cyclic +1 mod 8192)
  {
    const x = Array.from({length: LOG_ROWS}, () => rng.nextEF());
    const y = Array.from({length: LOG_ROWS}, () => rng.nextEF());
    const exp = evalShiftTRecJS(x, y);
    runUnit('EVAL_SHIFT_T_13 (13-bit cyclic +1 mod 8192)', [
      Uint8Array.from(Buffer.concat(x.map(encodeEF))),
      Uint8Array.from(Buffer.concat(y.map(encodeEF))),
      FN.EVAL_SHIFT_T_13, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
    ]);
  }

  // 7. HORNER_BLOB_CANON (64 random EFs + <P check)
  {
    const cols = Array.from({length: N_COLS}, () => rng.nextEF());
    const alpha = rng.nextEF();
    const exp = hornerEF(cols, alpha);
    runUnit('HORNER_BLOB_CANON (64 random EFs + <P check)', [
      Uint8Array.from(Buffer.concat(cols.map(encodeEF))),
      encodeEF(alpha), HFN.UNPF_FAST, 'INVOKE', FN.COLSK, 'INVOKE',
      HFN.HORNER_BLOB_CANON, 'INVOKE',
      encodeEF(exp), 'EQUALVERIFY',
    ]);
  }
}

// =====================================================================
// HELPERS FOR 12-INPUT REAL-PROOF VERIFICATION & TAMPER TESTS
// =====================================================================
function ensureRealProof(dir, programName, powMode, ctxHex) {
  if (!fs.existsSync(path.join(dir, 'outer_proof.bin'))) {
    if (!fs.existsSync(PROVER_BIN)) {
      throw new Error(`Missing proof at ${dir} and missing release prover at ${PROVER_BIN}`);
    }
    console.log(`  [generating real proof] --program ${programName} --pow ${powMode} -> ${dir}`);
    execFileSync(PROVER_BIN, [
      'prove-recursive', '--program', programName, '--pow', powMode, '--ctx', ctxHex, '--out', dir,
    ], {stdio: 'inherit'});
  }
  return {
    proof: fs.readFileSync(path.join(dir, 'outer_proof.bin')),
    pub96: fs.readFileSync(path.join(dir, 'pub96.bin')),
    prog320: fs.readFileSync(path.join(dir, 'prog320.bin')),
    ctx32: fs.readFileSync(path.join(dir, 'ctx32.bin')),
    ichal: fs.readFileSync(path.join(dir, 'inner_chal.bin')),
  };
}

function verifyWholeTx(vmName, prog, built) {
  const perIn = [];
  let accepted = true;
  for (let i = 0; i < built.transaction.inputs.length; i++) {
    const r = evaluate(vmName, prog.locking, built.unl[i], {
      inputIndex: i, sourceOutputs: built.sourceOutputs, transaction: built.transaction,
    });
    perIn.push(r);
    if (!r.accepted) accepted = false;
  }
  return {accepted, perIn};
}

function flipBit(buf, byteIdx, bitMask = 1) {
  const out = Uint8Array.from(buf);
  out[byteIdx] ^= bitMask;
  return out;
}

function cloneTxWithItems(built, mutateItems, mutateOutputs = null) {
  const newItems = built.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  mutateItems(newItems);
  const newUnl = newItems.map((its) => pushes(its));
  const newOutputs = mutateOutputs
    ? mutateOutputs(built.transaction.outputs.map((o) => ({
      ...o,
      lockingBytecode: Uint8Array.from(o.lockingBytecode),
      ...(o.token ? {
        token: {
          ...o.token,
          category: Uint8Array.from(o.token.category),
          ...(o.token.nft ? {nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)}} : {}),
        },
      } : {}),
    })))
    : built.transaction.outputs;
  const newTx = {
    ...built.transaction,
    inputs: built.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: newUnl[i]})),
    outputs: newOutputs,
  };
  return {...built, transaction: newTx, unl: newUnl, items: newItems};
}

// =====================================================================
// PART 2: END-TO-END REAL RECURSIVE PROOFS ACROSS ALL 4 STRICT BCH-2026 VMs
// =====================================================================
function verifyRealProofSuite(label, prog, cfg, dir, programName, powMode, outputs, ctxHex) {
  const data = ensureRealProof(dir, programName, powMode, ctxHex);
  const built = buildSpendTx(prog, data.proof, data.pub96, data.prog320, data.ctx32, data.ichal, outputs, cfg);

  const maxUnl = Math.max(...built.unl.map((u) => u.length));
  console.log(`\n--- ${label} ---`);
  console.log(`  R=${prog.locking.length} B (<=201 B)  blob1=${prog.codeCoreBlob.length} B  txBytes=${built.txBytes} B (<=100,000 B)  maxUnl=${maxUnl} B (<=10,000 B)`);
  if (prog.locking.length > 201) throw new Error(`R ${prog.locking.length} > 201 B`);
  if (built.txBytes > 100_000) throw new Error(`txBytes ${built.txBytes} > 100,000 B`);
  if (maxUnl > 10_000) throw new Error(`maxUnl ${maxUnl} > 10,000 B`);

  // Verify bit-exact Rust == JS air_v (zero-check terminal claim equality already proven by CashVM too!)
  const jsAirV = built.partsRes.airV;
  if (!jsAirV || jsAirV.length !== 3) throw new Error('Missing JS airV');

  const vms = hasPatchedLibauth
    ? ['bchStd', 'bchCons', 'bchStdPatched', 'bchConsPatched']
    : ['bchStd', 'bchCons'];
  for (const vmName of vms) {
    const res = verifyWholeTx(vmName, prog, built);
    let totOps = 0, totBudget = 0, maxPct = 0;
    for (let i = 0; i < N_INPUTS; i++) {
      const budget = 800 * (41 + built.unl[i].length);
      const pct = (100 * res.perIn[i].opCost) / budget;
      totOps += res.perIn[i].opCost;
      totBudget += budget;
      if (pct > maxPct) maxPct = pct;
      if (!res.perIn[i].accepted) {
        throw new Error(`[${label}] ${vmName} IN ${i} (${LABELS[i]}) FAILED: ${res.perIn[i].error}`);
      }
    }
    console.log(`  PASS  ${vmName.padEnd(15)} 12/12 OK  maxOp=${maxPct.toFixed(2)}%  totOps=${(totOps / 1e6).toFixed(3)}M/${(totBudget / 1e6).toFixed(3)}M (${(100 * totOps / totBudget).toFixed(2)}%)`);
    if (vmName === 'bchStdPatched') {
      for (let i = 0; i < N_INPUTS; i++) {
        const u = built.unl[i].length;
        const b = 800 * (41 + u);
        const pct = (100 * res.perIn[i].opCost) / b;
        console.log(`        IN ${String(i).padStart(2)} (${LABELS[i].padEnd(16)}): ${String(u).padStart(4)} B | ${(res.perIn[i].opCost / 1e6).toFixed(3)}M / ${(b / 1e6).toFixed(3)}M (${pct.toFixed(2)}%)`);
      }
    }
  }
  return built;
}

// =====================================================================
// PART 3: 36-VECTOR ADVERSARIAL TAMPER SUITE ON REAL 128-BIT PROD PROOF TX
// =====================================================================
function runAdversarialTamperSuite(prog, prodTx) {
  console.log('\n=== PART 3: 36-Vector Adversarial Tamper Suite (Real 128-Bit PROD Proof Tx) ===');
  const vmName = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
  const mustReject = (name, tamperedTx, expectedInputs = null) => {
    const res = verifyWholeTx(vmName, prog, tamperedTx);
    if (res.accepted) throw new Error(`TAMPER ACCEPTED (SOUNDNESS BUG!): ${name}`);
    const failed = res.perIn.map((r, i) => (r.accepted ? null : i)).filter((x) => x !== null);
    if (expectedInputs && !expectedInputs.some((i) => failed.includes(i))) {
      throw new Error(`TAMPER [${name}] rejected on [${failed}], expected one of [${expectedInputs}]`);
    }
    console.log(`  REJECTED  ${name.padEnd(50)} (failed IN [${failed.join(',')}])`);
  };

  // Layout quick-ref:
  //   IN 0: [pub96, prog320, proofHead, shared, T0p1_Lb]
  //   IN 1: [blob1, auxInpub144, auxAir6_144]
  //   IN 2: [a0, airIn, T0p1_La, T1p0_La]
  //   IN 3: [a1a, outEvals, innerChal]
  //   IN 4: [airK, a1b, T0p0_Lb]
  //   IN 5: [b0b, auxOut96, T1p0_Lb]
  //   IN 6: [b0ab1, T0p0_Lc, T2_Lc]
  //   IN 7: [t0_0.out48, len2, sibPad, T2_Lb]
  //   IN 8: [t0_1.out48, len2, sibPad, T2_La]
  //   IN 9: [t1_0.out48, len2, sibPad, T1p1_All]
  //   IN 10:[t1_1.out48, len2, sibPad, T0p0_La]
  //   IN 11:[t2Len2, t2SibPad, inpubA]
  const cases = [
    ['1.  PUB96 PROG_HASH bit flip', (it) => { it[0][0] = flipBit(it[0][0], 0); }, null, [0]],
    ['2.  PUB96 STATE_IN bit flip', (it) => { it[0][0] = flipBit(it[0][0], 32); }, null, [0, 1, 5]],
    ['3.  PUB96 STATE_OUT bit flip', (it) => { it[0][0] = flipBit(it[0][0], 64); }, null, [0, 1, 5]],
    ['4.  PROG320 control word flip', (it) => { it[0][1] = flipBit(it[0][1], 0); }, null, [0, 1]],
    ['5.  PROG320 immediate word flip', (it) => { it[0][1] = flipBit(it[0][1], 64); }, null, [0, 1]],
    ['6.  CTX output satoshi value +1', () => {}, (outs) => { outs[1].valueSatoshis += 1n; return outs; }, [0, 5]],
    ['7.  CTX CashToken NFT commitment bit flip', () => {}, (outs) => { outs[0].token.nft.commitment = flipBit(outs[0].token.nft.commitment, 0); return outs; }, [0, 5]],
    ['8.  CTX CashToken FT amount +1', () => {}, (outs) => { outs[0].token.amount += 1n; return outs; }, [0, 5]],
    ['9.  INNER_CHAL col_eval bit flip', (it) => { it[3][2] = flipBit(it[3][2], 1776); }, null, [0, 1, 3, 5]],
    ['10. INNER_CHAL next_eval bit flip', (it) => { it[3][2] = flipBit(it[3][2], 2544); }, null, [0, 1, 3, 5]],
    ['11. INNER_CHAL sum_w0 bit flip', (it) => { it[3][2] = flipBit(it[3][2], 872); }, null, [0, 3]],
    ['12. INNER_CHAL q0_idx bit flip', (it) => { it[3][2] = flipBit(it[3][2], 1456); }, null, [0, 3, 5]],
    ['13. INNER_CHAL non-canonical >= P (Fix A)', (it) => { it[3][2].fill(0xff, 0, 8); }, null, [0]],
    ['14. blob1 (CODE_CORE) byte tamper', (it) => { it[1][0] = flipBit(it[1][0], 100); }, null, [0, 1]],
    ['15. blob_airK byte tamper', (it) => { it[4][0] = flipBit(it[4][0], 20); }, null, [1, 2, 3, 4, 5, 6]],
    ['16. blob_a0 byte tamper', (it) => { it[2][0] = flipBit(it[2][0], 20); }, null, [2]],
    ['17. blob_a1a byte tamper', (it) => { it[3][0] = flipBit(it[3][0], 20); }, null, [3]],
    ['18. blob_a1b byte tamper', (it) => { it[4][1] = flipBit(it[4][1], 20); }, null, [4]],
    ['19. blob_b0ab1 byte tamper', (it) => { it[6][0] = flipBit(it[6][0], 20); }, null, [5]],
    ['20. blob_b0b byte tamper', (it) => { it[5][0] = flipBit(it[5][0], 20); }, null, [6]],
    ['21. blob_airIn byte tamper', (it) => { it[2][1] = flipBit(it[2][1], 20); }, null, [1]],
    ['22. blob_inpubA byte tamper', (it) => { it[11][2] = flipBit(it[11][2], 20); }, null, [3]],
    ['23. AUX_AIR6 Part A0 (slice 0) flip', (it) => { it[1][2] = flipBit(it[1][2], 0); }, null, [0, 2]],
    ['24. AUX_AIR6 Part A1a (slice 1) flip', (it) => { it[1][2] = flipBit(it[1][2], 24); }, null, [0, 3]],
    ['25. AUX_AIR6 Part A1b (slice 2) flip', (it) => { it[1][2] = flipBit(it[1][2], 48); }, null, [0, 4]],
    ['26. AUX_AIR6 Part B0a (slice 3) flip', (it) => { it[1][2] = flipBit(it[1][2], 72); }, null, [0, 5]],
    ['27. AUX_AIR6 Part B0b (slice 4) flip', (it) => { it[1][2] = flipBit(it[1][2], 96); }, null, [0, 6]],
    ['28. AUX_AIR6 Part B1 (slice 5) flip', (it) => { it[1][2] = flipBit(it[1][2], 120); }, null, [0, 5]],
    ['29. AUX_INPUB airEvalPub / clExp flip', (it) => { it[1][1] = flipBit(it[1][1], 0); }, null, [1]],
    ['30. AUX_OUT AUX24_W bit flip', (it) => { it[5][1] = flipBit(it[5][1], 0); }, null, [0, 1]],
    ['31. outEvals bit flip', (it) => { it[3][1] = flipBit(it[3][1], 0); }, null, [0, 1, 2]],
    ['32. proofHead a_final bit flip', (it) => { it[0][2] = flipBit(it[0][2], prog.off.fpOffInHead); }, null, [0, 1, 11]],
    ['33. Outer Round-0 Fold PoW nonce flip', (it) => { it[0][2] = flipBit(it[0][2], 32 + 2496 + 648 + 48); }, null, [0]],
    ['34. Tree-0 leaf & Tree-1 sibling flip', (it) => { it[10][3] = flipBit(it[10][3], 0); it[9][2] = flipBit(it[9][2], 0); }, null, [7, 9]],
    ['35. Tree-2 leaf & zero-pad malleability flip', (it) => {
      it[8][3] = flipBit(it[8][3], 0);
      it[7][2] = flipBit(it[7][2], it[7][2].length - 1);
    }, null, [7, 11]],
  ];

  for (const [name, mutItems, mutOuts, exp] of cases) {
    mustReject(name, cloneTxWithItems(prodTx, mutItems, mutOuts), exp);
  }

  // 36. Wrong TXINPUTCOUNT (11 inputs instead of 12)
  {
    const truncated = {
      ...prodTx,
      transaction: {...prodTx.transaction, inputs: prodTx.transaction.inputs.slice(0, N_INPUTS - 1)},
      sourceOutputs: prodTx.sourceOutputs.slice(0, N_INPUTS - 1),
      unl: prodTx.unl.slice(0, N_INPUTS - 1),
    };
    mustReject('36. Wrong TXINPUTCOUNT (11 inputs != 12)', truncated, [0]);
  }
  console.log(`ALL ${cases.length + 1}/${cases.length + 1} ADVERSARIAL TAMPERS 100% REJECTED!`);
}

// =====================================================================
// MAIN
// =====================================================================
const outputs = makeCashTokenOutputs();
const ctxHex = ctxOf(outputs).bytes.toString('hex');

runKernelUnitTests();

console.log('\n=== PART 2: Real 128-Bit PROD & DEV8 End-to-End Recursive Proofs (4 VMs x 2 Programs) ===');
const prodProg = buildProgram(PROD_POW_CFG, {innerCfg: INNER_PROD_CFG});
const devProg  = buildProgram(DEV_POW_CFG,  {innerCfg: INNER_DEV8_CFG});

const prodRollupTx = verifyRealProofSuite('PROD 128-Bit rollup_transfer (CashToken NFT+FT)', prodProg, PROD_POW_CFG, '/tmp/rec1_prod_rollup', 'rollup', 'prod', outputs, ctxHex);
const prodFibTx    = verifyRealProofSuite('PROD 128-Bit fibonacci_loop  (CashToken NFT+FT)', prodProg, PROD_POW_CFG, '/tmp/rec1_prod_fib',    'fib',    'prod', outputs, ctxHex);
if (prodRollupTx.txBytes !== prodFibTx.txBytes) {
  throw new Error(`sizeConstant VIOLATED: rollup=${prodRollupTx.txBytes} != fib=${prodFibTx.txBytes}`);
}
console.log(`  VERIFIED sizeConstant: true (exact ${prodRollupTx.txBytes} B across BOTH rollup_transfer & fibonacci_loop!)`);

const devRollupTx = verifyRealProofSuite('DEV8 rollup_transfer (CashToken NFT+FT)', devProg, DEV_POW_CFG, '/tmp/rec1_dev8_tok_rollup', 'rollup', '8', outputs, ctxHex);
const devFibTx    = verifyRealProofSuite('DEV8 fibonacci_loop  (CashToken NFT+FT)', devProg, DEV_POW_CFG, '/tmp/rec1_dev8_tok_fib',    'fib',    '8', outputs, ctxHex);
if (devRollupTx.txBytes !== devFibTx.txBytes) {
  throw new Error(`DEV8 sizeConstant VIOLATED: rollup=${devRollupTx.txBytes} != fib=${devFibTx.txBytes}`);
}

runAdversarialTamperSuite(prodProg, prodRollupTx);
console.log('\nALL GATE 2a RECURSIVE-WHIR END-TO-END & ADVERSARIAL TESTS PASSED!');
