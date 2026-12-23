// End-to-End Universal MiniVM-v3 (4-input) BCH-2026 CashVM Test Suite:
//   1) Unit-tests every CashVM kernel (POW5, FOLD_T0_BASE_K6, EVAL_SHIFT_T, EVAL_MINIVM_AIR, EVAL_W0)
//   2) Compiles ONE single universal 4-input CashVM verifier (R.hex + blob1.hex, ZERO hardcoded program constants!)
//   3) Proves & verifies rollup_transfer, fibonacci_loop and shr2_edges
//      with the EXACT SAME R.hex + blob1.hex across ALL BCH-2026 VMs (bchStd, bchCons, patched)
//   4) Verifies mathematical worst-case odd sibling counts (142 sibs for 9q, 128 sibs for 8q) op-cost < 100%!
//   5) Runs on-chain tamper rejection suite (PROG_HASH, PROG_BYTES, STATE_IN, STATE_OUT, CTX, proof bytes, cross-program)
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {asm, pushes} from './lib/asm.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {buildCoreDefs, FN, SHL, INV_64, W25_INV} from './lib/kernels.mjs';
import {buildHeadDefs} from './lib/head_ops.mjs';
import {
  P, u64le, u32le, encodeEF, fPow, sha256,
  foldLeafBaseK6, evalMinivmAirJS, evalShiftTJS, evalW0MinivmJS, TREE0_H,
} from './lib/js_ref.mjs';
import {buildProgram, buildSpendTx, PAD_TARGETS, N_INPUTS} from './tx.mjs';
import {evaluate, evaluateTx, verifyTx, hasPatchedLibauth} from './lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = process.env.MINIVM_PROVER_BIN || '/tmp/minivm-v3-prover';
const OUT_DIR = process.env.MINIVM_TEST_OUT || '/tmp/minivm-v3-test-out';
fs.mkdirSync(OUT_DIR, {recursive: true});

let powArg = '8';
for (let i = 2; i < process.argv.length; i++) {
  if (process.argv[i] === '--pow' && i + 1 < process.argv.length) {
    powArg = process.argv[++i];
  }
}
const cfg = powArg === 'prod' ? {foldPow: 27, queryPow: 28} : {foldPow: Number(powArg), queryPow: Number(powArg)};

const coreDefs = buildCoreDefs();
const headDefs = buildHeadDefs();
const allDefs = Uint8Array.from([...coreDefs, ...headDefs]);
console.log(`Raw defs: core=${coreDefs.length} B, head=${headDefs.length} B, total=${allDefs.length} B (patchedLibauth=${hasPatchedLibauth}, pow=${JSON.stringify(cfg)})`);

function runKernel(label, unlockOps, checkOps) {
  const lock = Uint8Array.from([...allDefs, ...asm(...checkOps)]);
  const unl = asm(...unlockOps);
  const vm = hasPatchedLibauth ? 'looseStdPatched' : 'looseStd';
  const r = evaluate(vm, lock, unl);
  if (!r.accepted) {
    console.error(`[FAIL] ${label}:`, r);
    process.exit(1);
  }
  console.log(`  [PASS] ${label.padEnd(26)} opCost=${r.opCost.toLocaleString().padStart(10)} iters=${r.iters}`);
  return r;
}

const rngEF = (seed) => [
  (BigInt(seed) * 6364136223846793005n + 1442695040888963407n) % P,
  (BigInt(seed + 1) * 2862933555777941757n + 3037000493n) % P,
  (BigInt(seed + 2) * 3935559000370003845n + 2691343689449507681n) % P,
];

// 1. POW5
{
  const idx = 524287;
  const exp = fPow(W25_INV, idx);
  runKernel('POW5(19-bit max)',
    [W25_INV, 5, idx],
    ['TOALTSTACK', FN.MK_POW, 'INVOKE', 'FROMALTSTACK', FN.POW5, 'INVOKE', exp, 'NUMEQUALVERIFY', '2DROP', '2DROP', 'DROP', 1],
  );
}

// 2. FOLD_T0_BASE_K6 (negated-butterfly QUAD_STEP + CashIR MULE_PK/CANON17)
{
  const leaf = Buffer.concat(Array.from({length: 64}, (_, i) => u64le((BigInt(i + 7) * 999999999989n) % P)));
  const alphas0 = Array.from({length: 6}, (_, i) => rngEF(100 + 10 * i));
  const aBlob = Buffer.concat(alphas0.map(encodeEF));
  const idx = 314159;
  const exp = foldLeafBaseK6(leaf, idx, alphas0);
  const ybi = fPow(W25_INV, idx);
  const expU = fPow(ybi, 64);
  const expB = encodeEF(exp);
  runKernel('FOLD_T0_BASE_K6(neg-bf)',
    [aBlob, leaf, ybi],
    [
      'TOALTSTACK', 'TOALTSTACK',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
      24, 'SPLIT', 'SWAP', FN.UNP_EF, 'INVOKE',
      SHL, 'LSHIFTNUM', 'ADD', SHL, 'LSHIFTNUM', 'ADD', 'SWAP',
      'BEGIN', 24, 'SPLIT', 'TOALTSTACK', FN.UNP_EF, 'INVOKE', FN.COLSK, 'INVOKE', 'FROMALTSTACK', 'SIZE', 'NOT', 'UNTIL', 'DROP',
      'FROMALTSTACK', 'FROMALTSTACK',
      FN.FOLD_T0_BASE_K6, 'INVOKE',
      expU, 'NUMEQUALVERIFY',
      FN.UNPK_SK, 'INVOKE', INV_64, FN.MULF, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY',
      '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', '2DROP', 1,
    ],
  );
}

// Kernels 3-5 run on random inputs and on the extreme lanes 0 and p-1 (lane bounds of the packed sums).
const sameEF = (v) => () => [v, v, v];
for (const [tag, ef] of [['random', rngEF], ['all p-1', sameEF(P - 1n)], ['all 0', sameEF(0n)]]) {
  // 3. EVAL_SHIFT_T (64+64 cyclic)
  {
    const x = Array.from({length: 7}, (_, i) => ef(200 + 7 * i));
    const y = Array.from({length: 7}, (_, i) => ef(300 + 7 * i));
    const expB = encodeEF(evalShiftTJS(x, y));
    runKernel(`EVAL_SHIFT_T ${tag}`,
      [Buffer.concat(x.map(encodeEF)), Buffer.concat(y.map(encodeEF))],
      [FN.EVAL_SHIFT_T, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
    );
  }

  // 4. EVAL_MINIVM_AIR (optimized packed ACC_STEP + factored gates!)
  {
    const r = Array.from({length: 7}, (_, i) => ef(400 + 7 * i));
    const col = Array.from({length: 54}, (_, i) => ef(500 + 7 * i));
    const next = Array.from({length: 11}, (_, i) => ef(800 + 7 * i));
    const ctlBuf = Buffer.alloc(64);
    for (let k = 0; k < 32; k++) ctlBuf.writeUInt16LE((k * 37) & 1023, 2 * k);
    const immBuf = Buffer.concat(Array.from({length: 32}, (_, k) => u64le((BigInt(k + 3) * 123456789012345n) % P)));
    const progBytes = Buffer.concat([ctlBuf, immBuf]);
    const stIn = [500n, 200n, 100n, 999999n];
    const stOut = [350n, 230n, 220n, 888888n];
    const alpha = ef(999);
    const expB = encodeEF(evalMinivmAirJS(r, col, next, progBytes, stIn, stOut, alpha));
    runKernel(`EVAL_AIR ${tag}`,
      [
        Buffer.concat(r.map(encodeEF)),
        Buffer.concat(next.map(encodeEF)),
        Buffer.concat(col.slice(0, 32).map(encodeEF)),
        Buffer.concat(col.slice(32).map(encodeEF)),
        progBytes,
        Buffer.concat(stIn.map(u64le)),
        Buffer.concat(stOut.map(u64le)),
        ...alpha,
      ],
      [FN.EVAL_AIR, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
    );
  }

  // 5. EVAL_W0 (M0=13, N_COLS=54, N_NEXT=11)
  {
    const z = Array.from({length: 13}, (_, i) => ef(1100 + 7 * i));
    const r = Array.from({length: 7}, (_, i) => ef(1200 + 7 * i));
    const rp = Array.from({length: 7}, (_, i) => ef(1300 + 7 * i));
    const gm = ef(1401), bt = ef(1402), et = ef(1403);
    const expB = encodeEF(evalW0MinivmJS(z, r, rp, gm, bt, et));
    runKernel(`EVAL_W0 ${tag}`,
      [
        Buffer.concat(z.map(encodeEF)),
        Buffer.concat(r.map(encodeEF)),
        Buffer.concat(rp.map(encodeEF)),
        encodeEF(gm), encodeEF(bt), encodeEF(et),
      ],
      [FN.EVAL_W0, 'INVOKE', FN.PK_EF, 'INVOKE', expB, 'EQUALVERIFY', 1],
    );
  }
}

// 6. Compile SINGLE UNIVERSAL 4-input verifier program (ZERO hardcoded program constants!)
const prog = buildProgram(cfg);
console.log(`\n=== Universal 4-Input MiniVM-v3 Verifier Compiled (pow=${JSON.stringify(cfg)}, pad=${JSON.stringify(PAD_TARGETS)}) ===`);
console.log(`  R.hex (P2S locking) = ${prog.locking.length} B (<= 201 B)`);
console.log(`  blob1.hex (CODE)    = ${prog.codeBlob.length} B (raw ${prog.rawCodeLen} B, ${prog.compactStats?.outlinesAdded ?? 0} outlines, <= 9,920 B)`);

function makeOutputs(tagByte, satoshis, commitmentBytes) {
  return [{
    valueSatoshis: BigInt(satoshis),
    lockingBytecode: prog.locking,
    token: {
      category: new Uint8Array(32).fill(tagByte),
      amount: 0n,
      nft: {
        capability: 'mutable',
        commitment: Uint8Array.from(commitmentBytes),
      },
    },
  }];
}

const builtTxs = [];
const builtProgs = [];

for (const [idx, pKey, seed, sat, tag] of [
  [0, 'rollup', 146965675547963, 980_000, 0xA1],
  [1, 'fib',    987654321012345, 975_000, 0xB2],
  [2, 'shr2',   135792468013579, 970_000, 0xC3], // SHR2 of p-1 and p-2, result returned without ASSERT_Z
]) {
  const tmpBin = path.join(OUT_DIR, `tmp-${pKey}.bin`);
  const tmpJson = path.join(OUT_DIR, `tmp-${pKey}.json`);
  execFileSync(PROVER_BIN, [
    'prove', '--program', pKey, '--zk-seed', String(seed), '--pow', '0',
    '--out', tmpBin, '--json', tmpJson,
  ], {stdio: 'pipe'});
  const meta0 = JSON.parse(fs.readFileSync(tmpJson, 'utf8'));
  const stOutBytes = Buffer.concat(meta0.stateOut.map((s) => u64le(BigInt(s))));
  const outputs = makeOutputs(tag, sat, stOutBytes);
  const ctx = ctxOf(outputs);

  const binPath = path.join(OUT_DIR, `proof-${pKey}.bin`);
  const jsonPath = path.join(OUT_DIR, `proof-${pKey}.json`);
  console.log(`\n=== Proving Program ${idx + 1} (${pKey}) bound to BCH CashToken NFT commitment ===`);
  execFileSync(PROVER_BIN, [
    'prove', '--program', pKey, '--ctx', ctx.hex,
    '--zk-seed', String(seed), '--pow', powArg,
    '--out', binPath, '--json', jsonPath,
  ], {stdio: 'inherit'});

  const meta = JSON.parse(fs.readFileSync(jsonPath, 'utf8'));
  const proofBytes = fs.readFileSync(binPath);
  const progBytes = Buffer.from(meta.progBytesHex, 'hex');
  const pubIn = {
    progHash: Buffer.from(meta.progHashHex, 'hex'),
    stateIn: meta.stateIn.map(BigInt),
    stateOut: meta.stateOut.map(BigInt),
    ctx: meta.ctxLanes.map(BigInt),
  };

  const tx = buildSpendTx(prog, proofBytes, progBytes, pubIn, outputs, cfg);
  const vmEval = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
  const rows = evaluateTx(tx, vmEval);
  let totalOp = 0, totalIters = 0, maxOpPct = 0, maxUnl = 0;
  for (const r of rows) {
    totalOp += r.opCost;
    totalIters += r.iters;
    maxOpPct = Math.max(maxOpPct, r.opPct);
    maxUnl = Math.max(maxUnl, r.unlocking);
    console.log(
      `  IN ${r.input}: ${r.accepted ? 'PASS' : 'FAIL'} | unl=${String(r.unlocking).padStart(5)} B | opCost=${r.opCost.toLocaleString().padStart(10)} (${String(r.opPct).padStart(6)}%) | iters=${String(r.iters).padStart(4)}/${r.hashBudget} (${String(r.hashPct).padStart(5)}%)`
      + (r.error ? ` | ERR: ${r.error}` : ''),
    );
    if (!r.accepted) process.exit(1);
  }

  const allVms = hasPatchedLibauth
    ? ['bchStd', 'bchCons', 'bchStdPatched', 'bchConsPatched']
    : ['bchStd', 'bchCons'];
  for (const vmName of allVms) {
    const v = verifyTx(vmName, tx);
    console.log(`  Whole-tx verify (${vmName.padEnd(14)}): ${v === true ? 'PASS' : 'FAIL: ' + v}`);
    if (v !== true) process.exit(1);
  }
  const fundBytes = N_INPUTS * (8 + 1 + prog.locking.length);
  console.log(
    `  SUMMARY [${meta.program}]: tx=${tx.txBytes} B | funding=${fundBytes} B | total=${tx.txBytes + fundBytes} B | maxUnl=${maxUnl} B | maxOp=${maxOpPct}% | totalOp=${totalOp.toLocaleString()} | hashIters=${totalIters}`,
  );
  builtTxs.push({tx, outputs, pubIn});
  builtProgs.push(progBytes);
}

// 7. Worst-case mathematical max odd-sibling op-cost check (142 sibs for 9q, 128 sibs for 8q)!
console.log('\n=== Mathematical Max Odd-Sibling Op-Cost Stress Test (142 sibs for 9q, 128 sibs for 8q) ===');
{
  // Construct maximally separated all-odd indices in [0, 2^19) so every branch is maximally disjoint
  // and every sibling merge takes the odd-index SWAP path in MERKLE_PRUNED!
  const oddIndices = (n) => {
    const step = Math.floor((1 << TREE0_H) / n);
    return Array.from({length: n}, (_, i) => ((i * step) | 1) >>> 0);
  };
  const buildSynthMerkle = (indices) => {
    const leaves = indices.map((idx) => [idx, sha256(u32le(idx))]);
    const nodes = Array.from({length: TREE0_H + 1}, () => new Map());
    let cur = leaves;
    for (let lvl = 0; lvl < TREE0_H; lvl++) {
      for (const [idx, h] of cur) nodes[lvl].set(idx, h);
      const next = [];
      let i = 0;
      while (i < cur.length) {
        const [idx, h] = cur[i];
        if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
          next.push([idx >> 1, sha256(h, cur[i + 1][1])]);
          i += 2;
        } else {
          const sib = sha256(u32le((lvl << 20) | (idx ^ 1)));
          nodes[lvl].set(idx ^ 1, sib);
          next.push([idx >> 1, (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h)]);
          i += 1;
        }
      }
      cur = next;
    }
    const root = cur[0][1];
    // Post-order DFS sibling stream
    const sibs = [];
    const stack = [];
    for (let k = 0; k < indices.length; k++) {
      let idx = indices[k];
      const stopLvl = k + 1 < indices.length ? 31 - Math.clz32((idx ^ indices[k + 1]) >>> 0) : TREE0_H;
      let lvl = 0;
      while (lvl < stopLvl) {
        const savedLvl = stack.length > 0 ? stack[stack.length - 1] : TREE0_H + 1;
        const target = Math.min(stopLvl, savedLvl);
        while (lvl < target) {
          sibs.push(nodes[lvl].get(idx ^ 1));
          idx >>= 1;
          lvl++;
        }
        if (lvl === savedLvl) {
          stack.pop();
          idx >>= 1;
          lvl++;
        }
      }
      if (k + 1 < indices.length) stack.push(stopLvl);
    }
    const layerBlob = Buffer.concat(leaves.map(([idx, h]) => Buffer.concat([u32le(idx), h])));
    return {root, layerBlob, sibsBuf: Buffer.concat(sibs), sibCount: sibs.length};
  };

  for (const [label, q, padTarget, realInIdx] of [
    ['IN 2 (9q max 142 odd sibs)', 9, PAD_TARGETS[0], 2],
    ['IN 3 (8q max 128 odd sibs)', 8, PAD_TARGETS[1], 3],
  ]) {
    const idxs = oddIndices(q);
    const m = buildSynthMerkle(idxs);
    const rMax = runKernel(`${label} [MERKLE]`,
      [m.root, TREE0_H, m.layerBlob, m.sibsBuf],
      [FN.MERKLE_PRUNED, 'INVOKE', 1],
    );
    // Measure actual shard Merkle cost on real tx0 to compute exact worst-case delta!
    const base = builtTxs[0].tx;
    const realMeta = base.shardMeta[realInIdx - 2];
    const realIndices = base.parsed.q0Unique.slice(realInIdx === 2 ? 0 : 9, realInIdx === 2 ? 9 : base.parsed.q0Unique.length);
    const realMerk = buildSynthMerkle(realIndices);
    const rReal = runKernel(`${label} [real ${realMeta.sibCount} sibs]`,
      [realMerk.root, TREE0_H, realMerk.layerBlob, realMerk.sibsBuf],
      [FN.MERKLE_PRUNED, 'INVOKE', 1],
    );
    const vmEval = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';
    const realRow = evaluateTx(base, vmEval)[realInIdx];
    const worstOp = realRow.opCost + (rMax.opCost - rReal.opCost);
    const worstPct = +(100 * worstOp / realRow.budget).toFixed(2);
    console.log(
      `  WORST-CASE ${label}: sibs=${m.sibCount} (${m.sibsBuf.length} B <= ${padTarget} B, pad=${padTarget - m.sibsBuf.length} B) | worstOp=${worstOp.toLocaleString()}/${realRow.budget.toLocaleString()} (${worstPct}%)`,
    );
    if (worstPct >= 100) {
      console.error(`[FAIL] ${label} worst-case opCost >= 100%!`);
      process.exit(1);
    }
  }
}

// 8. On-Chain Tamper Rejection Suite
console.log('\n=== On-Chain BCH-2026 CashVM Tamper Rejection Suite ===');
const vmChk = hasPatchedLibauth ? 'bchStdPatched' : 'bchStd';

function cloneTxWith(baseTx, mutateFn) {
  const items = baseTx.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  const outputs = baseTx.transaction.outputs.map((o) => ({
    ...o,
    lockingBytecode: Uint8Array.from(o.lockingBytecode),
    ...(o.token ? {token: {
      ...o.token,
      category: Uint8Array.from(o.token.category),
      ...(o.token.nft ? {nft: {...o.token.nft, commitment: Uint8Array.from(o.token.nft.commitment)}} : {}),
    }} : {}),
  }));
  mutateFn(items, outputs);
  const unl = items.map((its) => pushes(its));
  const transaction = {
    ...baseTx.transaction,
    inputs: baseTx.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]})),
    outputs,
  };
  return {sourceOutputs: baseTx.sourceOutputs, transaction};
}

const base0 = builtTxs[0].tx;
const tamperCases = [
  ['Tamper PROG_HASH (flip bit 0)', (items) => { items[0][0][0] ^= 1; }],
  ['Tamper PROG_BYTES (flip opcode byte)', (items) => { items[0][1][0] ^= 1; }],
  ['Tamper STATE_IN (bal_A + 1)', (items) => { items[0][0][32] ^= 1; }],
  ['Tamper STATE_OUT (bal_A_out + 1)', (items) => { items[0][0][64] ^= 1; }],
  ['Tamper CTX (output satoshis - 1)', (_items, outputs) => { outputs[0].valueSatoshis -= 1n; }],
  ['Tamper CTX (NFT state commitment flip)', (_items, outputs) => { outputs[0].token.nft.commitment[0] ^= 1; }],
  ['Tamper PHEAD (flip Zerocheck byte)', (items) => { items[0][2][100] ^= 1; }],
  ['Tamper PHEAD (flip digit evaluation x_0)', (items) => { items[0][2][1400 + (12 + 32) * 24] ^= 1; }],
  ['Tamper AUX48 (flip AIR_V byte)', (items) => { items[1][1][0] ^= 1; }],
  ['Tamper TREE-0p0 leaf byte', (items) => { items[2][0][0] ^= 1; }],
  ['Tamper TREE-0p1 sibling byte', (items) => { items[3][1][0] ^= 1; }],
  ['Tamper TREE-0p0 PAD non-zero byte', (items) => { items[2][2][0] = 1; }],
  ['Cross-program swap (P1 proof with P2 PROG_HASH+PROG_BYTES)', (items) => {
    items[0][0].set(builtTxs[1].pubIn.progHash, 0);
    items[0][1].set(builtProgs[1], 0);
  }],
];

// 8b. Invalid control word in a slot that never executes (fibonacci has 12 instructions; slot 31), with
// PROG_HASH updated to match. The hash passes, so input 0 must stop at the program check: long before the
// transcript, where the control case (a valid word in the same slot) fails.
{
  const withWord = (w) => cloneTxWith(builtTxs[1].tx, (items) => {
    items[0][1].set([w & 255, w >> 8], 62);
    items[0][0].set(sha256(items[0][1]), 0);
  });
  const run = (tx) => evaluateTx({...tx, transaction: tx.transaction}, vmChk)[0];
  const control = run(withWord(1)); // ADD r0, r0
  if (control.accepted) throw new Error('changed program accepted with the proof of another program');
  for (const w of [13, 14, 15, 1024, 0x8000, 0xffff]) {
    const tx = withWord(w);
    const r = run(tx);
    if (verifyTx(vmChk, tx) === true || r.accepted || !(r.instr < control.instr)) {
      console.error(`  [FAIL] dead slot 31 = ${w}: accepted=${r.accepted} instr=${r.instr} control=${control.instr}`);
      process.exit(1);
    }
    console.log(`  [PASS] dead slot 31 = 0x${w.toString(16).padEnd(4)} -> REJECTED at the program check (${r.instr} instructions; a valid word gets to ${control.instr})`);
  }
}

for (const [label, fn] of tamperCases) {
  const bad = cloneTxWith(base0, fn);
  const res = verifyTx(vmChk, bad);
  if (res === true) {
    console.error(`  [FAIL] ${label} was ACCEPTED!`);
    process.exit(1);
  }
  console.log(`  [PASS] ${label.padEnd(58)} -> REJECTED (${String(res).slice(0, 60)})`);
}

console.log('\n=== ALL UNIVERSAL 4-INPUT MINIVM-V3 BCH-2026 ON-CHAIN TESTS PASSED! ===');
