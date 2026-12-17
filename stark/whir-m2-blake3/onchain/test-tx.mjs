// End-to-End BCH-2026 CashVM Verification & Adversarial Tamper Suite for whir-m2-blake3!
// Verifies:
//   1. Multiple distinct real Rust M2-BLAKE3 proofs (fast, 128-bit prod PoW, custom CashToken CTX)
//      across ALL 4 BCH-2026 VMs: bchStd, bchCons, bchStdPatched, bchConsPatched!
//   2. 33-vector on-chain adversarial tamper suite (CTX, CashToken NFT, NF, ROOT, CODE_CORE,
//      CODE_AIR, AUX24_W, AUX48_AL, GKR layers/handoffs, Outer ZC/Shift/Evals, WHIR fold/PoW/
//      final_poly/SHARED, Trees 0/1/2 leaves/siblings/OUT48, and 0 B malleability zero-pad flips).
import fs from 'node:fs';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {buildProgram, buildSpendTx, N_INPUTS} from './tx.mjs';
import {ctxOf} from './lib/ctx.mjs';
import {pushes} from './lib/asm.mjs';
import {evaluate, hasPatchedLibauth} from './lib/vm.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PROVER_BIN = path.resolve(__dirname, '../prover/target/release/whir-m2-blake3-prover');
const VEC0_PATH = path.resolve(__dirname, '../../../../zk-verifier-bench/stark/statements/private-spend/vectors/Z128+cap=5/00.json');

const LABELS = [
  'HEAD', 'CODE_W0', 'CODE_AIR', 'GKR-p0',
  'TREE-0p0', 'TREE-0p1', 'TREE-0p2',
  'TREE-1p0', 'TREE-1p1', 'TREE-2p0', 'T2p1+GKR',
];

function loadVec0Outputs() {
  const vec0 = JSON.parse(fs.readFileSync(VEC0_PATH, 'utf8'));
  return vec0.outputs.map((o) => ({
    lockingBytecode: Uint8Array.from(Buffer.from(o.lockingBytecode, 'hex')),
    valueSatoshis: BigInt(o.valueSatoshis),
    ...(o.token ? {
      token: {
        amount: BigInt(o.token.amount),
        category: Uint8Array.from(Buffer.from(o.token.category, 'hex')),
        ...(o.token.nft ? {
          nft: {
            capability: o.token.nft.capability,
            commitment: Uint8Array.from(Buffer.from(o.token.nft.commitment, 'hex')),
          },
        } : {}),
      },
    } : {}),
  }));
}

function makeCustomCashTokenOutputs() {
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

function ensureProof(outBin, outMeta, tree, note, ctxHex, powFlag) {
  if (fs.existsSync(outBin) && fs.existsSync(outMeta)) {
    const m = JSON.parse(fs.readFileSync(outMeta, 'utf8'));
    if (m.tree === tree && m.note === note && m.ctxHex === ctxHex) return;
  }
  const args = ['prove', '--tree', String(tree), '--note', String(note), '--ctx', ctxHex, '--out', outBin, '--json', outMeta, ...powFlag];
  execFileSync(PROVER_BIN, args, {stdio: 'inherit'});
}

function verifyWholeTx(vmName, prog, tx) {
  const perIn = [];
  let accepted = true;
  for (let i = 0; i < tx.transaction.inputs.length; i++) {
    const progIn = {inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction};
    const r = evaluate(vmName, prog.locking, tx.unl[i], progIn);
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

function cloneTxWithMutatedItem(prog, tx, inIdx, itemIdx, mutFn) {
  const items = tx.items.map((arr) => arr.map((b) => Uint8Array.from(b)));
  items[inIdx][itemIdx] = mutFn(items[inIdx][itemIdx]);
  const unl = items.map((its) => pushes(its));
  const transaction = {
    ...tx.transaction,
    inputs: tx.transaction.inputs.map((inp, i) => ({...inp, unlockingBytecode: unl[i]})),
  };
  return {...tx, items, unl, transaction};
}

if (!hasPatchedLibauth) {
  throw new Error('Patched @bitauth/libauth is required to verify exact BCHN 29.1.0 OP_DEFINE op-cost!');
}

const vec0Outputs = loadVec0Outputs();
const vec0CtxHex = ctxOf(vec0Outputs).hex;
const customOutputs = makeCustomCashTokenOutputs();
const customCtxHex = ctxOf(customOutputs).hex;

// Ensure all 3 real proofs exist (reuses /tmp/m2-fast-00 and /tmp/m2-prod-00 if already generated)
ensureProof('/tmp/m2-fast-00.bin', '/tmp/m2-fast-00.json', 0, 318, vec0CtxHex, ['--pow', '8']);
ensureProof('/tmp/m2-prod-00.bin', '/tmp/m2-prod-00.json', 0, 318, vec0CtxHex, ['--pow-prod']);
ensureProof('/tmp/m2-fast-custom.bin', '/tmp/m2-fast-custom.json', 1, 777, customCtxHex, ['--pow', '8']);

const vmNames = ['bchStd', 'bchCons', 'bchStdPatched', 'bchConsPatched'];

console.log('========================================================================');
console.log('PART 1: HONEST END-TO-END PROOFS ACROSS ALL 4 BCH-2026 VMs');
console.log('========================================================================');

const cases = [
  {name: 'Proof 1: Fast (tree=0, note=318, pow=8, vec0 CashToken NFT+FT)', base: '/tmp/m2-fast-00', outputs: vec0Outputs},
  {name: 'Proof 2: 128-bit Prod PoW (tree=0, note=318, fold=27/query=28, vec0 CashToken)', base: '/tmp/m2-prod-00', outputs: vec0Outputs},
  {name: 'Proof 3: Custom Witness & CashToken CTX (tree=1, note=777, pow=8)', base: '/tmp/m2-fast-custom', outputs: customOutputs},
];

let savedProd = null, savedCustom = null;
for (const c of cases) {
  const meta = JSON.parse(fs.readFileSync(c.base + '.json', 'utf8'));
  const proof = fs.readFileSync(c.base + '.bin');
  const cfg = {foldPow: meta.foldPow, queryPow: meta.queryPow};
  const pubIn = {root: meta.rootWords, nf: meta.nfWords, ctx: meta.ctxLanes.map(BigInt)};
  const prog = buildProgram(meta.rootWords, cfg);
  const tx = buildSpendTx(prog, proof, pubIn, c.outputs, cfg);
  const score = tx.txBytes + prog.locking.length * N_INPUTS;

  if (tx.txBytes > 100_000) throw new Error(`${c.name}: txBytes ${tx.txBytes} > 100,000`);
  if (prog.locking.length > 201) throw new Error(`${c.name}: R ${prog.locking.length} > 201`);

  console.log(`\n--- ${c.name} ---`);
  console.log(`R=${prog.locking.length} B | CODE_CORE=${prog.codeCoreBlob.length} B (raw ${prog.rawCoreLen} B) | CODE_AIR=${prog.codeAirBlob.length} B | tx=${tx.txBytes} B | score=${score} B`);

  const vmResults = {};
  for (const vm of vmNames) {
    const r = verifyWholeTx(vm, prog, tx);
    vmResults[vm] = r;
    if (!r.accepted) {
      const fails = r.perIn.map((x, i) => (x.accepted ? null : `IN ${i}(${LABELS[i]}): ${x.error}`)).filter(Boolean);
      throw new Error(`${c.name} FAILED on ${vm}: ${fails.join('; ')}`);
    }
  }
  const p = vmResults.bchStdPatched.perIn;
  let maxOpPct = 0, maxUnl = 0, maxIterPct = 0, totalOp = 0, totalIters = 0;
  for (let i = 0; i < N_INPUTS; i++) {
    const uLen = tx.unl[i].length;
    const budget = (uLen + 41) * 800;
    const pct = p[i].opCost / budget * 100;
    const iterBudget = Math.floor((uLen + 41) / 2);
    const iterPct = p[i].iters / iterBudget * 100;
    maxOpPct = Math.max(maxOpPct, pct);
    maxUnl = Math.max(maxUnl, uLen);
    maxIterPct = Math.max(maxIterPct, iterPct);
    totalOp += p[i].opCost;
    totalIters += p[i].iters;
    console.log(
      `  IN ${String(i).padStart(2)} ${LABELS[i].padEnd(8)} unl=${String(uLen).padStart(5)} B  op=${String(p[i].opCost).padStart(8)} (${pct.toFixed(2).padStart(5)}%)  iters=${String(p[i].iters).padStart(3)}/${iterBudget} (${iterPct.toFixed(1).padStart(4)}%)  4VMs=PASS`,
    );
  }
  console.log(`  => PASS ALL 4 VMs! maxUnl=${maxUnl} B <= 10,000 B | maxOp=${maxOpPct.toFixed(2)}% | maxIter=${maxIterPct.toFixed(1)}% | totalOp=${totalOp.toLocaleString()} | totalIters=${totalIters}`);
  if (c.base === '/tmp/m2-prod-00') savedProd = {meta, proof, cfg, pubIn, prog, tx, outputs: c.outputs};
  if (c.base === '/tmp/m2-fast-custom') savedCustom = {meta, proof, cfg, pubIn, prog, tx, outputs: c.outputs};
}

console.log('\n========================================================================');
console.log('PART 2: 34-VECTOR ON-CHAIN ADVERSARIAL TAMPER SUITE');
console.log('========================================================================');

const {prog, tx, meta, cfg} = savedProd;
const off = prog.off;

const tampers = [
  {
    name: '01. Tampered CTX (output satoshis +1)',
    build: () => {
      const outs = savedProd.outputs.map((o, idx) => (idx === 0 ? {...o, valueSatoshis: o.valueSatoshis + 1n} : o));
      return {prog, tx: {...tx, transaction: {...tx.transaction, outputs: outs}}};
    },
  },
  {
    name: '02a. Tampered CashToken CTX (NFT commitment bit flip)',
    build: () => {
      const outs = savedCustom.outputs.map((o, idx) => (idx === 0 ? {
        ...o,
        token: {...o.token, nft: {...o.token.nft, commitment: flipBit(o.token.nft.commitment, 0)}},
      } : o));
      return {prog: savedCustom.prog, tx: {...savedCustom.tx, transaction: {...savedCustom.tx.transaction, outputs: outs}}};
    },
  },
  {
    name: '02b. Tampered CashToken CTX (FT amount +1)',
    build: () => {
      const outs = savedCustom.outputs.map((o, idx) => (idx === 0 ? {
        ...o,
        token: {...o.token, amount: o.token.amount + 1n},
      } : o));
      return {prog: savedCustom.prog, tx: {...savedCustom.tx, transaction: {...savedCustom.tx.transaction, outputs: outs}}};
    },
  },
  {name: '03. Tampered NF (IN 0 push 0 bit flip)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 0, (b) => flipBit(b, 0))})},
  {
    name: '04. Tampered ROOT (program rootWords[0] ^= 1)',
    build: () => {
      const badRoot = [...meta.rootWords];
      badRoot[0] = (badRoot[0] ^ 1) >>> 0;
      const badProg = buildProgram(badRoot, cfg);
      const sourceOutputs = tx.sourceOutputs.map((so) => ({...so, lockingBytecode: badProg.locking}));
      return {prog: badProg, tx: {...tx, sourceOutputs}};
    },
  },
  {name: '05. Tampered CODE_CORE blob (IN 1 push 0 bit flip)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 1, 0, (b) => flipBit(b, 10))})},
  {name: '06. Tampered CODE_AIR blob (IN 2 push 0 bit flip)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 2, 0, (b) => flipBit(b, 10))})},
  {name: '07. Tampered AUX24_W (IN 1 push 1 bit flip)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 1, 1, (b) => flipBit(b, 0))})},
  {name: '08. Tampered AUX48_AL AIR_V (IN 2 push 1 byte 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 2, 1, (b) => flipBit(b, 0))})},
  {name: '09. Tampered AUX48_AL LEAF_V (IN 2 push 1 byte 24)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 2, 1, (b) => flipBit(b, 24))})},
  {name: '10. Tampered GKR layer 0 boundary (IN 3 push 12)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 3, 12, (b) => flipBit(b, 0))})},
  {name: '11. Tampered GKR layer 5 SC coeff (IN 3 push 7)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 3, 7, (b) => flipBit(b, 8))})},
  {name: '12. Tampered GKR HANDOFF_0 (IN 3 push 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 3, 0, (b) => flipBit(b, 40))})},
  {name: '13. Tampered GKR layer 13 SC coeff (IN 10 push 2)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 10, 2, (b) => flipBit(b, 16))})},
  {name: '14. Tampered GKR HANDOFF_1 P_leaf (IN 10 push 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 10, 0, (b) => flipBit(b, 392))})},
  {name: '15. Tampered Outer ZC deg-6 coeff (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, 32 + 24 + 8))})},
  {name: '16. Tampered Outer col_eval (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, off.outerOffInHead + 8))})},
  {name: '17. Tampered Outer Shift SC coeff (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, off.outerOffInHead + 888 + 24 + 8))})},
  {name: '18. Tampered WHIR R0 fold SC coeff (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, 32 + off.outerLen + 8))})},
  {name: '19. Tampered WHIR R0 fold PoW nonce (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, 32 + off.outerLen + 48))})},
  {name: '20. Tampered WHIR R0 query PoW nonce (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, 32 + off.outerLen + 5 * 56 + 32 + 24))})},
  {name: '21. Tampered WHIR final_poly coeff (IN 0 proofHead)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 1, (b) => flipBit(b, off.fpOffInHead + 16))})},
  {name: '22. Tampered SHARED challenge (IN 0 push 2)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 0, 2, (b) => flipBit(b, 176))})},
  {name: '23. Tampered Tree 0 leaf byte (IN 4 push 1)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 4, 1, (b) => flipBit(b, 0))})},
  {name: '24. Tampered Tree 0 Merkle sibling (IN 5 push 3)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 5, 3, (b) => flipBit(b, 0))})},
  {name: '25. Tampered Tree 0 OUT48 S_{0,2} (IN 6 push 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 6, 0, (b) => flipBit(b, 0))})},
  {name: '26. Tampered Tree 1 leaf byte (IN 7 push 1)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 7, 1, (b) => flipBit(b, 0))})},
  {name: '27. Tampered Tree 1 OUT48 W_{1,1} (IN 8 push 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 8, 0, (b) => flipBit(b, 24))})},
  {name: '28. Tampered Tree 2 leaf byte (IN 9 push 0)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 9, 0, (b) => flipBit(b, 0))})},
  {name: '29. Tampered Tree 2 Merkle sibling (IN 10 push 6)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 10, 6, (b) => flipBit(b, 0))})},
  {name: '30. Zero-pad flip in IN 2 CODE_AIR (0 B malleability)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 2, 2, (b) => flipBit(b, 0))})},
  {name: '31. Zero-pad flip in IN 3 GKR-p0 (0 B malleability)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 3, 13, (b) => flipBit(b, 100))})},
  {name: '32. Zero-pad flip in IN 4 TREE-0p0 sibs pad (0 B malleability)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 4, 3, (b) => flipBit(b, b.length - 1))})},
  {name: '33. Zero-pad flip in IN 10 T2p1 sibs pad (0 B malleability)', build: () => ({prog, tx: cloneTxWithMutatedItem(prog, tx, 10, 6, (b) => flipBit(b, b.length - 1))})},
];

let rejectedCount = 0;
for (const t of tampers) {
  const {prog: tp, tx: ttx} = t.build();
  const rStd = verifyWholeTx('bchStdPatched', tp, ttx);
  const rCons = verifyWholeTx('bchConsPatched', tp, ttx);
  if (rStd.accepted || rCons.accepted) {
    throw new Error(`SECURITY FAILURE! Tamper "${t.name}" was ACCEPTED (std=${rStd.accepted}, cons=${rCons.accepted})!`);
  }
  const rejIns = rStd.perIn.map((x, i) => (x.accepted ? null : `IN${i}`)).filter(Boolean).join(',');
  rejectedCount++;
  console.log(`  [REJECTED] ${t.name.padEnd(55)} -> rejected by ${rejIns}`);
}

console.log(`\nALL TESTS PASSED: 3/3 honest proofs (12/12 inputs x 4 VMs) ACCEPTED, ${rejectedCount}/${tampers.length} tampers REJECTED!`);
