// libauth BCH 2026 VM harness (bchStd, bchCons, looseCons) + whole-transaction verification.
// Also loads patched @bitauth/libauth (charging OP_DEFINE body bytes as in stock BCHN 29.1.0)
// from zk-verifier-bench/node_modules so op-cost checks match BCHN 100%.
import fs from 'node:fs';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {
  ConsensusBch2025, createInstructionSetBch2026, createVirtualMachine,
  createTestAuthenticationProgramBch, ripemd160, secp256k1, sha1, sha256,
} from '@bitauth/libauth';

// Expects zk-verifier-bench checked out (and installed) next to this repo, or PATCHED_LIBAUTH=<path to build/index.js>.
const PATCHED_PATH = process.env.PATCHED_LIBAUTH
  ?? fileURLToPath(new URL('../../../../../zk-verifier-bench/node_modules/@bitauth/libauth/build/index.js', import.meta.url));
let patchedLibauth = null;
if (fs.existsSync(PATCHED_PATH)) {
  patchedLibauth = await import(pathToFileURL(PATCHED_PATH).href);
}
export const hasPatchedLibauth = patchedLibauth !== null;

const HUGE = Number.MAX_SAFE_INTEGER;
const crypto = {ripemd160, secp256k1, sha1, sha256};

export const consensusBch2026 = {
  ...ConsensusBch2025,
  baseInstructionCost: 100,
  maximumFunctionIdentifierLength: 7,
  maximumMemorySlots: 1000,
  maximumStandardLockingBytecodeLength: 201,
  maximumStandardUnlockingBytecodeLength: 10_000,
  maximumTokenCommitmentLength: 128,
};

const loose = {
  ...consensusBch2026,
  maximumMemorySlots: HUGE,
  maximumStandardLockingBytecodeLength: -1,
  maximumStandardUnlockingBytecodeLength: HUGE,
  operationCostBudgetPerByte: HUGE,
  maximumStackItemLength: HUGE,
  maximumVmNumberByteLength: HUGE,
  maximumStackDepth: HUGE,
  maximumControlStackDepth: HUGE,
  maximumBytecodeLength: HUGE,
  maximumOperationCount: HUGE,
  hashDigestIterationsPerByteStandard: HUGE,
  hashDigestIterationsPerByteNonstandard: HUGE,
};

export const VMS = {
  looseStd: createVirtualMachine(createInstructionSetBch2026(true, {consensus: loose, ...crypto})),
  looseCons: createVirtualMachine(createInstructionSetBch2026(false, {consensus: loose, ...crypto})),
  bchStd: createVirtualMachine(createInstructionSetBch2026(true)),
  bchCons: createVirtualMachine(createInstructionSetBch2026(false)),
  ...(patchedLibauth ? {
    looseStdPatched: patchedLibauth.createVirtualMachine(patchedLibauth.createInstructionSetBch2026(true, {consensus: loose, ...crypto})),
    bchStdPatched: patchedLibauth.createVirtualMachine(patchedLibauth.createInstructionSetBch2026(true)),
    bchConsPatched: patchedLibauth.createVirtualMachine(patchedLibauth.createInstructionSetBch2026(false)),
  } : {}),
};

export function evaluate(vmName, locking, unlocking, program) {
  const prog = program ?? createTestAuthenticationProgramBch({
    lockingBytecode: locking,
    unlockingBytecode: unlocking,
    valueSatoshis: 1_000_000n,
  });
  const st = VMS[vmName].evaluate(prog);
  const top = st.stack[st.stack.length - 1];
  const accepted = st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1;
  const m = st.metrics;
  return {
    accepted,
    error: st.error,
    opCost: m.operationCost,
    instr: m.evaluatedInstructionCount,
    arith: m.arithmeticCost,
    pushed: m.stackPushedBytes,
    iters: m.hashDigestIterations,
    stackLen: st.stack.length,
    stackTop: st.stack.slice(-6).map((x) => Buffer.from(x).toString('hex').slice(0, 64)),
  };
}

export function verifyTx(vmName, tx) {
  return VMS[vmName].verify({sourceOutputs: tx.sourceOutputs, transaction: tx.transaction});
}

export function evaluateTx(tx, vmName) {
  const out = [];
  for (let i = 0; i < tx.transaction.inputs.length; i++) {
    const u = tx.transaction.inputs[i].unlockingBytecode.length;
    const r = evaluate(vmName, null, null, {
      inputIndex: i,
      sourceOutputs: tx.sourceOutputs,
      transaction: tx.transaction,
    });
    const budget = (41 + u) * 800;
    const hashBudget = Math.floor((41 + u) / 2);
    out.push({
      input: i,
      ...r,
      unlocking: u,
      budget,
      opPct: Number(((100 * r.opCost) / budget).toFixed(2)),
      hashBudget,
      hashPct: Number(((100 * r.iters) / hashBudget).toFixed(2)),
    });
  }
  return out;
}
