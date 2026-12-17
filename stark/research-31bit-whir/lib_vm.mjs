// Self-contained patched BCH-2026 CashVM harness (imports directly from zk-verifier-bench/node_modules, zero symlinks).
import {
  ConsensusBch2025,
  bigIntToVmNumber,
  encodeDataPush,
  createInstructionSetBch2026,
  createVirtualMachine,
  createTestAuthenticationProgramBch,
  ripemd160, secp256k1, sha1, sha256,
} from '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/node_modules/@bitauth/libauth/build/index.js';

export const OP = {
  0: 0x00, FALSE: 0x00, PUSHDATA1: 0x4c, PUSHDATA2: 0x4d, '1NEGATE': 0x4f, 1: 0x51, TRUE: 0x51,
  NOP: 0x61, IF: 0x63, NOTIF: 0x64, BEGIN: 0x65, UNTIL: 0x66, ELSE: 0x67, ENDIF: 0x68, VERIFY: 0x69, RETURN: 0x6a,
  TOALTSTACK: 0x6b, FROMALTSTACK: 0x6c, '2DROP': 0x6d, '2DUP': 0x6e, '3DUP': 0x6f, '2OVER': 0x70, '2ROT': 0x71, '2SWAP': 0x72,
  IFDUP: 0x73, DEPTH: 0x74, DROP: 0x75, DUP: 0x76, NIP: 0x77, OVER: 0x78, PICK: 0x79, ROLL: 0x7a, ROT: 0x7b, SWAP: 0x7c, TUCK: 0x7d,
  CAT: 0x7e, SPLIT: 0x7f, NUM2BIN: 0x80, BIN2NUM: 0x81, SIZE: 0x82, INVERT: 0x83, AND: 0x84, OR: 0x85, XOR: 0x86,
  EQUAL: 0x87, EQUALVERIFY: 0x88, DEFINE: 0x89, INVOKE: 0x8a, '1ADD': 0x8b, '1SUB': 0x8c, LSHIFTNUM: 0x8d, RSHIFTNUM: 0x8e,
  NEGATE: 0x8f, ABS: 0x90, NOT: 0x91, '0NOTEQUAL': 0x92, ADD: 0x93, SUB: 0x94, MUL: 0x95, DIV: 0x96, MOD: 0x97,
  LSHIFTBIN: 0x98, RSHIFTBIN: 0x99, BOOLAND: 0x9a, BOOLOR: 0x9b, NUMEQUAL: 0x9c, NUMEQUALVERIFY: 0x9d, NUMNOTEQUAL: 0x9e,
  LESSTHAN: 0x9f, GREATERTHAN: 0xa0, LESSTHANOREQUAL: 0xa1, GREATERTHANOREQUAL: 0xa2, MIN: 0xa3, MAX: 0xa4, WITHIN: 0xa5,
  REVERSEBYTES: 0xbc, RIPEMD160: 0xa6, SHA1: 0xa7, SHA256: 0xa8, HASH160: 0xa9, HASH256: 0xaa,
};

export const numBytes = (n) => bigIntToVmNumber(BigInt(n));
export const pushNum = (n) => [...encodeDataPush(numBytes(n))];
export const pushData = (b) => [...encodeDataPush(Uint8Array.from(b))];

export function asm(...parts) {
  const out = [];
  const add = (p) => {
    if (Array.isArray(p)) { p.forEach(add); return; }
    if (p instanceof Uint8Array) { out.push(...pushData(p)); return; }
    if (typeof p === 'bigint' || typeof p === 'number') { out.push(...pushNum(p)); return; }
    if (typeof p === 'string') {
      const c = OP[p.replace(/^OP_/, '')];
      if (c === undefined) throw new Error('unknown opcode ' + p);
      out.push(c);
      return;
    }
    if (p && p.raw) { out.push(...p.raw); return; }
    throw new Error('bad asm part ' + String(p));
  };
  parts.forEach(add);
  return Uint8Array.from(out);
}

const HUGE = Number.MAX_SAFE_INTEGER;
const crypto = {ripemd160, secp256k1, sha1, sha256};

const consensusBch2026 = {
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

export const VM_LOOSE_STD = createVirtualMachine(createInstructionSetBch2026(true, {consensus: loose, ...crypto}));
export const VM_BCH_STD   = createVirtualMachine(createInstructionSetBch2026(true));

export function evalScript(locking, unlocking = new Uint8Array(0), vm = VM_LOOSE_STD) {
  const prog = createTestAuthenticationProgramBch({
    lockingBytecode: locking,
    unlockingBytecode: unlocking,
    valueSatoshis: 1_000_000n,
  });
  const st = vm.evaluate(prog);
  const top = st.stack[st.stack.length - 1];
  const accepted = st.error === undefined && st.stack.length === 1 && top?.length === 1 && top[0] === 1;
  return {
    accepted,
    error: st.error,
    opCost: st.metrics.operationCost,
    instr: st.metrics.evaluatedInstructionCount,
    arith: st.metrics.arithmeticCost,
    pushed: st.metrics.stackPushedBytes,
    iters: st.metrics.hashDigestIterations,
  };
}

/**
 * Measure exact opCost of executing `body` (both inline and via OP_DEFINE/OP_INVOKE),
 * verifying exact output against `expectedStack` (top-last order).
 * Returns { ok, error, opInline, opInvoke, bodyBytes, defOverhead }.
 */
export function measureOp(name, inputs, bodyOps, expectedStack, nReps = 1) {
  const body = asm(...bodyOps);
  // Build verify tail for expectedStack (top-last -> verify top-first)
  const checkOps = [];
  for (let i = expectedStack.length - 1; i >= 0; i--) {
    const exp = expectedStack[i];
    if (exp instanceof Uint8Array) {
      checkOps.push(exp, 'EQUALVERIFY');
    } else {
      checkOps.push(exp, 'NUMEQUALVERIFY');
    }
  }
  checkOps.push(1);

  const unl = asm(...inputs);
  const runLock = asm(...bodyOps, ...checkOps);
  const rRun = evalScript(runLock, unl);

  // Baseline: push expectedStack directly and run checkOps (so opRun - opBase = exact body cost,
  // minus difference in input vs output push sizes — even cleaner: measure empty vs N reps or subtract exact input/check baseline!)
  // Wait: best exact method for 1 call: push inputs in locking, drop them in baseline, run body + drop results in test!
  // Let's do BOTH: verify exact correctness via rRun, AND measure exact incremental cost via:
  //   base: [inputs] -> [DROP...] -> 1
  //   test: [inputs] -> [body] -> [DROP...] -> 1
  //   (difference = exact cost of body, plus any push/drop mismatch of 100*(outLen-inLen) which we subtract!)
  const dropN = (k) => Array.from({length: k}, () => 'DROP');
  const rBase = evalScript(asm(...dropN(inputs.length), 1), unl);
  const rTest = evalScript(asm(...bodyOps, ...dropN(expectedStack.length), 1), unl);
  const opInline = (rTest.opCost - rBase.opCost) - 100 * (expectedStack.length - inputs.length);

  // Also measure via OP_DEFINE + OP_INVOKE (excluding one-time OP_DEFINE cost, i.e., per-call invoke cost)
  const rDef0 = evalScript(asm(body, 1, 'DEFINE', ...dropN(inputs.length), 1), unl);
  const rDef1 = evalScript(asm(body, 1, 'DEFINE', 1, 'INVOKE', ...dropN(expectedStack.length), 1), unl);
  const opInvoke = (rDef1.opCost - rDef0.opCost) - 100 * (expectedStack.length - inputs.length);
  const defCost = rDef0.opCost - rBase.opCost;

  if (!rRun.accepted) {
    throw new Error(`VERIFY FAILED for ${name}: ${rRun.error}`);
  }
  return {
    name,
    ok: rRun.accepted,
    opInline,
    opInvoke,
    bodyBytes: body.length,
    defCost,
  };
}

export function u32le(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, Number(v) >>> 0, true);
  return b;
}
export function u64le(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
}
