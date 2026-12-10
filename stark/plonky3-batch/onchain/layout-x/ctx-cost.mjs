#!/usr/bin/env node
// ctx-cost.mjs: op-cost of HEAD's CTX serialization (../ctx.mjs ctxCode) as a function of the number of transaction
// outputs (SOUNDNESS-T8-ADDENDUM-1.md, item 7). Measurement only. It runs ctxCode alone in a one-input transaction
// whose unlocking is a 9,000-byte padding push (for budget), with n P2PKH outputs, on libauth BCH 2026 consensus.
// The figure is the op-cost of the whole input (padding DROP, ctxCode, DROP, OP_1); HEAD runs ctxCode once.
import {createInstructionSetBch2026, createVirtualMachine, encodeDataPush} from '@bitauth/libauth';
import {ctxCode} from '../ctx.mjs';
const vm = createVirtualMachine(createInstructionSetBch2026(false));
const code = Uint8Array.from([0x75, ...ctxCode(), 0x75, 0x51]);
const pad = encodeDataPush(new Uint8Array(9000));
const p2pkh = Uint8Array.from([0x76, 0xa9, 0x14, ...new Uint8Array(20), 0x88, 0xac]);
console.log('outputs  op-cost   hash iterations  error');
for (const n of [1, 2, 4, 10, 25, 50, 75, 100, 110, 125, 150, 200, 206, 207, 300]) {
  const outputs = Array.from({length: n}, () => ({lockingBytecode: p2pkh, valueSatoshis: 1000n}));
  const st = vm.evaluate({inputIndex: 0, sourceOutputs: [{lockingBytecode: code, valueSatoshis: 10n ** 8n}],
    transaction: {version: 2, locktime: 0, inputs: [{outpointIndex: 0, outpointTransactionHash: new Uint8Array(32), sequenceNumber: 0, unlockingBytecode: pad}], outputs}});
  console.log(`${String(n).padStart(7)}  ${String(st.metrics.operationCost).padStart(9)}  ${String(st.metrics.hashDigestIterations).padStart(15)}  ${st.error ?? ''}`);
}
