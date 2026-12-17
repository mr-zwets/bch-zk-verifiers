import fs from 'node:fs';
import path from 'node:path';

const M2_SUB = '/home/mrzwets/BCH-projects/verifier.cash/zk-verifier-bench/stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3';
const sc = JSON.parse(fs.readFileSync(path.join(M2_SUB, 'score.json'), 'utf8'));

console.log(`=== whir-m2-blake3 score.json (${sc.runs.length} runs) ===`);
console.log(`score=${sc.score} B, inputs=${sc.inputs}, worstOp=${sc.worstInputOpCostPct}%, deadWeight=${sc.deadWeightBytes} B, malleable=${sc.malleableBytes}, sizeConstant=${sc.sizeConstant}`);

const roles = [
  'HEAD', 'CODE_CORE+W0', 'CODE_AIR', 'GKR-p0 (L0..11)',
  'T0p0 (9q)', 'T0p1 (9q)', 'T0p2 (8q)',
  'T1p0 (9q)', 'T1p1 (8q)',
  'T2p0 (7q)', 'T2p1 (7q)+GKR-p1',
];

let sumUnl = 0, sumMaxOp = 0, sumOpFloor = 0;
for (let i = 0; i < sc.inputs; i++) {
  const unls = sc.runs.map(r => r.inputs[i].unlocking);
  const ops  = sc.runs.map(r => r.inputs[i].opCost);
  const pcts = sc.runs.map(r => 100 * r.inputs[i].opCost / r.inputs[i].budget);
  const hashs = sc.runs.map(r => r.inputs[i].hashIterations);
  const minU = Math.min(...unls), maxU = Math.max(...unls);
  const minOp = Math.min(...ops), maxOp = Math.max(...ops);
  const maxPct = Math.max(...pcts);
  const opFloor = Math.ceil(maxOp / 800) - 41;
  sumUnl += maxU;
  sumMaxOp += maxOp;
  sumOpFloor += opFloor;
  console.log(
    `  IN ${String(i).padStart(2)} ${roles[i].padEnd(18)}: unl=${String(maxU).padStart(5)} B` +
    ` | op=${String(maxOp).padStart(7)} (${maxPct.toFixed(2).padStart(6)}%)` +
    ` | opFloor=${String(opFloor).padStart(5)} B | slack=${String(maxU - opFloor).padStart(5)} B | hash=${Math.max(...hashs)}`
  );
}
const r0 = sc.runs.find(r => r.vector === sc.scoreRun) || sc.runs[0];
const overhead = r0.totalBytes - r0.inputs.reduce((a, x) => a + x.unlocking, 0);
console.log(`\nTotals (worst run ${sc.scoreRun}):`);
console.log(`  Sum unlocking bytes : ${sumUnl} B (across 11 inputs; 10-input cap = 100,000 B)`);
console.log(`  Tx+funding overhead : ${overhead} B`);
console.log(`  Score               : ${sc.score} B`);
console.log(`  Sum maxOp           : ${sumMaxOp.toLocaleString()} -> 800 op/B floor = ${sumOpFloor} B unlocking (+ ${overhead} B = ${sumOpFloor + overhead} B total!)`);
console.log(`  Total op-slack      : ${sumUnl - sumOpFloor} B across all 11 inputs`);
console.log(`  Dead weight (zeros) : ${sc.deadWeightBytes} B (IN 2 AIR_PAD=60, IN 3 GKR_PAD=1750, IN 4..10 sib pads)`);
