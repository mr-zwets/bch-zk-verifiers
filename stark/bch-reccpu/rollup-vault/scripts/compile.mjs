import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const rootDir = path.resolve(__dirname, '..');
const contractsDir = path.join(rootDir, 'contracts');
const artifactsDir = path.join(rootDir, 'artifacts');
const artifactsStockDir = path.join(rootDir, 'artifacts-stock');

const SPEEDRUN_CASHC = process.env.SPEEDRUN_CASHC
  || '/home/mrzwets/Cashscript/cashscript-speedrun-wt/packages/cashc/dist/cashc-cli.js';

const CONTRACTS = ['DepositInbox', 'ForcedExitQueue', 'ProofTicketGate', 'RollupVault'];

fs.mkdirSync(artifactsDir, { recursive: true });
fs.mkdirSync(artifactsStockDir, { recursive: true });

const useIr = process.env.CASHC_STOCK !== '1';
console.log(`Compiling 4 Stage-4 contracts with cashc (${SPEEDRUN_CASHC}), mode=${useIr ? '--ir (CashIR v2)' : 'stock'}...`);

for (const name of CONTRACTS) {
  const src = path.join(contractsDir, `${name}.cash`);
  const outIr = path.join(artifactsDir, `${name}.json`);
  const outStock = path.join(artifactsStockDir, `${name}.json`);

  execFileSync('node', [SPEEDRUN_CASHC, src, '--ir', '-o', outIr], { stdio: 'inherit' });
  execFileSync('node', [SPEEDRUN_CASHC, src, '-o', outStock], { stdio: 'inherit' });

  const sizeIr = execFileSync('node', [SPEEDRUN_CASHC, src, '--ir', '-s', '-c'], { encoding: 'utf8' }).trim().replace(/\n/g, ', ');
  const sizeStock = execFileSync('node', [SPEEDRUN_CASHC, src, '-s', '-c'], { encoding: 'utf8' }).trim().replace(/\n/g, ', ');
  const art = JSON.parse(fs.readFileSync(outIr, 'utf8'));
  const obs = (art.debug?.proofObligations?.length ?? 0)
    + (art.debug?.functions ?? []).reduce((a, f) => a + (f.proofObligations?.length ?? 0), 0);
  console.log(`  ${name.padEnd(16)} | IR: ${sizeIr} | Stock: ${sizeStock} | structs=${art.structs?.length ?? 0} obligations=${obs}`);
}
