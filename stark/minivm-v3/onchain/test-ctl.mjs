// Unit test of the on-chain program check (progCtlCheck in tx.mjs) against the rule of SPEC.md section 3:
// every value of one word, every slot, and random mixes of valid and invalid words.
import {asm} from './lib/asm.mjs';
import {ctlWordValid} from './lib/js_ref.mjs';
import {evaluate} from './lib/vm.mjs';
import {progCtlCheck} from './tx.mjs';

const lock = asm(...progCtlCheck(), 1);
const bytesOf = (words) => Uint8Array.from(words.flatMap((w) => [w & 255, w >> 8]));
let runs = 0, accepted = 0;
function check(words, label) {
  const want = words.every(ctlWordValid);
  const r = evaluate('bchStd', lock, asm(bytesOf(words)));
  if (r.accepted !== want) throw new Error(`${label}: accepted=${r.accepted}, rule=${want}, words=${words}`);
  runs++; accepted += want ? 1 : 0;
}

let seed = 12345;
const rnd = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
const valid = Array.from({length: 1024}, (_, w) => w).filter(ctlWordValid);
if (valid.length !== 832) throw new Error('832 = 13 * 8 * 8 valid words expected');
const row = () => Array.from({length: 32}, () => valid[rnd(832)]);

// all 65,536 values, in slot 0 and in slot 31 (whose bit 15 is the top bit of the 512-bit number)
const base = row();
for (const s of [0, 31]) for (let w = 0; w < 65536; w++) { const x = [...base]; x[s] = w; check(x, `slot ${s} value ${w}`); }
// every slot: all 1-bit words, all opcodes, and the edges, between extreme neighbours
const edge = [...Array.from({length: 16}, (_, i) => 1 << i), ...Array.from({length: 16}, (_, i) => i), 1008, 1020, 1021, 1022, 1023, 64512, 64527, 65535];
for (let s = 0; s < 32; s++) for (const fill of [0, 1020]) for (const w of edge) {
  const x = new Array(32).fill(fill); x[s] = w; check(x, `slot ${s} word ${w}`);
}
// random mixes: 0 to 3 random words among valid ones
for (let i = 0; i < 4000; i++) { const x = row(); for (let k = rnd(4); k > 0; k--) x[rnd(32)] = rnd(65536); check(x, `mix ${i}`); }
console.log(`[PASS] program check: ${runs} programs, ${accepted} accepted, ${runs - accepted} rejected, all as the rule says`);
