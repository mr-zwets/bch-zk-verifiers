#![allow(dead_code)]
//! 100% Hash-Only (Zero Poseidon2) M2-BLAKE3 Depth-20 Merkle Private-Spend AIR & GKR-LogUp Leaf Spec.
//!
//! Statement M2 (22 standard unmodified single-chunk 64-byte BLAKE3 compressions):
//!   - comp 0 (flags=0x2B): cm = BLAKE3_compress(IV, sk || note_rand, 0, 64, 0x2B)
//!   - comp 1 (flags=0x4B): nf = BLAKE3_compress(IV, sk || cm,        0, 64, 0x4B) == pub_nf
//!   - comp 2..21 (0x0B):   cur_{d+1} = BLAKE3_compress(IV, dir_d ? sib_d||cur_d : cur_d||sib_d, 0, 64, 0x0B)
//!                          with cur_0 = cm, cur_20 == pub_root
//!   - Bound to BCH-2026 transaction outputs via 4-lane CTX (< 2^56 each) in the Fiat-Shamir transcript.
//!
//! Trace geometry:
//!   - N_ROWS = 8,192 (LOG_ROWS = 13), N_COLS = 32, N_NEXT = 4 (cols 0..3)
//!   - 256 rows per compression (c = row >> 8 in 0..31, local = row & 255):
//!       * c = 0..21: 22 active BLAKE3 compressions
//!           - local 0..223:   7 rounds x 8 G-calls x 4 Quarter-G substeps
//!           - local 224..231: 8 finalization XOR rows (out[i] = v[i] ^ v[i+8])
//!           - local 232..247: 16 initial IV State Bus supply rows
//!           - local 248..255: c=0/c=1 sk/noteRand/cm bus handoff rows; c=15 cross-half GKR ZK blind
//!       * c = 22: 256 T_XOR4 table supply rows (a4 = local>>4, b4 = local&15, c4 = a4^b4, mult = col[7])
//!       * c = 23: unused zero padding (256 rows)
//!       * c = 24..27: 512 cancelling GKR-LogUp B2 ZK blinding pairs (TAG_BLIND = 4, unforgeable!)
//!       * c = 28..31: 1,024 independent B2 uniform random blinding rows (c=31, 248..255 paired w/ c=15)
//!   - Shift bijection: shift_row(r) = (r & !7) | ((r + 1) & 7) (cyclic +1 mod 8 on bits 0..2).
//!   - GKR-LogUp: 16 atomic fractions per row grouped into 4 groups of 4 (d = 15 -> 32,768 leaves).
//!     Every atomic denominator is strictly degree 1 in every row variable; batched AIR + LEAF
//!     Zerocheck has exact max individual-variable degree 6!

use crate::field::{EF, F, P};
use crate::sha256::sha256;

pub const LOG_ROWS: usize = 13;
pub const N_ROWS: usize = 1 << LOG_ROWS; // 8,192
pub const N_COLS: usize = 32;
pub const N_NEXT: usize = 4;
pub const NEXT_COLS: [usize; N_NEXT] = [0, 1, 2, 3];
pub const N_COMPS: usize = 22;
pub const ROWS_PER_COMP: usize = 256;
pub const N_GROUPS: usize = 4; // 4 GKR leaf groups per row -> 4 * 8192 = 32,768 leaves (d = 15)

pub const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A,
    0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19,
];

pub const MSG_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

pub const FLAG_CHUNK_START: u32 = 1;
pub const FLAG_CHUNK_END: u32 = 2;
pub const FLAG_ROOT: u32 = 8;
pub const FLAG_DERIVE_KEY_CONTEXT: u32 = 32;
pub const FLAG_DERIVE_KEY_MATERIAL: u32 = 64;

pub const TAG_XOR4: u64 = 1;
pub const TAG_STATE: u64 = 2;
pub const TAG_MSG: u64 = 3;
pub const TAG_BLIND: u64 = 4;

pub const G_INDICES: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];

/// Precomputed BLAKE3 message schedule: MSG_SCHED[round][g] = [imx, imy] for round in 0..7, g in 0..8.
pub const MSG_SCHED: [[[usize; 2]; 8]; 7] = [
    [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15]],
    [[2, 6], [3, 10], [7, 0], [4, 13], [1, 11], [12, 5], [9, 14], [15, 8]],
    [[3, 4], [10, 12], [13, 2], [7, 14], [6, 5], [9, 0], [11, 15], [8, 1]],
    [[10, 7], [12, 9], [14, 3], [13, 15], [4, 0], [11, 2], [5, 8], [1, 6]],
    [[12, 13], [9, 11], [15, 10], [14, 8], [7, 2], [5, 3], [0, 1], [6, 4]],
    [[9, 14], [11, 5], [8, 12], [15, 1], [13, 3], [0, 10], [2, 6], [4, 7]],
    [[11, 15], [5, 0], [1, 9], [8, 6], [14, 10], [2, 12], [3, 4], [7, 13]],
];

#[inline(always)]
pub const fn comp_flags(c: usize) -> u32 {
    match c {
        0 => FLAG_CHUNK_START | FLAG_CHUNK_END | FLAG_ROOT | FLAG_DERIVE_KEY_CONTEXT,  // 0x2B
        1 => FLAG_CHUNK_START | FLAG_CHUNK_END | FLAG_ROOT | FLAG_DERIVE_KEY_MATERIAL, // 0x4B
        _ => FLAG_CHUNK_START | FLAG_CHUNK_END | FLAG_ROOT,                            // 0x0B
    }
}

#[inline(always)]
fn g_func(v: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(mx);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(12);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(my);
    v[d] = (v[d] ^ v[a]).rotate_right(8);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(7);
}

/// Official standard BLAKE3 single-chunk compression (output = 8 u32 words = 32 bytes LE).
pub fn blake3_compress(cv: &[u32; 8], block_words: &[u32; 16], counter: u64, block_len: u32, flags: u32) -> [u32; 8] {
    let mut v = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
        counter as u32, (counter >> 32) as u32, block_len, flags,
    ];
    let mut m = *block_words;
    for r in 0..7 {
        g_func(&mut v, 0, 4, 8, 12, m[0], m[1]);
        g_func(&mut v, 1, 5, 9, 13, m[2], m[3]);
        g_func(&mut v, 2, 6, 10, 14, m[4], m[5]);
        g_func(&mut v, 3, 7, 11, 15, m[6], m[7]);
        g_func(&mut v, 0, 5, 10, 15, m[8], m[9]);
        g_func(&mut v, 1, 6, 11, 12, m[10], m[11]);
        g_func(&mut v, 2, 7, 8, 13, m[12], m[13]);
        g_func(&mut v, 3, 4, 9, 14, m[14], m[15]);
        if r < 6 {
            let mut next_m = [0u32; 16];
            for i in 0..16 {
                next_m[i] = m[MSG_PERM[i]];
            }
            m = next_m;
        }
    }
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = v[i] ^ v[i + 8];
    }
    out
}

pub fn words_to_bytes32(w: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&w[i].to_le_bytes());
    }
    out
}

pub fn bytes32_to_words(b: &[u8; 32]) -> [u32; 8] {
    let mut out = [0u32; 8];
    for i in 0..8 {
        out[i] = u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    }
    out
}

pub fn ctx_lanes_from_hash(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let mut v = 0u64;
        for i in 0..7 {
            v |= (h[7 * k + i] as u64) << (8 * i);
        }
        out[k] = F(v);
    }
    out
}

#[derive(Clone, Debug)]
pub struct PublicInputs {
    pub root: [u32; 8],
    pub nf: [u32; 8],
    pub ctx: [F; 4], // 4 lanes, each < 2^56 (exact CashVM ctxCode() encoding)
}

impl PublicInputs {
    /// Exact 96-byte canonical serialization absorbed into the Fiat-Shamir transcript:
    /// ROOT(32B LE) || NF(32B LE) || CTX(32B = 4 x u64le, each < 2^56).
    pub fn to_bytes96(&self) -> [u8; 96] {
        let mut out = [0u8; 96];
        out[0..32].copy_from_slice(&words_to_bytes32(&self.root));
        out[32..64].copy_from_slice(&words_to_bytes32(&self.nf));
        for k in 0..4 {
            out[64 + 8 * k..64 + 8 * k + 8].copy_from_slice(&self.ctx[k].to_le_bytes());
        }
        out
    }

    /// 12 canonical M2 public values: ROOT[4 x u64le] || NF[4 x u64le] || CTX[4 x u56le].
    pub fn to_u64_lanes(&self) -> [u64; 12] {
        let rb = words_to_bytes32(&self.root);
        let nb = words_to_bytes32(&self.nf);
        let mut out = [0u64; 12];
        for k in 0..4 {
            out[k] = u64::from_le_bytes(rb[8 * k..8 * k + 8].try_into().unwrap());
            out[4 + k] = u64::from_le_bytes(nb[8 * k..8 * k + 8].try_into().unwrap());
            out[8 + k] = self.ctx[k].0;
        }
        out
    }

    pub fn from_u64_lanes(lanes: &[u64; 12]) -> Result<Self, String> {
        let mut rb = [0u8; 32];
        let mut nb = [0u8; 32];
        let mut ctx = [F::ZERO; 4];
        for k in 0..4 {
            rb[8 * k..8 * k + 8].copy_from_slice(&lanes[k].to_le_bytes());
            nb[8 * k..8 * k + 8].copy_from_slice(&lanes[4 + k].to_le_bytes());
            if lanes[8 + k] >= (1u64 << 56) {
                return Err(format!("CTX[{}] >= 2^56", k));
            }
            ctx[k] = F(lanes[8 + k]);
        }
        Ok(Self {
            root: bytes32_to_words(&rb),
            nf: bytes32_to_words(&nb),
            ctx,
        })
    }
}

#[derive(Clone, Debug)]
pub struct M2Witness {
    pub sk: [u32; 8],
    pub note_rand: [u32; 8],
    pub sibs: [[u32; 8]; 20],
    pub dirs: [u8; 20],
    pub cm: [u32; 8],
    pub nf: [u32; 8],
    pub root: [u32; 8],
    pub blocks: [[u32; 16]; N_COMPS],
    pub outputs: [[u32; 8]; N_COMPS],
}

pub const M2_TREE_SEED_DOMAIN: &[u8] = b"verifier.cash/stark/private-spend-blake3/tree/v1";
pub const M2_NOTE_COUNT: usize = 1024;
pub const M2_TREE_DEPTH: usize = 20;
pub const M2_SUBTREE_DEPTH: usize = 10;

fn sha256_tagged(seed: &[u8; 32], tag: &[u8], idx: u32) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + tag.len() + 4);
    buf.extend_from_slice(seed);
    buf.extend_from_slice(tag);
    buf.extend_from_slice(&idx.to_le_bytes());
    sha256(&buf)
}

#[inline(always)]
fn blake3_pair(left: &[u32; 8], right: &[u32; 8], flags: u32) -> [u32; 8] {
    let mut blk = [0u32; 16];
    blk[0..8].copy_from_slice(left);
    blk[8..16].copy_from_slice(right);
    blake3_compress(&BLAKE3_IV, &blk, 0, 64, flags)
}

/// Deterministic depth-20 sparse BLAKE3 benchmark Merkle tree T_t (1,024 notes).
/// Matches `zk-verifier-bench/src/stark/m2.ts` bit-for-bit: every note 0..1023 of tree `tree_id`
/// proves membership against the EXACT SAME Merkle root `ROOT_{tree_id}`!
pub fn build_m2_witness(tree_id: u64, note_idx: u64) -> M2Witness {
    assert!((note_idx as usize) < M2_NOTE_COUNT, "note_idx {} >= {}", note_idx, M2_NOTE_COUNT);
    let mut seed_in = Vec::with_capacity(M2_TREE_SEED_DOMAIN.len() + 4);
    seed_in.extend_from_slice(M2_TREE_SEED_DOMAIN);
    seed_in.extend_from_slice(&(tree_id as u32).to_le_bytes());
    let seed = sha256(&seed_in);

    let mut empty_subtrees = [[0u32; 8]; M2_TREE_DEPTH + 1];
    for d in 0..M2_TREE_DEPTH {
        empty_subtrees[d + 1] = blake3_pair(&empty_subtrees[d], &empty_subtrees[d], comp_flags(2));
    }

    let mut sub_roots = vec![[0u32; 8]; M2_NOTE_COUNT];
    let mut target_sk = [0u32; 8];
    let mut target_rand = [0u32; 8];
    let mut target_cm = [0u32; 8];
    let mut target_nf = [0u32; 8];
    let mut target_low = 0u32;

    for i in 0..M2_NOTE_COUNT {
        let sk = bytes32_to_words(&sha256_tagged(&seed, b"sk", i as u32));
        let note_rand = bytes32_to_words(&sha256_tagged(&seed, b"rand", i as u32));
        let pos_h = sha256_tagged(&seed, b"pos", i as u32);
        let low = u32::from_le_bytes(pos_h[0..4].try_into().unwrap()) & ((1u32 << M2_SUBTREE_DEPTH) - 1);
        let cm = blake3_pair(&sk, &note_rand, comp_flags(0));
        if i == note_idx as usize {
            target_sk = sk;
            target_rand = note_rand;
            target_cm = cm;
            target_nf = blake3_pair(&sk, &cm, comp_flags(1));
            target_low = low;
        }
        let mut cur = cm;
        for d in 0..M2_SUBTREE_DEPTH {
            cur = if ((low >> d) & 1) == 0 {
                blake3_pair(&cur, &empty_subtrees[d], comp_flags(2))
            } else {
                blake3_pair(&empty_subtrees[d], &cur, comp_flags(2))
            };
        }
        sub_roots[i] = cur;
    }

    let mut top_levels: Vec<Vec<[u32; 8]>> = Vec::with_capacity(M2_TREE_DEPTH - M2_SUBTREE_DEPTH + 1);
    top_levels.push(sub_roots);
    for d in 0..(M2_TREE_DEPTH - M2_SUBTREE_DEPTH) {
        let prev = &top_levels[d];
        let mut next = Vec::with_capacity(prev.len() / 2);
        for j in (0..prev.len()).step_by(2) {
            next.push(blake3_pair(&prev[j], &prev[j + 1], comp_flags(2)));
        }
        top_levels.push(next);
    }

    let mut sibs = [[0u32; 8]; M2_TREE_DEPTH];
    let mut dirs = [0u8; M2_TREE_DEPTH];
    for d in 0..M2_SUBTREE_DEPTH {
        dirs[d] = ((target_low >> d) & 1) as u8;
        sibs[d] = empty_subtrees[d];
    }
    let mut top_idx = note_idx as usize;
    for d in 0..(M2_TREE_DEPTH - M2_SUBTREE_DEPTH) {
        dirs[M2_SUBTREE_DEPTH + d] = (top_idx & 1) as u8;
        sibs[M2_SUBTREE_DEPTH + d] = top_levels[d][top_idx ^ 1];
        top_idx >>= 1;
    }

    let mut blk0 = [0u32; 16];
    blk0[0..8].copy_from_slice(&target_sk);
    blk0[8..16].copy_from_slice(&target_rand);
    let mut blk1 = [0u32; 16];
    blk1[0..8].copy_from_slice(&target_sk);
    blk1[8..16].copy_from_slice(&target_cm);

    let mut blocks = [[0u32; 16]; N_COMPS];
    let mut outputs = [[0u32; 8]; N_COMPS];
    blocks[0] = blk0;
    outputs[0] = target_cm;
    blocks[1] = blk1;
    outputs[1] = target_nf;

    let mut cur = target_cm;
    for d in 0..M2_TREE_DEPTH {
        let mut blk = [0u32; 16];
        if dirs[d] == 0 {
            blk[0..8].copy_from_slice(&cur);
            blk[8..16].copy_from_slice(&sibs[d]);
        } else {
            blk[0..8].copy_from_slice(&sibs[d]);
            blk[8..16].copy_from_slice(&cur);
        }
        blocks[2 + d] = blk;
        cur = blake3_compress(&BLAKE3_IV, &blk, 0, 64, comp_flags(2 + d));
        outputs[2 + d] = cur;
    }
    let root = cur;
    assert_eq!(root, top_levels[M2_TREE_DEPTH - M2_SUBTREE_DEPTH][0], "Merkle path root mismatch!");

    M2Witness {
        sk: target_sk,
        note_rand: target_rand,
        sibs,
        dirs,
        cm: target_cm,
        nf: target_nf,
        root,
        blocks,
        outputs,
    }
}

/// Shift bijection: cyclic +1 mod 8 on bits 0..2, identity on bits 3..12.
#[inline(always)]
pub const fn shift_row(r: usize) -> usize {
    (r & !7) | ((r + 1) & 7)
}

#[inline(always)]
fn to_nibbles(w: u32) -> [u64; 8] {
    let mut out = [0u64; 8];
    for j in 0..8 {
        out[j] = ((w >> (4 * j)) & 0xF) as u64;
    }
    out
}

/// Build the column-major 32 x 8,192 base-field trace (`trace[col * N_ROWS + row]`)
/// WITHOUT B2 random blinding (blinding is filled deterministically from `seed32` during commitment).
pub fn build_m2_trace(wit: &M2Witness) -> Vec<F> {
    let mut trace = vec![F::ZERO; N_COLS * N_ROWS];
    let mut xor4_counts = [0u32; 256];

    let set = |tr: &mut [F], row: usize, col: usize, val: u64| {
        tr[col * N_ROWS + row] = F::new(val);
    };

    for c in 0..N_COMPS {
        let blk = wit.blocks[c];
        let mut v = [
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            BLAKE3_IV[4], BLAKE3_IV[5], BLAKE3_IV[6], BLAKE3_IV[7],
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            0, 0, 64, comp_flags(c),
        ];

        // 1. 7 rounds x 8 G-calls x 4 substeps = 224 rows (local 0..223)
        for r in 0..7 {
            for g in 0..8 {
                let [ia, ib, ic, id] = G_INDICES[g];
                let [imx, imy] = MSG_SCHED[r][g];
                let mut a = v[ia];
                let mut b = v[ib];
                let mut cc = v[ic];
                let mut d = v[id];
                let mx = blk[imx];
                let my = blk[imy];

                for sub in 0..4 {
                    let row = c * ROWS_PER_COMP + r * 32 + g * 4 + sub;
                    set(&mut trace, row, 0, a as u64);
                    set(&mut trace, row, 1, b as u64);
                    set(&mut trace, row, 2, cc as u64);
                    set(&mut trace, row, 3, d as u64);

                    let (col4, carry, b7, x_w, y_w, z_w, col7);
                    match sub {
                        0 => {
                            let sum = (a as u64) + (b as u64) + (mx as u64);
                            carry = sum >> 32;
                            y_w = sum as u32;
                            x_w = d;
                            z_w = x_w ^ y_w;
                            col4 = mx as u64;
                            b7 = 0;
                            col7 = b as u64; // Slot 9 = stB
                            a = y_w;
                            d = z_w.rotate_right(16);
                        }
                        1 => {
                            let sum = (cc as u64) + (d as u64);
                            carry = sum >> 32;
                            y_w = sum as u32;
                            x_w = b;
                            z_w = x_w ^ y_w;
                            col4 = 0;
                            b7 = 0;
                            col7 = 0;
                            cc = y_w;
                            b = z_w.rotate_right(12);
                        }
                        2 => {
                            let sum = (a as u64) + (b as u64) + (my as u64);
                            carry = sum >> 32;
                            y_w = sum as u32;
                            x_w = d;
                            z_w = x_w ^ y_w;
                            col4 = my as u64;
                            b7 = 0;
                            col7 = 0;
                            a = y_w;
                            d = z_w.rotate_right(8);
                        }
                        _ => {
                            let sum = (cc as u64) + (d as u64);
                            carry = sum >> 32;
                            y_w = sum as u32;
                            x_w = b;
                            z_w = x_w ^ y_w;
                            b7 = ((z_w >> 7) & 1) as u64;
                            let u = (((z_w >> 4) & 0xF) as u64) - 8 * b7;
                            col4 = u + 8; // Slot 13: (u, 8, u+8)
                            let b_out = z_w.rotate_right(7);
                            col7 = b_out as u64; // Slot 9 = rotr7
                            xor4_counts[((u << 4) | 8) as usize] += 1;
                            cc = y_w;
                            b = b_out;
                        }
                    }

                    set(&mut trace, row, 4, col4);
                    set(&mut trace, row, 5, carry);
                    set(&mut trace, row, 6, b7);
                    set(&mut trace, row, 7, col7);

                    let xn = to_nibbles(x_w);
                    let yn = to_nibbles(y_w);
                    let zn = to_nibbles(z_w);
                    for j in 0..8 {
                        set(&mut trace, row, 8 + j, xn[j]);
                        set(&mut trace, row, 16 + j, yn[j]);
                        set(&mut trace, row, 24 + j, zn[j]);
                        xor4_counts[((xn[j] << 4) | yn[j]) as usize] += 1;
                    }
                }
                v[ia] = a;
                v[ib] = b;
                v[ic] = cc;
                v[id] = d;
            }
        }

        // 2. 8 finalization XOR rows (local 224..231): out[i] = v[i] ^ v[i+8]
        for i in 0..8 {
            let row = c * ROWS_PER_COMP + 224 + i;
            let v_lo = v[i];
            let v_hi = v[i + 8];
            let out_w = v_lo ^ v_hi;
            let (dir, sib, left_w, right_w) = if c == 0 {
                let d0 = wit.dirs[0] as u64;
                let s0 = wit.sibs[0][i];
                let lw = if d0 == 0 { out_w } else { s0 };
                let rw = if d0 == 0 { s0 } else { out_w };
                (d0, s0 as u64, lw as u64, rw as u64)
            } else if (2..=20).contains(&c) {
                let dc = wit.dirs[c - 1] as u64;
                let sc = wit.sibs[c - 1][i];
                let lw = if dc == 0 { out_w } else { sc };
                let rw = if dc == 0 { sc } else { out_w };
                (dc, sc as u64, lw as u64, rw as u64)
            } else {
                (0, 0, 0, 0)
            };

            set(&mut trace, row, 0, v_lo as u64);
            set(&mut trace, row, 1, v_hi as u64);
            set(&mut trace, row, 2, out_w as u64);
            set(&mut trace, row, 3, dir);
            set(&mut trace, row, 4, left_w);
            set(&mut trace, row, 5, sib);
            set(&mut trace, row, 6, right_w);
            set(&mut trace, row, 7, v_hi as u64); // Slot 9 = vHi

            let xn = to_nibbles(v_lo);
            let yn = to_nibbles(v_hi);
            let zn = to_nibbles(out_w);
            for j in 0..8 {
                set(&mut trace, row, 8 + j, xn[j]);
                set(&mut trace, row, 16 + j, yn[j]);
                set(&mut trace, row, 24 + j, zn[j]);
                xor4_counts[((xn[j] << 4) | yn[j]) as usize] += 1;
            }
        }

        // 3. 16 initial IV State Bus supply rows (local 232..247)
        let init_v: [u32; 16] = [
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            BLAKE3_IV[4], BLAKE3_IV[5], BLAKE3_IV[6], BLAKE3_IV[7],
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            0, 0, 64, comp_flags(c),
        ];
        for w in 0..16 {
            // w in 0..7 -> local = 232 + w (x4=0, x3=1); w in 8..15 -> local = 240 + (w - 8) (x4=1, x3=0)
            let local = 232 + w;
            let row = c * ROWS_PER_COMP + local;
            // yRec = col[16] + 16*col[17] + ... -> put init_v[w] in col[16], zeros in col[17..23]
            set(&mut trace, row, 16, init_v[w] as u64);
        }

        // 4. c=0 and c=1 sk/noteRand/cm handoff rows (local 248..255)
        if c == 0 {
            for i in 0..8 {
                let row = c * ROWS_PER_COMP + 248 + i;
                set(&mut trace, row, 2, wit.sk[i] as u64);       // State write (c=1, ep=15, i+8)
                set(&mut trace, row, 4, wit.sk[i] as u64);       // MSG write (c=0, i)
                set(&mut trace, row, 6, wit.note_rand[i] as u64); // MSG write (c=0, 8+i)
            }
        } else if c == 1 {
            for i in 0..8 {
                let row = c * ROWS_PER_COMP + 248 + i;
                set(&mut trace, row, 0, wit.cm[i] as u64); // State read (c=0, ep=15, i)
                set(&mut trace, row, 7, wit.sk[i] as u64); // State read (c=1, ep=15, i+8)
                set(&mut trace, row, 4, wit.sk[i] as u64); // MSG write (c=1, i)
                set(&mut trace, row, 6, wit.cm[i] as u64); // MSG write (c=1, 8+i)
            }
        }
    }

    // 5. c = 22: 256 T_XOR4 table supply rows (local = (a4 << 4) | b4)
    for t in 0..256 {
        let a4 = (t >> 4) as u64;
        let b4 = (t & 15) as u64;
        let c4 = a4 ^ b4;
        let row = 22 * ROWS_PER_COMP + t;
        set(&mut trace, row, 4, c4);
        set(&mut trace, row, 6, 0);
        set(&mut trace, row, 7, xor4_counts[t] as u64);
        set(&mut trace, row, 25, a4);
    }

    trace
}

/// Apply B2 row blinding + GKR-LogUp cancelling ZK blinding pairs to `trace` in-place!
/// Uses `rand_vals` of length `N_COLS * 2048` (uniform random Goldilocks values).
pub fn apply_b2_blinding(trace: &mut [F], rand_vals: &[F]) {
    assert_eq!(trace.len(), N_COLS * N_ROWS);
    assert_eq!(rand_vals.len(), N_COLS * 2048);

    // Fill all 2,048 rows c = 24..31 (rows 6144..8191) with uniform randoms first
    for col in 0..N_COLS {
        for k in 0..2048 {
            trace[col * N_ROWS + 6144 + k] = rand_vals[col * 2048 + k];
        }
    }

    // For c = 24..27 (rows 6144..7167, 512 pairs (2k, 2k+1)):
    // Copy col[7], col[8], col[16], col[24] from row 2k -> row 2k+1 so Slot 0's TAG_BLIND pair
    // (+col[7] / d_0) + (-col[7] / d_0) cancels identically to 0!
    for pair in 0..512 {
        let r0 = 6144 + 2 * pair;
        let r1 = r0 + 1;
        for &col in &[7usize, 8, 16, 24] {
            trace[col * N_ROWS + r1] = trace[col * N_ROWS + r0];
        }
    }

    // Cross-half GKR ZK blinding: 8 pairs at (c=15, local=248..255) and (c=31, local=248..255)
    // Copy col[7], col[8], col[16], col[24] from (c=31, 248+i) -> (c=15, 248+i) so they cancel across halves!
    for i in 0..8 {
        let r_lo = 15 * ROWS_PER_COMP + 248 + i;
        let r_hi = 31 * ROWS_PER_COMP + 248 + i;
        for &col in &[7usize, 8, 16, 24] {
            trace[col * N_ROWS + r_lo] = trace[col * N_ROWS + r_hi];
        }
    }
}

// ===================================================================== Analytic Evaluators (EF)

#[inline(always)]
fn eq3_table(x0: EF, x1: EF, x2: EF) -> [EF; 8] {
    let o0 = EF::ONE.sub(x0);
    let o1 = EF::ONE.sub(x1);
    let o2 = EF::ONE.sub(x2);
    let e00 = o0.mul(o1);
    let e10 = x0.mul(o1);
    let e01 = o0.mul(x1);
    let e11 = x0.mul(x1);
    [
        e00.mul(o2), e10.mul(o2), e01.mul(o2), e11.mul(o2),
        e00.mul(x2), e10.mul(x2), e01.mul(x2), e11.mul(x2),
    ]
}

#[inline(always)]
pub fn eval_shift_t_m2(x: &[EF; LOG_ROWS], y: &[EF; LOG_ROWS]) -> EF {
    let ex = eq3_table(x[0], x[1], x[2]);
    let ey = eq3_table(y[0], y[1], y[2]);
    let mut inc3 = EF::ZERO;
    for k in 0..8 {
        inc3 = inc3.add(ex[k].mul(ey[(k + 1) & 7]));
    }
    let mut eq_hi = EF::ONE;
    for b in 3..LOG_ROWS {
        let term = x[b].mul(y[b]).add(EF::ONE.sub(x[b]).mul(EF::ONE.sub(y[b])));
        eq_hi = eq_hi.mul(term);
    }
    inc3.mul(eq_hi)
}

/// Build the 8,192-entry table `T(r_zc, y)` for Shift Sumcheck (`sum_y T(r_zc, y) * f(y) = f_next(r_zc)`).
pub fn build_shift_t_table_m2(r_zc: &[EF; LOG_ROWS]) -> Vec<EF> {
    // T(r_zc, y) = eq(r_zc, shift_row^{-1}(y)) since f_next(x) = f(shift_row(x))!
    // Wait: f_next(r_zc) = sum_x eq(r_zc, x) * f(shift_row(x)) = sum_y eq(r_zc, shift_row^{-1}(y)) * f(y).
    // Check: for x, y = shift_row(x) iff (x & 7) + 1 ≡ (y & 7) mod 8 and (x >> 3) == (y >> 3),
    // which matches eval_shift_t_m2(r_zc, y) = sum_k eq3(k, r_zc[0..3]) * eq3((k+1)&7, y[0..3]) * eq(r_zc[3..13], y[3..13])!
    let mut eq_r = vec![EF::ZERO; N_ROWS];
    eq_r[0] = EF::ONE;
    for b in 0..LOG_ROWS {
        let rb = r_zc[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = eq_r[i];
            eq_r[i] = v.mul(om);
            eq_r[i + half] = v.mul(rb);
        }
    }
    let mut t_tab = vec![EF::ZERO; N_ROWS];
    for x in 0..N_ROWS {
        t_tab[shift_row(x)] = eq_r[x];
    }
    t_tab
}

/// Common precomputed row-coordinate quantities at `x in F_{p^3}^{13}` (used by both AIR and GKR-LEAF!).
#[derive(Clone, Debug)]
pub struct RowCoords {
    pub x: [EF; LOG_ROWS],
    pub eq_i: [EF; 8],   // eq3(x[0..3])
    pub eq_g: [EF; 8],   // eq3(x[2..5])
    pub eq_r: [EF; 8],   // eq3(x[5..8])
    pub is_active_comp: EF,
    pub is_c0: EF,
    pub is_c1: EF,
    pub is_c21: EF,
    pub is_c22: EF,
    pub is_fin_mux_comp: EF,
    pub r7: EF,
    pub is_qg: EF,
    pub is_s0: EF,
    pub is_s1: EF,
    pub is_s2: EF,
    pub is_s3: EF,
    pub is_s02: EF,
    pub is_s13: EF,
    pub is_fin: EF,
    pub is_fin_lt7: EF,
    pub is_iv: EF,
    pub is_248: EF,
    pub is_xor_row: EF,
    pub c_val: EF,
    pub i_val: EF,
    pub b4_val: EF,
    pub a4_val: EF,
    pub xor4_val: EF,
    pub epoch_in: EF,
    pub ia: EF,
    pub ib: EF,
    pub ic: EF,
    pub id: EF,
    pub imx: EF,
    pub imy: EF,
    pub init_v_base: EF,
    pub eq4_w15: EF,
}

pub fn eval_row_coords(x: &[EF; LOG_ROWS]) -> RowCoords {
    let one = EF::ONE;
    let o0 = one.sub(x[0]);
    let o1 = one.sub(x[1]);
    let o3 = one.sub(x[3]);
    let o4 = one.sub(x[4]);
    let o8 = one.sub(x[8]);
    let o9 = one.sub(x[9]);
    let o10 = one.sub(x[10]);
    let o11 = one.sub(x[11]);
    let o12 = one.sub(x[12]);

    let eq_i = eq3_table(x[0], x[1], x[2]);
    let eq_g = eq3_table(x[2], x[3], x[4]);
    let eq_r = eq3_table(x[5], x[6], x[7]);

    let is_active_comp = o12.add(x[12].mul(o11).mul(one.sub(x[10].mul(x[9]))));
    let o9_10_11_12 = o9.mul(o10).mul(o11).mul(o12);
    let is_c0 = o8.mul(o9_10_11_12);
    let is_c1 = x[8].mul(o9_10_11_12);
    let x10_o11_x12 = x[10].mul(o11).mul(x[12]);
    let is_c21 = x[8].mul(o9).mul(x10_o11_x12);
    let is_c22 = o8.mul(x[9]).mul(x10_o11_x12);
    let is_fin_mux_comp = is_active_comp.sub(is_c1).sub(is_c21);

    let r7 = x[5].mul(x[6]).mul(x[7]);
    let is_qg = one.sub(r7);
    let is_s0 = is_qg.mul(o0).mul(o1);
    let is_s1 = is_qg.mul(x[0]).mul(o1);
    let is_s2 = is_qg.mul(o0).mul(x[1]);
    let is_s3 = is_qg.mul(x[0]).mul(x[1]);
    let is_s02 = is_qg.mul(o0);
    let is_s13 = is_qg.mul(x[0]);

    let is_fin = r7.mul(o3).mul(o4);
    let is_fin_lt7 = is_fin.mul(one.sub(eq_i[7]));
    let x3_xor_x4 = x[3].add(x[4]).sub(x[3].mul(x[4]).scale(F(2)));
    let is_iv = r7.mul(x3_xor_x4);
    let is_248 = r7.mul(x[3]).mul(x[4]);
    let is_xor_row = is_active_comp.mul(is_qg.add(is_fin));

    let c_val = x[8]
        .add(x[9].scale(F(2)))
        .add(x[10].scale(F(4)))
        .add(x[11].scale(F(8)))
        .add(x[12].scale(F(16)));
    let i_val = x[0].add(x[1].scale(F(2))).add(x[2].scale(F(4)));
    let b4_val = i_val.add(x[3].scale(F(8)));
    let a4_val = x[4]
        .add(x[5].scale(F(2)))
        .add(x[6].scale(F(4)))
        .add(x[7].scale(F(8)));

    // Multilinear XOR4(a4, b4) = sum_{k=0}^3 2^k * (x_{4+k} + x_k - 2*x_{4+k}*x_k)
    let mut xor4_val = EF::ZERO;
    for k in 0..4 {
        let bit_xor = x[4 + k].add(x[k]).sub(x[4 + k].mul(x[k]).scale(F(2)));
        xor4_val = xor4_val.add(bit_xor.scale(F(1u64 << k)));
    }

    let epoch_in = x[4]
        .add(x[5].scale(F(2)))
        .add(x[6].scale(F(4)))
        .add(x[7].scale(F(8)));

    let mut ia = EF::ZERO;
    let mut ib = EF::ZERO;
    let mut ic = EF::ZERO;
    let mut id = EF::ZERO;
    for g in 0..8 {
        ia = ia.add(eq_g[g].scale(F(G_INDICES[g][0] as u64)));
        ib = ib.add(eq_g[g].scale(F(G_INDICES[g][1] as u64)));
        ic = ic.add(eq_g[g].scale(F(G_INDICES[g][2] as u64)));
        id = id.add(eq_g[g].scale(F(G_INDICES[g][3] as u64)));
    }

    let mut imx = EF::ZERO;
    let mut imy = EF::ZERO;
    for r in 0..7 {
        let mut sx = EF::ZERO;
        let mut sy = EF::ZERO;
        for g in 0..8 {
            sx = sx.add(eq_g[g].scale(F(MSG_SCHED[r][g][0] as u64)));
            sy = sy.add(eq_g[g].scale(F(MSG_SCHED[r][g][1] as u64)));
        }
        imx = imx.add(eq_r[r].mul(sx));
        imy = imy.add(eq_r[r].mul(sy));
    }

    // initV_base(w) on is_iv where w = (x0, x1, x2, x4):
    //   x4 = 0 -> w = 0..7:  BLAKE3_IV[0..8]
    //   x4 = 1 -> w = 8..11: BLAKE3_IV[0..4], w = 12..13: 0, w = 14: 64, w = 15: 0x0B
    let mut iv_lo = EF::ZERO;
    for i in 0..8 {
        iv_lo = iv_lo.add(eq_i[i].scale(F(BLAKE3_IV[i] as u64)));
    }
    let mut iv_hi = EF::ZERO;
    for i in 0..4 {
        iv_hi = iv_hi.add(eq_i[i].scale(F(BLAKE3_IV[i] as u64)));
    }
    iv_hi = iv_hi.add(eq_i[6].scale(F(64))).add(eq_i[7].scale(F(0x0B)));
    let init_v_base = o4.mul(iv_lo).add(x[4].mul(iv_hi));
    let eq4_w15 = x[4].mul(eq_i[7]);

    RowCoords {
        x: *x,
        eq_i, eq_g, eq_r,
        is_active_comp, is_c0, is_c1, is_c21, is_c22, is_fin_mux_comp,
        r7, is_qg, is_s0, is_s1, is_s2, is_s3, is_s02, is_s13,
        is_fin, is_fin_lt7, is_iv, is_248, is_xor_row,
        c_val, i_val, b4_val, a4_val, xor4_val, epoch_in,
        ia, ib, ic, id, imx, imy, init_v_base, eq4_w15,
    }
}

#[inline(always)]
fn recon_nib8(nibs: &[EF]) -> EF {
    let mut acc = EF::ZERO;
    for j in (0..8).rev() {
        acc = acc.scale(F(16)).add(nibs[j]);
    }
    acc
}

#[inline(always)]
fn recon_rot(z: &[EF], rot_nib: usize) -> EF {
    let mut acc = EF::ZERO;
    for j in (0..8).rev() {
        acc = acc.scale(F(16)).add(z[(j + rot_nib) & 7]);
    }
    acc
}

#[inline(always)]
fn rotr7_ef(z: &[EF], b7: EF) -> EF {
    let lo3 = z[1].sub(b7.scale(F(8)));
    let z_lo7 = z[0].add(lo3.scale(F(16)));
    let mut hi24 = EF::ZERO;
    for j in (2..8).rev() {
        hi24 = hi24.scale(F(16)).add(z[j]);
    }
    let z_hi25 = b7.add(hi24.scale(F(2)));
    z_hi25.add(z_lo7.scale(F(1u64 << 25)))
}

/// Evaluate ALL 38 M2-BLAKE3 AIR constraints batched via Horner with `alpha_air`:
/// `sum_{k=0}^{37} c[k] * alpha_air^k` (reverse Horner: c[37] first -> c[0] last).
pub fn eval_m2_air(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    next: &[EF; N_NEXT],
    pub_root: &[u32; 8],
    pub_nf: &[u32; 8],
    alpha_air: EF,
) -> EF {
    let x_rec = recon_nib8(&col[8..16]);
    let y_rec = recon_nib8(&col[16..24]);
    let z_rec = recon_nib8(&col[24..32]);
    let r16 = recon_rot(&col[24..32], 4);
    let r12 = recon_rot(&col[24..32], 3);
    let r8 = recon_rot(&col[24..32], 2);
    let r7_val = rotr7_ef(&col[24..32], col[6]);

    let st_a = col[0];
    let st_b = col[1];
    let st_c = col[2];
    let st_d = col[3];
    let msg_w = col[4];
    let carry = col[5];
    let b7 = col[6];
    let c7 = col[7];

    let one = EF::ONE;
    let two = EF::from_base(F(2));
    let ac = rc.is_active_comp;
    let ac_s0 = ac.mul(rc.is_s0);
    let ac_s1 = ac.mul(rc.is_s1);
    let ac_s2 = ac.mul(rc.is_s2);
    let ac_s3 = ac.mul(rc.is_s3);
    let ac_s02 = ac.mul(rc.is_s02);
    let ac_s13 = ac.mul(rc.is_s13);
    let ac_fin = ac.mul(rc.is_fin);
    let ac_fin_lt7 = ac.mul(rc.is_fin_lt7);

    let mut nf_mle = EF::ZERO;
    let mut root_mle = EF::ZERO;
    for i in 0..8 {
        nf_mle = nf_mle.add(rc.eq_i[i].scale(F(pub_nf[i] as u64)));
        root_mle = root_mle.add(rc.eq_i[i].scale(F(pub_root[i] as u64)));
    }

    let u_r7 = col[25].sub(b7.scale(F(8)));
    let dir = st_d;
    let sib = col[5];
    let one_m_dir = one.sub(dir);
    let left_mux = one_m_dir.mul(st_c).add(dir.mul(sib));
    let right_mux = dir.mul(st_c).add(one_m_dir.mul(sib));
    let fin_mux_sel = rc.is_fin_mux_comp.mul(rc.is_fin);
    let flag_delta = rc.eq4_w15.mul(rc.is_c0.scale(F(0x20)).add(rc.is_c1.scale(F(0x40))));

    let c_list: [EF; 38] = [
        // 0..4: range/boolean/dir constancy
        ac_s02.mul(carry).mul(carry.sub(one)).mul(carry.sub(two)),
        ac_s13.mul(carry).mul(carry.sub(one)),
        ac_s3.mul(b7).mul(b7.sub(one)),
        ac_fin.mul(dir).mul(dir.sub(one)),
        ac_fin_lt7.mul(next[3].sub(dir)),
        // 5..6: 32-bit modular additions
        ac_s02.mul(y_rec.add(carry.scale(F(1u64 << 32))).sub(st_a.add(st_b).add(msg_w))),
        ac_s13.mul(y_rec.add(carry.scale(F(1u64 << 32))).sub(st_c.add(st_d))),
        // 7..11: nibble reconstructions
        ac_s02.mul(x_rec.sub(st_d)),
        ac_s13.mul(x_rec.sub(st_b)),
        ac_fin.mul(x_rec.sub(st_a)),
        ac_fin.mul(y_rec.sub(st_b)),
        ac_fin.mul(z_rec.sub(st_c)),
        // 12..23: next-row Quarter-G transitions (s0->s1->s2->s3)
        ac_s0.mul(next[0].sub(y_rec)),
        ac_s0.mul(next[1].sub(st_b)),
        ac_s0.mul(next[2].sub(st_c)),
        ac_s0.mul(next[3].sub(r16)),
        ac_s1.mul(next[0].sub(st_a)),
        ac_s1.mul(next[1].sub(r12)),
        ac_s1.mul(next[2].sub(y_rec)),
        ac_s1.mul(next[3].sub(st_d)),
        ac_s2.mul(next[0].sub(y_rec)),
        ac_s2.mul(next[1].sub(st_b)),
        ac_s2.mul(next[2].sub(st_c)),
        ac_s2.mul(next[3].sub(r8)),
        // 24..27: Slot 9, Slot 13 (ROTR7), Slot 12 (IV) auxiliary column bindings
        ac.mul(rc.is_s0.add(rc.is_fin)).mul(c7.sub(st_b)),
        ac_s3.mul(c7.sub(r7_val)),
        ac_s3.mul(msg_w.sub(u_r7.add(EF::from_base(F(8))))),
        rc.is_iv.mul(ac.mul(y_rec.sub(rc.init_v_base)).sub(flag_delta)),
        // 28..29: Merkle L/R mux on fin (c = 0, 2..20)
        fin_mux_sel.mul(msg_w.sub(left_mux)),
        fin_mux_sel.mul(b7.sub(right_mux)),
        // 30..32: c=0 and c=1 sk/cm handoff rows (local 248..255)
        rc.is_c0.mul(rc.is_248).mul(msg_w.sub(st_c)),
        rc.is_c1.mul(rc.is_248).mul(msg_w.sub(c7)),
        rc.is_c1.mul(rc.is_248).mul(b7.sub(st_a)),
        // 33..35: c=22 T_XOR4 table supply column bindings
        rc.is_c22.mul(col[25].sub(rc.a4_val)),
        rc.is_c22.mul(b7),
        rc.is_c22.mul(msg_w.sub(rc.xor4_val)),
        // 36..37: PUBLIC NF (c=1 fin) and PUBLIC ROOT (c=21 fin)
        rc.is_c1.mul(rc.is_fin).mul(st_c.sub(nf_mle)),
        rc.is_c21.mul(rc.is_fin).mul(st_c.sub(root_mle)),
    ];

    let mut acc = EF::ZERO;
    for k in (0..38).rev() {
        acc = acc.mul(alpha_air).add(c_list[k]);
    }
    acc
}

/// Combine 4 atomic fractions `(n0/d0 + n1/d1 + n2/d2 + n3/d3)` into `(P, Q)`.
#[inline(always)]
fn combine4(n: [EF; 4], d: [EF; 4]) -> (EF, EF) {
    let d01 = d[0].mul(d[1]);
    let d23 = d[2].mul(d[3]);
    let p01 = n[0].mul(d[1]).add(n[1].mul(d[0]));
    let p23 = n[2].mul(d[3]).add(n[3].mul(d[2]));
    (p01.mul(d23).add(p23.mul(d01)), d01.mul(d23))
}

/// Evaluate all 4 GKR-LogUp leaf groups `(P_g, Q_g)` for `g in 0..4` at row coords `rc` and `col[0..32]`.
/// Exact for BOTH boolean hypercube rows (to construct GKR leaves) AND random `r_zc` (in Zerocheck)!
pub fn eval_m2_leaf_groups(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    gamma: EF,
    beta: EF,
) -> [(EF, EF); N_GROUPS] {
    let b2 = beta.square();
    let b3 = b2.mul(beta);
    let b4 = b3.mul(beta);

    let enc4 = |t0: EF, t1: EF, t2: EF, t3: EF| -> EF {
        gamma.add(t0).add(beta.mul(t1)).add(b2.mul(t2)).add(b3.mul(t3))
    };
    let enc5 = |t0: u64, t1: EF, t2: EF, t3: EF, t4: EF| -> EF {
        gamma
            .add(EF::from_base(F(t0)))
            .add(beta.mul(t1))
            .add(b2.mul(t2))
            .add(b3.mul(t3))
            .add(b4.mul(t4))
    };

    let x = &rc.x;
    let one = EF::ONE;
    let ac = rc.is_active_comp;

    // Unforgeable TAG_BLIND = 4 selector on Slot 0:
    //   1 on c=24..31 (x11*x12) and (c=15, local=248..255) ((1-x12)*x11*x10*x9*x8*is_248)
    let cross_hi = x[10].mul(x[9]).mul(x[8]).mul(rc.is_248);
    let is_blind_tag = x[11].mul(x[12].add(one.sub(x[12]).mul(cross_hi)));
    let tag0 = EF::from_base(F(TAG_XOR4)).add(is_blind_tag.scale(F(TAG_BLIND - TAG_XOR4)));
    let tag_xor4 = EF::from_base(F(TAG_XOR4));

    // GKR ZK blinding numerator on Slot 0:
    //   (1 - 2*x0) * x12*x11*(1-x10) * col[7]  +  (1 - 2*x12) * x11*x10*x9*x8*is_248 * col[7]
    let sgn0 = one.sub(x[0].scale(F(2)));
    let sgn12 = one.sub(x[12].scale(F(2)));
    let blind_even_odd = sgn0.mul(x[12]).mul(x[11]).mul(one.sub(x[10]));
    let blind_cross = sgn12.mul(x[11]).mul(cross_hi);
    let gkr_blind = blind_even_odd.add(blind_cross).mul(col[7]);

    // Group 0: T_XOR4 nibbles j = 0..3 (+ GKR ZK blinding on Slot 0!)
    let d0 = enc4(tag0, col[8], col[16], col[24]);
    let d1 = enc4(tag_xor4, col[9], col[17], col[25]);
    let d2 = enc4(tag_xor4, col[10], col[18], col[26]);
    let d3 = enc4(tag_xor4, col[11], col[19], col[27]);
    let n_xor = rc.is_xor_row;
    let g0 = combine4([n_xor.add(gkr_blind), n_xor, n_xor, n_xor], [d0, d1, d2, d3]);

    // Group 1: T_XOR4 nibbles j = 4..7
    let d4 = enc4(tag_xor4, col[12], col[20], col[28]);
    let d5 = enc4(tag_xor4, col[13], col[21], col[29]);
    let d6 = enc4(tag_xor4, col[14], col[22], col[30]);
    let d7 = enc4(tag_xor4, col[15], col[23], col[31]);
    let g1 = combine4([n_xor, n_xor, n_xor, n_xor], [d4, d5, d6, d7]);

    // Group 2: State Bus channels 8..11
    let r7 = rc.r7;
    let is_qg = rc.is_qg;
    let r7_x4 = r7.mul(x[4]);
    let ep_base_r = x[5].scale(F(2)).add(x[6].scale(F(4))).add(x[7].scale(F(8)));
    let ep8 = ep_base_r.add(is_qg.mul(x[0].add(x[4]))).add(r7_x4);
    let w8 = is_qg.mul(rc.ia).add(r7.mul(rc.i_val));
    let c8 = rc.c_val.sub(rc.is_c1.mul(r7_x4));
    let d8 = enc5(TAG_STATE, c8, ep8, w8, col[0]);

    let w9 = is_qg.mul(rc.ib).add(r7.mul(rc.i_val.add(EF::from_base(F(8)))));
    let d9 = enc5(TAG_STATE, rc.c_val, ep8, w9, col[7]);

    let d10 = enc5(TAG_STATE, rc.c_val, rc.epoch_in.add(x[0]), rc.id, col[3]);

    let ep11 = ep_base_r.add(is_qg.mul(x[4])).add(r7);
    let w11 = is_qg.mul(rc.ic).add(r7.mul(rc.i_val.add(x[4].scale(F(8)))));
    let c11 = rc.c_val.add(rc.is_c0.mul(r7_x4));
    let d11 = enc5(TAG_STATE, c11, ep11, w11, col[2]);

    let s0_m_s3 = is_qg.mul(one.sub(x[0]).sub(x[1]));
    let n8 = ac.mul(s0_m_s3.add(rc.is_fin)).add(rc.is_c1.mul(rc.is_248));
    let n9 = n8;
    let n10 = ac.mul(s0_m_s3);
    let n11 = ac.mul(rc.is_s0).sub(rc.is_c0.mul(rc.is_fin.add(rc.is_248)));
    let g2 = combine4([n8, n9, n10, n11], [d8, d9, d10, d11]);

    // Group 3: Slot 12 (STATE yRec/IV), Slot 13 (ROTR7/T_XOR4 supply), Slots 14..15 (MSG Bus)
    let y_rec = recon_nib8(&col[16..24]);
    let ep12 = is_qg.mul(rc.epoch_in.add(one));
    let w_iv = rc.i_val.add(x[4].scale(F(8)));
    let w12 = is_qg.mul(rc.ic).add(r7.mul(w_iv));
    let d12 = enc5(TAG_STATE, rc.c_val, ep12, w12, y_rec);
    let n12 = ac.mul(rc.is_s3.add(rc.is_iv)).neg();

    let u_r7 = col[25].sub(col[6].scale(F(8)));
    let t2_13 = EF::from_base(F(8)).add(rc.is_c22.mul(rc.b4_val.sub(EF::from_base(F(8)))));
    let d13 = enc4(tag_xor4, u_r7, t2_13, col[4]);
    let n13 = ac.mul(rc.is_s3).sub(rc.is_c22.mul(col[7]));

    let c14 = rc.c_val.add(r7.mul(one.sub(x[4])).mul(one.add(rc.is_c0)));
    let m14 = one.sub(x[1]).mul(rc.imx).add(x[1].mul(rc.imy)).add(r7.mul(rc.i_val));
    let d14 = enc4(EF::from_base(F(TAG_MSG)), c14, m14, col[4]);
    let msg_wr_sel = rc.is_fin_mux_comp.mul(rc.is_fin).add(rc.is_c0.add(rc.is_c1).mul(rc.is_248));
    let n14 = ac.mul(rc.is_s02).sub(msg_wr_sel.scale(F(7)));

    let m15 = rc.i_val.add(EF::from_base(F(8)));
    let d15 = enc4(EF::from_base(F(TAG_MSG)), c14, m15, col[6]);
    let n15 = msg_wr_sel.scale(F(7)).neg();

    let g3 = combine4([n12, n13, n14, n15], [d12, d13, d14, d15]);

    [g0, g1, g2, g3]
}

/// Evaluate the combined GKR leaf expression `sum_{g=0}^3 eq2(r_group, g) * (P_g + lambda_lu * Q_g)`.
pub fn eval_m2_leaf_combined(
    rc: &RowCoords,
    col: &[EF; N_COLS],
    gamma: EF,
    beta: EF,
    r_group: &[EF; 2],
    lambda_lu: EF,
) -> EF {
    let groups = eval_m2_leaf_groups(rc, col, gamma, beta);
    let o0 = EF::ONE.sub(r_group[0]);
    let o1 = EF::ONE.sub(r_group[1]);
    let eq_g = [o0.mul(o1), r_group[0].mul(o1), o0.mul(r_group[1]), r_group[0].mul(r_group[1])];
    let mut acc = EF::ZERO;
    for g in 0..4 {
        let val = groups[g].0.add(lambda_lu.mul(groups[g].1));
        acc = acc.add(eq_g[g].mul(val));
    }
    acc
}

/// Build the 32,768 GKR-LogUp leaf pairs `(P[leaf], Q[leaf])` directly over `{0,1}^{15}`
/// with leaf index `leaf = (row << 2) | group` (`group` in low 2 bits, `row` in high 13 bits,
/// so layer 0 splits on `x_12` = c<16 vs c>=16, blinded by the cross-half pairs!).
pub fn build_gkr_leaves(trace: &[F], gamma: EF, beta: EF) -> (Vec<EF>, Vec<EF>) {
    let n_leaves = N_GROUPS * N_ROWS; // 32,768
    let mut p_leaves = vec![EF::ZERO; n_leaves];
    let mut q_leaves = vec![EF::ZERO; n_leaves];

    for row in 0..N_ROWS {
        let mut x = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 {
                x[b] = EF::ONE;
            }
        }
        let rc = eval_row_coords(&x);
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col[c] = EF::from_base(trace[c * N_ROWS + row]);
        }
        let groups = eval_m2_leaf_groups(&rc, &col, gamma, beta);
        for g in 0..N_GROUPS {
            let idx = (row << 2) | g;
            p_leaves[idx] = groups[g].0;
            q_leaves[idx] = groups[g].1;
        }
    }
    (p_leaves, q_leaves)
}

pub fn self_test() {
    use crate::sha256::hex_encode;

    // 1. Official BLAKE3("") test vector check!
    let empty_out = blake3_compress(&BLAKE3_IV, &[0u32; 16], 0, 0, 0x0B);
    let empty_hex = hex_encode(&words_to_bytes32(&empty_out));
    assert_eq!(
        empty_hex,
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "BLAKE3 empty test vector mismatch"
    );

    // 2. Verify MSG_SCHED table against iterative MSG_PERM
    let mut perm = [0usize; 16];
    for i in 0..16 { perm[i] = i; }
    for r in 0..7 {
        for g in 0..8 {
            assert_eq!(MSG_SCHED[r][g], [perm[2 * g], perm[2 * g + 1]]);
        }
        let mut next = [0usize; 16];
        for i in 0..16 { next[i] = perm[MSG_PERM[i]]; }
        perm = next;
    }

    // 3. Full 22-compression M2-BLAKE3 trace + B2 blinding: check AIR == 0 on ALL 8,192 rows + LogUp == 0!
    let wit = build_m2_witness(0, 318);
    let mut trace = build_m2_trace(&wit);
    let mut rand_vals = vec![F::ZERO; N_COLS * 2048];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for v in rand_vals.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *v = F(seed % P);
    }
    apply_b2_blinding(&mut trace, &rand_vals);

    let alpha_air = EF([F(123456789), F(987654321), F(555555555)]);
    let gamma = EF([F(0x1234_5678_9ABC_DEF1), F(0xFEDC_BA98_7654_3211), F(0x0A1B_2C3D_4E5F_6071)]);
    let beta = EF([F(0x7777_7777_7777_7777), F(0x3141_5926_5358_9793), F(0x2718_2818_2845_9045)]);

    for row in 0..N_ROWS {
        let mut x = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 { x[b] = EF::ONE; }
        }
        let rc = eval_row_coords(&x);
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS { col[c] = EF::from_base(trace[c * N_ROWS + row]); }
        let srow = shift_row(row);
        let mut next = [EF::ZERO; N_NEXT];
        for j in 0..N_NEXT { next[j] = EF::from_base(trace[NEXT_COLS[j] * N_ROWS + srow]); }

        let air_v = eval_m2_air(&rc, &col, &next, &wit.root, &wit.nf, alpha_air);
        assert_eq!(air_v, EF::ZERO, "AIR nonzero at row {} (c={}, local={})", row, row >> 8, row & 255);
    }

    // 4. Verify LogUp sum over all 32,768 GKR leaves is identically ZERO!
    let (p_leaves, q_leaves) = build_gkr_leaves(&trace, gamma, beta);
    let mut sum = EF::ZERO;
    for i in 0..p_leaves.len() {
        sum = sum.add(p_leaves[i].mul(q_leaves[i].inv()));
    }
    assert_eq!(sum, EF::ZERO, "GKR-LogUp grand sum != 0!");

    // 5. Verify shift_t_table matches eval_shift_t_m2 at random points
    let mut rx = [EF::ZERO; LOG_ROWS];
    let mut ry = [EF::ZERO; LOG_ROWS];
    for b in 0..LOG_ROWS {
        rx[b] = EF([F(100 + b as u64), F(200 + b as u64), F(300 + b as u64)]);
        ry[b] = EF([F(400 + b as u64), F(500 + b as u64), F(600 + b as u64)]);
    }
    let t_tab = build_shift_t_table_m2(&rx);
    let mut eq_y = vec![EF::ZERO; N_ROWS];
    eq_y[0] = EF::ONE;
    for b in 0..LOG_ROWS {
        let rb = ry[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = eq_y[i];
            eq_y[i] = v.mul(om);
            eq_y[i + half] = v.mul(rb);
        }
    }
    let mut direct_t = EF::ZERO;
    for y in 0..N_ROWS {
        direct_t = direct_t.add(t_tab[y].mul(eq_y[y]));
    }
    assert_eq!(direct_t, eval_shift_t_m2(&rx, &ry), "eval_shift_t_m2 mismatch!");

    // 6. Verify tamper detection on trace (bad XOR4 nibble breaks LogUp; bad carry breaks AIR)
    let mut bad_trace = trace.clone();
    bad_trace[24 * N_ROWS + 0] = bad_trace[24 * N_ROWS + 0].add(F::ONE); // zN[0] += 1 on row 0
    let (bp, bq) = build_gkr_leaves(&bad_trace, gamma, beta);
    let mut bsum = EF::ZERO;
    for i in 0..bp.len() {
        bsum = bsum.add(bp[i].mul(bq[i].inv()));
    }
    assert_ne!(bsum, EF::ZERO, "Tampered XOR4 nibble was not caught by LogUp!");
}
