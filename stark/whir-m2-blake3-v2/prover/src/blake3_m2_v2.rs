#![allow(dead_code)]
//! 100% Hash-Only (Zero Poseidon2) M2-BLAKE3 v2 Depth-20 Merkle Private-Spend AIR & GKR4-LogUp Spec.
//!
//! Trace geometry:
//!   - N_ROWS = 2,048 (LOG_ROWS = 11), N_COLS = 64, N_NEXT = 0 (ZERO Shift Sumcheck!), DEG_ZC = 9
//!   - 64 rows per block (c = row >> 6 in 0..31, local = row & 63):
//!       * c = 0..21: 22 active BLAKE3 compressions:
//!           - local 0..55:  7 rounds x 8 Full-G rows (1 Full-G/row, dual-width [6,6,7,7,6]/[7,7,6,6,6])
//!                           local 0..3 read direct analytic BLAKE3_IV (zero IV supply rows!)
//!           - local 56..59: 4 finalization rows (2 output words/row, Merkle L/R mux, dir constancy bus,
//!                           c=0 cm->c=1 MSG handoff, c=1 public NF, c=21 public ROOT)
//!           - local 60..63: c=0 sk/note_rand MSG handoff; c=4..7 GKR TAG_BLIND rows (16 rows);
//!                           c=1..3,8..21 pure independent B2 random blinding rows (68 rows)
//!       * c = 22..23: 128 rows x 32 slots = 4,096 T_XOR6 table supply rows (100% analytic)
//!       * c = 24..31: 512 rows x 32 slots = 16,384 T_XOR7 table supply rows (100% analytic)
//!   - GKR4-LogUp: 32 atomic slots/row grouped into 8 groups of 4 -> 16,384 = 4^7 leaves,
//!     leaf = (group << 11) | row so all 4 Layer-0 quadrants contain all 16 GKR TAG_BLIND B2 rows!

use crate::field::{EF, F, P};
use crate::sha256::sha256;

pub const LOG_ROWS: usize = 11;
pub const N_ROWS: usize = 1 << LOG_ROWS; // 2,048
pub const LOG_COLS: usize = 6;
pub const N_COLS: usize = 1 << LOG_COLS; // 64
pub const N_NEXT: usize = 0;
pub const N_COMPS: usize = 22;
pub const ROWS_PER_COMP: usize = 64;
pub const N_GROUPS: usize = 8; // 8 GKR4 leaf groups per row -> 8 * 2,048 = 16,384 = 4^7 leaves
pub const DEG_ZC: usize = 9;
pub const N_AIR_CONSTRAINTS: usize = 29;

pub const INV_2_32: u64 = 0xFFFF_FFFE_0000_0002; // (2^32)^(-1) mod P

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

pub const TAG_XOR6: u64 = 1;
pub const TAG_XOR7: u64 = 2;
pub const TAG_STATE: u64 = 3;
pub const TAG_MSG: u64 = 4;
pub const TAG_BLIND: u64 = 5;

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
    pub ctx: [F; 4],
}

impl PublicInputs {
    pub fn to_bytes96(&self) -> [u8; 96] {
        let mut out = [0u8; 96];
        out[0..32].copy_from_slice(&words_to_bytes32(&self.root));
        out[32..64].copy_from_slice(&words_to_bytes32(&self.nf));
        for k in 0..4 {
            out[64 + 8 * k..64 + 8 * k + 8].copy_from_slice(&self.ctx[k].to_le_bytes());
        }
        out
    }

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

pub fn build_m2_witness(tree_id: u64, note_idx: u64) -> M2Witness {
    assert!((note_idx as usize) < M2_NOTE_COUNT);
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
    assert_eq!(root, top_levels[M2_TREE_DEPTH - M2_SUBTREE_DEPTH][0]);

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

/// Decompose u32 into Width A [6, 6, 7, 7, 6] limbs (bit offsets 0, 6, 12, 19, 26).
#[inline(always)]
fn split_width_a(w: u32) -> [u64; 5] {
    [
        (w & 0x3F) as u64,
        ((w >> 6) & 0x3F) as u64,
        ((w >> 12) & 0x7F) as u64,
        ((w >> 19) & 0x7F) as u64,
        ((w >> 26) & 0x3F) as u64,
    ]
}

/// Decompose u32 into Width B [7, 7, 6, 6, 6] limbs (bit offsets 0, 7, 14, 20, 26).
#[inline(always)]
fn split_width_b(w: u32) -> [u64; 5] {
    [
        (w & 0x7F) as u64,
        ((w >> 7) & 0x7F) as u64,
        ((w >> 14) & 0x3F) as u64,
        ((w >> 20) & 0x3F) as u64,
        ((w >> 26) & 0x3F) as u64,
    ]
}

/// Build the column-major 64 x 2,048 base-field trace (`trace[col * N_ROWS + row]`)
/// WITHOUT B2 random blinding (blinding is applied by `apply_b2_blinding`).
pub fn build_m2_v2_trace(wit: &M2Witness) -> Vec<F> {
    let mut trace = vec![F::ZERO; N_COLS * N_ROWS];
    let mut xor6_counts = vec![0u32; 4096];  // (a6 << 6) | b6
    let mut xor7_counts = vec![0u32; 16384]; // (a7 << 7) | b7

    let set = |tr: &mut [F], row: usize, col: usize, val: u64| {
        tr[col * N_ROWS + row] = F::new(val);
    };

    let mut rec_xor6 = |a: u64, b: u64| {
        debug_assert!(a < 64 && b < 64);
        xor6_counts[((a << 6) | b) as usize] += 1;
    };
    let mut rec_xor7 = |a: u64, b: u64| {
        debug_assert!(a < 128 && b < 128);
        xor7_counts[((a << 7) | b) as usize] += 1;
    };

    for c in 0..N_COMPS {
        let blk = wit.blocks[c];
        let mut v = [
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            BLAKE3_IV[4], BLAKE3_IV[5], BLAKE3_IV[6], BLAKE3_IV[7],
            BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
            0, 0, 64, comp_flags(c),
        ];

        // 1. 7 rounds x 8 Full-G rows = 56 rows (local 0..55)
        for r in 0..7 {
            for g in 0..8 {
                let row = c * ROWS_PER_COMP + r * 8 + g;
                let [ia, ib, ic, id] = G_INDICES[g];
                let [imx, imy] = MSG_SCHED[r][g];
                let a_in = v[ia];
                let b_in = v[ib];
                let c_in = v[ic];
                let d_in = v[id];
                let mx = blk[imx];
                let my = blk[imy];

                // Step 0 (ROTR16): a1 = a_in + b_in + mx; z0 = d_in ^ a1; d1 = ROTR16(z0)
                let a1 = a_in.wrapping_add(b_in).wrapping_add(mx);
                let z0 = d_in ^ a1;
                let d1 = z0.rotate_right(16);

                // Step 1 (ROTR12): c1 = c_in + d1; z1 = b_in ^ c1; b1 = ROTR12(z1)
                let c1 = c_in.wrapping_add(d1);
                let z1 = b_in ^ c1;
                let b1 = z1.rotate_right(12);

                // Step 2 (ROTR8): a2 = a1 + b1 + my; z2 = d1 ^ a2; d2 = ROTR8(z2)
                let a2 = a1.wrapping_add(b1).wrapping_add(my);
                let z2 = d1 ^ a2;
                let d2 = z2.rotate_right(8);

                // Step 3 (ROTR7): c2 = c1 + d2; z3 = b1 ^ c2; b2 = ROTR7(z3)
                let c2 = c1.wrapping_add(d2);
                let z3 = b1 ^ c2;
                let b2 = z3.rotate_right(7);

                let x0 = split_width_a(d_in);
                let y0 = split_width_a(a1);
                let z0_l = split_width_a(z0);
                let x1 = split_width_a(b_in);
                let y1 = split_width_a(c1);
                let z1_l = split_width_a(z1);
                let x2 = split_width_b(d1);
                let y2 = split_width_b(a2);
                let z2_l = split_width_b(z2);
                let x3 = [z1_l[2], z1_l[3], z1_l[4], z1_l[0], z1_l[1]];
                debug_assert_eq!(x3, split_width_b(b1));
                let y3 = split_width_b(c2);
                let z3_l = split_width_b(z3);

                for j in 0..5 {
                    set(&mut trace, row, 0 + j, x0[j]);
                    set(&mut trace, row, 5 + j, y0[j]);
                    set(&mut trace, row, 10 + j, z0_l[j]);
                    set(&mut trace, row, 15 + j, x1[j]);
                    set(&mut trace, row, 20 + j, y1[j]);
                    set(&mut trace, row, 25 + j, z1_l[j]);
                    set(&mut trace, row, 30 + j, x2[j]);
                    set(&mut trace, row, 35 + j, y2[j]);
                    set(&mut trace, row, 40 + j, z2_l[j]);
                    set(&mut trace, row, 45 + j, y3[j]);
                    set(&mut trace, row, 50 + j, z3_l[j]);
                }

                // Record XOR6/XOR7 multiplicities
                for &j in &[0usize, 1, 4] {
                    rec_xor6(x0[j], y0[j]);
                    rec_xor6(x1[j], y1[j]);
                }
                for &j in &[2usize, 3] {
                    rec_xor7(x0[j], y0[j]);
                    rec_xor7(x1[j], y1[j]);
                }
                for &j in &[0usize, 1] {
                    rec_xor7(x2[j], y2[j]);
                    rec_xor7(x3[j], y3[j]);
                }
                for &j in &[2usize, 3, 4] {
                    rec_xor6(x2[j], y2[j]);
                    rec_xor6(x3[j], y3[j]);
                }

                // ROTR16 split bits: z0[2] = lo4 + 16*(b0 + 2*b1 + 4*b2)
                let lo4 = z0_l[2] & 0xF;
                let rb0 = (z0_l[2] >> 4) & 1;
                let rb1 = (z0_l[2] >> 5) & 1;
                let rb2 = (z0_l[2] >> 6) & 1;
                rec_xor6(lo4, 48);

                // ROTR8 split: z2[1] = b8 + 2*z2_hi6
                let b8 = z2_l[1] & 1;
                let z2_hi6 = z2_l[1] >> 1;
                rec_xor6(z2_hi6, 0);

                set(&mut trace, row, 55, a_in as u64);
                set(&mut trace, row, 56, c_in as u64);
                set(&mut trace, row, 57, mx as u64);
                set(&mut trace, row, 58, my as u64);
                set(&mut trace, row, 59, rb0);
                set(&mut trace, row, 60, rb1);
                set(&mut trace, row, 61, rb2);
                set(&mut trace, row, 62, b8);
                set(&mut trace, row, 63, z2_hi6);

                v[ia] = a2;
                v[ib] = b2;
                v[ic] = c2;
                v[id] = d2;
            }
        }

        // 2. 4 finalization rows (local 56..59, i2 = 0..3): 2 output words per row!
        for i2 in 0..4 {
            let row = c * ROWS_PER_COMP + 56 + i2;
            let e_idx = 2 * i2;
            let o_idx = 2 * i2 + 1;
            let ve_lo = v[e_idx];
            let ve_hi = v[8 + e_idx];
            let out_e = ve_lo ^ ve_hi;
            let vo_lo = v[o_idx];
            let vo_hi = v[8 + o_idx];
            let out_o = vo_lo ^ vo_hi;

            let x0 = split_width_a(ve_lo);
            let y0 = split_width_a(ve_hi);
            let z0_l = split_width_a(out_e);
            let x1 = split_width_a(vo_lo);
            let y1 = split_width_a(vo_hi);
            let z1_l = split_width_a(out_o);

            for j in 0..5 {
                set(&mut trace, row, 0 + j, x0[j]);
                set(&mut trace, row, 5 + j, y0[j]);
                set(&mut trace, row, 10 + j, z0_l[j]);
                set(&mut trace, row, 15 + j, x1[j]);
                set(&mut trace, row, 20 + j, y1[j]);
                set(&mut trace, row, 25 + j, z1_l[j]);
            }
            for &j in &[0usize, 1, 4] {
                rec_xor6(x0[j], y0[j]);
                rec_xor6(x1[j], y1[j]);
            }
            for &j in &[2usize, 3] {
                rec_xor7(x0[j], y0[j]);
                rec_xor7(x1[j], y1[j]);
            }

            let (dir, sib_e, sib_o, left_e, right_e, left_o, right_o) = if c == 0 {
                let d0 = wit.dirs[0] as u64;
                let se = wit.sibs[0][e_idx];
                let so = wit.sibs[0][o_idx];
                let (le, re) = if d0 == 0 { (out_e, se) } else { (se, out_e) };
                let (lo, ro) = if d0 == 0 { (out_o, so) } else { (so, out_o) };
                (d0, se as u64, so as u64, le as u64, re as u64, lo as u64, ro as u64)
            } else if (2..=20).contains(&c) {
                let dc = wit.dirs[c - 1] as u64;
                let se = wit.sibs[c - 1][e_idx];
                let so = wit.sibs[c - 1][o_idx];
                let (le, re) = if dc == 0 { (out_e, se) } else { (se, out_e) };
                let (lo, ro) = if dc == 0 { (out_o, so) } else { (so, out_o) };
                (dc, se as u64, so as u64, le as u64, re as u64, lo as u64, ro as u64)
            } else {
                (0, 0, 0, 0, 0, 0, 0)
            };

            set(&mut trace, row, 30, sib_e);
            set(&mut trace, row, 31, sib_o);
            set(&mut trace, row, 35, dir);    // y2[0] = dir, y2[1..4] = 0 => recon_B(y2) = dir
            set(&mut trace, row, 42, left_o); // z2[2]
            set(&mut trace, row, 43, right_o);// z2[3]
            if c == 0 {
                set(&mut trace, row, 44, out_e as u64); // z2[4] = cm_e
                set(&mut trace, row, 52, out_o as u64); // z3[2] = cm_o
            }
            set(&mut trace, row, 55, ve_hi as u64);
            set(&mut trace, row, 56, vo_hi as u64);
            set(&mut trace, row, 57, left_e);
            set(&mut trace, row, 58, right_e);
            set(&mut trace, row, 62, dir);
        }

        // 3. c=0 local 60..63: sk & note_rand handoff rows (4 rows, i2 = 0..3)
        if c == 0 {
            for i2 in 0..4 {
                let row = 60 + i2;
                let sk_e = wit.sk[2 * i2] as u64;
                let sk_o = wit.sk[2 * i2 + 1] as u64;
                let rn_e = wit.note_rand[2 * i2] as u64;
                let rn_o = wit.note_rand[2 * i2 + 1] as u64;
                set(&mut trace, row, 57, sk_e); // MR0 -> TAG_MSG(0, 2*i2)
                set(&mut trace, row, 58, rn_e); // MR1 -> TAG_MSG(0, 8+2*i2)
                set(&mut trace, row, 42, sk_o); // M2  -> TAG_MSG(0, 1+2*i2)
                set(&mut trace, row, 43, rn_o); // M3  -> TAG_MSG(0, 9+2*i2)
                set(&mut trace, row, 44, sk_e); // M4  -> TAG_MSG(1, 2*i2)
                set(&mut trace, row, 52, sk_o); // M5  -> TAG_MSG(1, 1+2*i2)
            }
        }
    }

    // 4. c = 22..23: 128 rows x 32 slots = 4,096 T_XOR6 table supply rows
    //    row_idx6 = ((c - 22) << 6) | local in 0..127
    //    a6 = row_idx6 >> 1 (x1..x6), b6(s) = s + 32*(row_idx6 & 1) (x0)
    for row_idx6 in 0..128usize {
        let row = 22 * ROWS_PER_COMP + row_idx6;
        let a6 = row_idx6 >> 1;
        let b_hi = (row_idx6 & 1) << 5;
        for s in 0..32usize {
            let b6 = s | b_hi;
            let cnt = xor6_counts[(a6 << 6) | b6];
            set(&mut trace, row, s, cnt as u64);
        }
    }

    // 5. c = 24..31: 512 rows x 32 slots = 16,384 T_XOR7 table supply rows
    //    row_idx7 = ((c - 24) << 6) | local in 0..511
    //    a7 = row_idx7 >> 2 (x2..x8), b7(s) = s + 32*(row_idx7 & 3) (x0, x1)
    for row_idx7 in 0..512usize {
        let row = 24 * ROWS_PER_COMP + row_idx7;
        let a7 = row_idx7 >> 2;
        let b_hi = (row_idx7 & 3) << 5;
        for s in 0..32usize {
            let b7 = s | b_hi;
            let cnt = xor7_counts[(a7 << 7) | b7];
            set(&mut trace, row, s, cnt as u64);
        }
    }

    trace
}

/// Number of B2 blinding rows (c = 1..21, local = 60..63 = 21 * 4 = 84 rows:
/// 16 GKR TAG_BLIND rows at c = 4..7 + 68 purely independent uniform random rows at c = 1..3, 8..21).
pub const N_B2_ROWS: usize = 21 * 4; // 84 rows

/// Apply full B2 row blinding + 8-group cancelling GKR4 TAG_BLIND blinding in-place.
/// `rand_vals` must have length `N_COLS * N_B2_ROWS = 5,376` uniform random Goldilocks values.
pub fn apply_b2_blinding(trace: &mut [F], rand_vals: &[F]) {
    assert_eq!(trace.len(), N_COLS * N_ROWS);
    assert_eq!(rand_vals.len(), N_COLS * N_B2_ROWS);

    const BLIND_AC_COLS: [usize; 14] = [2, 3, 12, 13, 17, 18, 27, 28, 30, 31, 40, 41, 50, 51];
    const BLIND_B_COLS: [usize; 8] = [7, 8, 22, 23, 35, 36, 45, 46];

    let mut r_idx = 0usize;
    for c in 1..N_COMPS {
        for local in 60..64 {
            let row = c * ROWS_PER_COMP + local;
            let base = r_idx * N_COLS;
            for col in 0..N_COLS {
                trace[col * N_ROWS + row] = rand_vals[base + col];
            }
            if (4..=7).contains(&c) {
                // GKR4 TAG_BLIND rows: set all 8 T_XOR7 slots' (a,b,c) cols to shared (r1, r2, r1)
                // so the 8 TAG_BLIND fractions (m_0..m_6, -(m_0+..+m_6)) share identical d_blind and cancel!
                let r1 = rand_vals[base + 2];
                let r2 = rand_vals[base + 7];
                for &col in &BLIND_AC_COLS {
                    trace[col * N_ROWS + row] = r1;
                }
                for &col in &BLIND_B_COLS {
                    trace[col * N_ROWS + row] = r2;
                }
            }
            r_idx += 1;
        }
    }
    debug_assert_eq!(r_idx, N_B2_ROWS);
}

// ===================================================================== Analytic Evaluators (EF)

#[inline(always)]
fn eq2_table(x0: EF, x1: EF) -> [EF; 4] {
    let o0 = EF::ONE.sub(x0);
    let o1 = EF::ONE.sub(x1);
    [o0.mul(o1), x0.mul(o1), o0.mul(x1), x0.mul(x1)]
}

#[inline(always)]
fn eq3_table(x0: EF, x1: EF, x2: EF) -> [EF; 8] {
    let e2 = eq2_table(x0, x1);
    let o2 = EF::ONE.sub(x2);
    [
        e2[0].mul(o2), e2[1].mul(o2), e2[2].mul(o2), e2[3].mul(o2),
        e2[0].mul(x2), e2[1].mul(x2), e2[2].mul(x2), e2[3].mul(x2),
    ]
}

#[inline(always)]
pub fn recon_width_a(v: &[EF]) -> EF {
    v[0].add(v[1].scale(F(1 << 6)))
        .add(v[2].scale(F(1 << 12)))
        .add(v[3].scale(F(1 << 19)))
        .add(v[4].scale(F(1 << 26)))
}

#[inline(always)]
pub fn recon_width_b(v: &[EF]) -> EF {
    v[0].add(v[1].scale(F(1 << 7)))
        .add(v[2].scale(F(1 << 14)))
        .add(v[3].scale(F(1 << 20)))
        .add(v[4].scale(F(1 << 26)))
}

#[derive(Clone, Debug)]
pub struct RowCoordsV2 {
    pub x: [EF; LOG_ROWS],
    pub eq2: [EF; 4],   // eq2(x0, x1)
    pub eq_g: [EF; 8],  // eq3(x0, x1, x2)
    pub eq_r: [EF; 8],  // eq3(x3, x4, x5)
    pub is_t6: EF,
    pub is_t7: EF,
    pub is_act: EF,
    pub is_c0: EF,
    pub is_c1: EF,
    pub is_c21: EF,
    pub is_c4_7: EF,
    pub is_fin_mux_comp: EF,
    pub r7: EF,
    pub is_g: EF,
    pub is_iv: EF,
    pub is_state_rd: EF,
    pub is_fin: EF,
    pub is_fin0: EF,
    pub is_60_63: EF,
    pub c_val: EF,
    pub i2_2: EF,       // 2*x0 + 4*x1
    pub ep_in: EF,      // x2 + 2*x3 + 4*x4 + 8*x5
    pub ep_out: EF,     // ep_in + 1
    pub ia: EF,
    pub ib: EF,
    pub ic: EF,
    pub id: EF,
    pub imx: EF,
    pub imy: EF,
    pub iv_a: EF,
    pub iv_b: EF,
    pub iv_d_base: EF,
}

pub fn eval_row_coords_v2(x: &[EF; LOG_ROWS]) -> RowCoordsV2 {
    let one = EF::ONE;
    let o2 = one.sub(x[2]);
    let o3 = one.sub(x[3]);
    let o4 = one.sub(x[4]);
    let o5 = one.sub(x[5]);
    let o6 = one.sub(x[6]);
    let o7 = one.sub(x[7]);
    let o8 = one.sub(x[8]);
    let o9 = one.sub(x[9]);
    let o10 = one.sub(x[10]);

    let eq2 = eq2_table(x[0], x[1]);
    let eq_g = [
        eq2[0].mul(o2), eq2[1].mul(o2), eq2[2].mul(o2), eq2[3].mul(o2),
        eq2[0].mul(x[2]), eq2[1].mul(x[2]), eq2[2].mul(x[2]), eq2[3].mul(x[2]),
    ];
    let eq_r = eq3_table(x[3], x[4], x[5]);

    let is_t7 = x[10].mul(x[9]);
    let is_t6 = x[10].mul(o9).mul(x[8]).mul(x[7]);
    let is_act = one.sub(is_t7).sub(is_t6);

    let o9_o10 = o9.mul(o10);
    let o7_o8_o9_o10 = o7.mul(o8).mul(o9_o10);
    let is_c0 = o6.mul(o7_o8_o9_o10);
    let is_c1 = x[6].mul(o7_o8_o9_o10);
    let is_c21 = x[6].mul(o7).mul(x[8]).mul(o9).mul(x[10]);
    let is_c4_7 = o9_o10.mul(x[8]);
    let is_fin_mux_comp = is_act.sub(is_c1).sub(is_c21);

    let r7 = eq_r[7];
    let is_g = one.sub(r7);
    let is_iv = eq_r[0].mul(o2);
    let is_state_rd = is_g.sub(is_iv);
    let is_fin = r7.mul(o2);
    let is_fin0 = is_fin.mul(eq2[0]);
    let is_60_63 = r7.mul(x[2]);

    let c_val = x[6]
        .add(x[7].scale(F(2)))
        .add(x[8].scale(F(4)))
        .add(x[9].scale(F(8)))
        .add(x[10].scale(F(16)));
    let i2_2 = x[0].scale(F(2)).add(x[1].scale(F(4)));
    let ep_in = x[2]
        .add(x[3].scale(F(2)))
        .add(x[4].scale(F(4)))
        .add(x[5].scale(F(8)));
    let ep_out = ep_in.add(one);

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

    let mut iv_a = EF::ZERO;
    let mut iv_b = EF::ZERO;
    for i in 0..4 {
        iv_a = iv_a.add(eq2[i].scale(F(BLAKE3_IV[i] as u64)));
        iv_b = iv_b.add(eq2[i].scale(F(BLAKE3_IV[4 + i] as u64)));
    }
    let iv_d_base = eq2[2].scale(F(64)).add(eq2[3].scale(F(0x0B)));

    let _ = (o3, o4, o5);
    RowCoordsV2 {
        x: *x,
        eq2, eq_g, eq_r,
        is_t6, is_t7, is_act, is_c0, is_c1, is_c21, is_c4_7, is_fin_mux_comp,
        r7, is_g, is_iv, is_state_rd, is_fin, is_fin0, is_60_63,
        c_val, i2_2, ep_in, ep_out,
        ia, ib, ic, id, imx, imy, iv_a, iv_b, iv_d_base,
    }
}

/// Evaluate ALL 29 M2-BLAKE3-v2 AIR constraints batched via Horner with `alpha_air` (`N_NEXT = 0`!).
pub fn eval_m2_v2_air(
    rc: &RowCoordsV2,
    col: &[EF; N_COLS],
    pub_root: &[u32; 8],
    pub_nf: &[u32; 8],
    alpha_air: EF,
) -> EF {
    let one = EF::ONE;
    let two = EF::from_base(F(2));
    let inv2_32 = F(INV_2_32);

    let d_in = recon_width_a(&col[0..5]);
    let a1 = recon_width_a(&col[5..10]);
    let out_e = recon_width_a(&col[10..15]);
    let b_in = recon_width_a(&col[15..20]);
    let c1 = recon_width_a(&col[20..25]);
    let out_o = recon_width_a(&col[25..30]);
    let d1 = recon_width_b(&col[30..35]);
    let a2 = recon_width_b(&col[35..40]);
    let c2 = recon_width_b(&col[45..50]);

    // ROTR12(z1) = recon_width_b([z1[2], z1[3], z1[4], z1[0], z1[1]])
    let b1 = col[27]
        .add(col[28].scale(F(1 << 7)))
        .add(col[29].scale(F(1 << 14)))
        .add(col[25].scale(F(1 << 20)))
        .add(col[26].scale(F(1 << 26)));

    let a_in = col[55];
    let c_in = col[56];
    let mx = col[57];
    let my = col[58];
    let rb0 = col[59];
    let rb1 = col[60];
    let rb2 = col[61];
    let b8 = col[62];
    let z2_hi6 = col[63];

    let hi3 = rb0.add(rb1.scale(F(2))).add(rb2.scale(F(4)));
    let lo4 = col[12].sub(hi3.scale(F(16)));
    let r16_z0 = hi3
        .add(col[13].scale(F(1 << 3)))
        .add(col[14].scale(F(1 << 10)))
        .add(col[10].scale(F(1 << 16)))
        .add(col[11].scale(F(1 << 22)))
        .add(lo4.scale(F(1 << 28)));

    let r8_z2 = z2_hi6
        .add(col[42].scale(F(1 << 6)))
        .add(col[43].scale(F(1 << 12)))
        .add(col[44].scale(F(1 << 18)))
        .add(col[40].scale(F(1 << 24)))
        .add(b8.scale(F(1u64 << 31)));

    // Inline carries c_k = (sum - out) * 2^(-32)
    let k0 = a_in.add(b_in).add(mx).sub(a1).scale(inv2_32);
    let k1 = c_in.add(d1).sub(c1).scale(inv2_32);
    let k2 = a1.add(b1).add(my).sub(a2).scale(inv2_32);
    let k3 = c1.add(r8_z2).sub(c2).scale(inv2_32);

    let ac = rc.is_act;
    let ac_g = ac.mul(rc.is_g);
    let ac_iv = ac.mul(rc.is_iv);
    let ac_fin = ac.mul(rc.is_fin);
    let fin_mux = rc.is_fin_mux_comp.mul(rc.is_fin);

    let dir = b8;
    let om_dir = one.sub(dir);
    let sib_e = col[30];
    let sib_o = col[31];
    let left_e_mux = om_dir.mul(out_e).add(dir.mul(sib_e));
    let right_e_mux = dir.mul(out_e).add(om_dir.mul(sib_e));
    let left_o_mux = om_dir.mul(out_o).add(dir.mul(sib_o));
    let right_o_mux = dir.mul(out_o).add(om_dir.mul(sib_o));

    let mut nf_e = EF::ZERO;
    let mut nf_o = EF::ZERO;
    let mut rt_e = EF::ZERO;
    let mut rt_o = EF::ZERO;
    for i2 in 0..4 {
        nf_e = nf_e.add(rc.eq2[i2].scale(F(pub_nf[2 * i2] as u64)));
        nf_o = nf_o.add(rc.eq2[i2].scale(F(pub_nf[2 * i2 + 1] as u64)));
        rt_e = rt_e.add(rc.eq2[i2].scale(F(pub_root[2 * i2] as u64)));
        rt_o = rt_o.add(rc.eq2[i2].scale(F(pub_root[2 * i2 + 1] as u64)));
    }

    let flag_delta = rc.eq2[3].mul(rc.is_c0.scale(F(0x20)).add(rc.is_c1.scale(F(0x40))));

    let c_list: [EF; N_AIR_CONSTRAINTS] = [
        // 0..3: inline carry range checks
        ac_g.mul(k0).mul(k0.sub(one)).mul(k0.sub(two)),
        ac_g.mul(k1).mul(k1.sub(one)),
        ac_g.mul(k2).mul(k2.sub(one)).mul(k2.sub(two)),
        ac_g.mul(k3).mul(k3.sub(one)),
        // 4..7: ROTR16 bit booleans + exact link D1 == R16(z0)
        ac_g.mul(rb0).mul(rb0.sub(one)),
        ac_g.mul(rb1).mul(rb1.sub(one)),
        ac_g.mul(rb2).mul(rb2.sub(one)),
        ac_g.mul(d1.sub(r16_z0)),
        // 8..9: b8/dir boolean + ROTR8 split z2[1] == b8 + 2*z2_hi6
        ac.mul(rc.is_g.add(rc.is_fin)).mul(b8).mul(b8.sub(one)),
        ac_g.mul(col[41].sub(b8).sub(z2_hi6.scale(F(2)))),
        // 10..13: direct analytic BLAKE3_IV on local 0..3
        ac_iv.mul(a_in.sub(rc.iv_a)),
        ac_iv.mul(b_in.sub(rc.iv_b)),
        ac_iv.mul(c_in.sub(rc.iv_a)),
        rc.is_iv.mul(ac.mul(d_in.sub(rc.iv_d_base)).sub(flag_delta)),
        // 14..16: fin State-Read bindings + dir broadcast binding
        ac_fin.mul(a_in.sub(a1)),
        ac_fin.mul(c_in.sub(c1)),
        ac_fin.mul(a2.sub(dir)),
        // 17..20: Merkle L/R mux on fin (c = 0, 2..20)
        fin_mux.mul(mx.sub(left_e_mux)),
        fin_mux.mul(my.sub(right_e_mux)),
        fin_mux.mul(col[42].sub(left_o_mux)),
        fin_mux.mul(col[43].sub(right_o_mux)),
        // 21..24: c=0 cm handoff (fin) + c=0 sk handoff (local 60..63)
        rc.is_c0.mul(rc.is_fin).mul(col[44].sub(out_e)),
        rc.is_c0.mul(rc.is_fin).mul(col[52].sub(out_o)),
        rc.is_c0.mul(rc.is_60_63).mul(col[44].sub(mx)),
        rc.is_c0.mul(rc.is_60_63).mul(col[52].sub(col[42])),
        // 25..28: PUBLIC NF (c=1 fin) & PUBLIC ROOT (c=21 fin)
        rc.is_c1.mul(rc.is_fin).mul(out_e.sub(nf_e)),
        rc.is_c1.mul(rc.is_fin).mul(out_o.sub(nf_o)),
        rc.is_c21.mul(rc.is_fin).mul(out_e.sub(rt_e)),
        rc.is_c21.mul(rc.is_fin).mul(out_o.sub(rt_o)),
    ];

    let mut acc = EF::ZERO;
    for k in (0..N_AIR_CONSTRAINTS).rev() {
        acc = acc.mul(alpha_air).add(c_list[k]);
    }
    acc
}

#[inline(always)]
fn combine4(n: [EF; 4], d: [EF; 4]) -> (EF, EF) {
    let d01 = d[0].mul(d[1]);
    let d23 = d[2].mul(d[3]);
    let p01 = n[0].mul(d[1]).add(n[1].mul(d[0]));
    let p23 = n[2].mul(d[3]).add(n[3].mul(d[2]));
    (p01.mul(d23).add(p23.mul(d01)), d01.mul(d23))
}

/// Evaluate all 8 GKR4-LogUp leaf groups `(P_g, Q_g)` for `g in 0..8` at `(rc, col)`.
/// Strict degree guardrail: every `d_act` is strictly degree <= 1 in x7..x10, so `eq * (P_g + lam*Q_g)`
/// has degree <= 9 (`DEG_ZC`) in ALL 11 row variables!
pub fn eval_m2_v2_leaf_groups(
    rc: &RowCoordsV2,
    col: &[EF; N_COLS],
    gamma: EF,
    beta: EF,
) -> [(EF, EF); N_GROUPS] {
    let x = &rc.x;
    let one = EF::ONE;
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

    // Precompute factored T_XOR6 + T_XOR7 combined table base & 5 bit-deltas!
    // T_XOR6 (c=22..23): a6 = x1 + 2*x2 + 4*x3 + 8*x4 + 16*x5 + 32*x6, b6(s) = s + 32*x0
    let a6_lo5 = x[1]
        .add(x[2].scale(F(2)))
        .add(x[3].scale(F(4)))
        .add(x[4].scale(F(8)))
        .add(x[5].scale(F(16)));
    let a6 = a6_lo5.add(x[6].scale(F(32)));
    let x6_xor_x0 = x[6].add(x[0]).sub(x[6].mul(x[0]).scale(F(2)));
    let c6_base = a6_lo5.add(x6_xor_x0.scale(F(32)));
    let d6_base = enc4(EF::from_base(F(TAG_XOR6)), a6, x[0].scale(F(32)), c6_base);

    // T_XOR7 (c=24..31): a7 = x2 + 2*x3 + 4*x4 + 8*x5 + 16*x6 + 32*x7 + 64*x8, b7(s) = s + 32*x0 + 64*x1
    let a7_lo5 = x[2]
        .add(x[3].scale(F(2)))
        .add(x[4].scale(F(4)))
        .add(x[5].scale(F(8)))
        .add(x[6].scale(F(16)));
    let a7 = a7_lo5.add(x[7].scale(F(32))).add(x[8].scale(F(64)));
    let x7_xor_x0 = x[7].add(x[0]).sub(x[7].mul(x[0]).scale(F(2)));
    let x8_xor_x1 = x[8].add(x[1]).sub(x[8].mul(x[1]).scale(F(2)));
    let c7_base = a7_lo5.add(x7_xor_x0.scale(F(32))).add(x8_xor_x1.scale(F(64)));
    let b7_base = x[0].scale(F(32)).add(x[1].scale(F(64)));
    let d7_base = enc4(EF::from_base(F(TAG_XOR7)), a7, b7_base, c7_base);

    let t_base = rc.is_t6.mul(d6_base).add(rc.is_t7.mul(d7_base));
    let mut t_delta = [EF::ZERO; 5];
    for k in 0..5 {
        let pow_k = F(1u64 << k);
        let d6_k = b2.add(b3.mul(one.sub(x[k + 1].scale(F(2))))).scale(pow_k);
        let d7_k = b2.add(b3.mul(one.sub(x[k + 2].scale(F(2))))).scale(pow_k);
        t_delta[k] = rc.is_t6.mul(d6_k).add(rc.is_t7.mul(d7_k));
    }

    // Build all 32 combined table denominators via binary subset sum (31 additions, 0 muls!)
    let mut t_tbl = [EF::ZERO; 32];
    t_tbl[0] = t_base;
    for bit in 0..5 {
        let step = 1usize << bit;
        let del = t_delta[bit];
        for i in 0..step {
            t_tbl[i + step] = t_tbl[i].add(del);
        }
    }

    // Active quantities
    let ac = rc.is_act;
    let tbl_sel = one.sub(ac); // is_t6 + is_t7
    let is_g = rc.is_g;
    let r7 = rc.r7;
    let o2 = one.sub(x[2]);

    let is_xor01 = ac.mul(is_g.add(rc.is_fin));
    let is_xor23 = ac.mul(is_g);
    let is_st_rd = ac.mul(rc.is_state_rd.add(rc.is_fin));
    let is_gkr_blind = rc.is_c4_7.mul(rc.is_60_63);

    let msg_wr_mux = rc.is_fin_mux_comp.mul(rc.is_fin).add(rc.is_c0.mul(rc.is_60_63));
    let n_msg_g_wr = is_xor23.sub(msg_wr_mux.scale(F(7)));
    let n_msg_c0 = is_xor23.sub(rc.is_c0.mul(r7).scale(F(7)));
    let n_sw0 = is_xor23.neg().add(rc.is_fin_mux_comp.mul(rc.is_fin.sub(rc.is_fin0.scale(F(4)))));
    let n_sw = is_xor23.neg();

    let tag_xor6 = EF::from_base(F(TAG_XOR6));
    let tag_t7_b = EF::from_base(F(TAG_XOR7)).add(rc.is_60_63.scale(F(TAG_BLIND - TAG_XOR7)));
    let tag_t6_m = EF::from_base(F(TAG_XOR6)).add(r7.scale(F(TAG_MSG - TAG_XOR6)));
    let tag_msg = EF::from_base(F(TAG_MSG));

    let hi3 = col[59].add(col[60].scale(F(2))).add(col[61].scale(F(4)));
    let lo4 = col[12].sub(hi3.scale(F(16)));
    let d_in = recon_width_a(&col[0..5]);
    let b_in = recon_width_a(&col[15..20]);
    let a2 = recon_width_b(&col[35..40]);
    let c2 = recon_width_b(&col[45..50]);
    let r8_z2 = col[63]
        .add(col[42].scale(F(1 << 6)))
        .add(col[43].scale(F(1 << 12)))
        .add(col[44].scale(F(1 << 18)))
        .add(col[40].scale(F(1 << 24)))
        .add(col[62].scale(F(1u64 << 31)));
    let r7_z3 = col[51]
        .add(col[52].scale(F(1 << 7)))
        .add(col[53].scale(F(1 << 13)))
        .add(col[54].scale(F(1 << 19)))
        .add(col[50].scale(F(1 << 25)));

    let c_msg_delta = o2.mul(one.add(rc.is_c0));
    let c_msg = rc.c_val.add(r7.mul(c_msg_delta));
    let c_msg_r7 = rc.c_val.add(c_msg_delta);
    let r7_c_msg = r7.mul(c_msg_r7);

    let m7_blind = col[55]
        .add(col[56])
        .add(col[57])
        .add(col[58])
        .add(col[59])
        .add(col[60])
        .add(col[61])
        .neg();

    let mut n_act = [EF::ZERO; 32];
    let mut d_act = [EF::ZERO; 32];

    // Group 0
    d_act[0] = enc4(tag_t7_b, col[2], col[7], col[12]);
    n_act[0] = is_xor01.add(is_gkr_blind.mul(col[55]));
    d_act[1] = enc4(tag_xor6, col[0], col[5], col[10]);
    n_act[1] = is_xor01;
    d_act[2] = enc4(tag_xor6, col[1], col[6], col[11]);
    n_act[2] = is_xor01;
    d_act[3] = enc4(tag_xor6, col[4], col[9], col[14]);
    n_act[3] = is_xor01;

    // Group 1
    d_act[4] = enc4(tag_t7_b, col[3], col[8], col[13]);
    n_act[4] = is_xor01.add(is_gkr_blind.mul(col[56]));
    d_act[5] = enc4(tag_xor6, col[15], col[20], col[25]);
    n_act[5] = is_xor01;
    d_act[6] = enc4(tag_xor6, col[16], col[21], col[26]);
    n_act[6] = is_xor01;
    d_act[7] = enc4(tag_xor6, col[19], col[24], col[29]);
    n_act[7] = is_xor01;

    // Group 2
    d_act[8] = enc4(tag_t7_b, col[17], col[22], col[27]);
    n_act[8] = is_xor01.add(is_gkr_blind.mul(col[57]));
    d_act[9] = enc4(tag_xor6, col[25], col[48], col[53]);
    n_act[9] = is_xor23;
    d_act[10] = enc4(tag_xor6, col[26], col[49], col[54]);
    n_act[10] = is_xor23;
    d_act[11] = enc4(tag_xor6, lo4, EF::from_base(F(48)), lo4.add_base(F(48)));
    n_act[11] = is_xor23;

    // Group 3
    d_act[12] = enc4(tag_t7_b, col[18], col[23], col[28]);
    n_act[12] = is_xor01.add(is_gkr_blind.mul(col[58]));
    d_act[13] = enc4(tag_xor6, col[63], EF::ZERO, col[63]);
    n_act[13] = is_xor23;
    d_act[14] = enc4(
        tag_t6_m,
        is_g.mul(col[32]).add(r7_c_msg),
        is_g.mul(col[37]).add(r7.mul(one.add(rc.i2_2))),
        col[42],
    );
    n_act[14] = n_msg_g_wr;
    d_act[15] = enc4(
        tag_t6_m,
        is_g.mul(col[33]).add(r7_c_msg),
        is_g.mul(col[38]).add(r7.mul(EF::from_base(F(9)).add(rc.i2_2))),
        col[43],
    );
    n_act[15] = n_msg_g_wr;

    // Group 4
    d_act[16] = enc4(tag_t7_b, col[30], col[35], col[40]);
    n_act[16] = is_xor23.add(is_gkr_blind.mul(col[59]));
    let off8_o2 = o2.scale(F(8));
    d_act[17] = enc4(
        tag_t6_m,
        is_g.mul(col[34]).add(r7),
        is_g.mul(col[39]).add(r7.mul(off8_o2.add(rc.i2_2))),
        col[44],
    );
    n_act[17] = n_msg_c0;
    d_act[18] = enc4(
        tag_t6_m,
        is_g.mul(col[29]).add(r7),
        is_g.mul(col[47]).add(r7.mul(off8_o2.add(one).add(rc.i2_2))),
        col[52],
    );
    n_act[18] = n_msg_c0;
    d_act[19] = enc4(tag_msg, c_msg, rc.imx.add(r7.mul(rc.i2_2)), col[57]);
    n_act[19] = n_msg_g_wr;

    // Group 5
    d_act[20] = enc4(tag_t7_b, col[31], col[36], col[41]);
    n_act[20] = is_xor23.add(is_gkr_blind.mul(col[60]));
    d_act[21] = enc4(tag_msg, c_msg, rc.imy.add(r7.mul(EF::from_base(F(8)).add(rc.i2_2))), col[58]);
    n_act[21] = n_msg_g_wr;
    d_act[22] = enc5(TAG_STATE, rc.c_val, rc.ep_in, is_g.mul(rc.ia).add(r7.mul(EF::from_base(F(8)).add(rc.i2_2))), col[55]);
    n_act[22] = is_st_rd;
    d_act[23] = enc5(TAG_STATE, rc.c_val, rc.ep_in, is_g.mul(rc.ib).add(r7.mul(one.add(rc.i2_2))), b_in);
    n_act[23] = is_st_rd;

    // Group 6
    d_act[24] = enc4(tag_t7_b, col[27], col[45], col[50]);
    n_act[24] = is_xor23.add(is_gkr_blind.mul(col[61]));
    d_act[25] = enc5(TAG_STATE, rc.c_val, rc.ep_in, is_g.mul(rc.ic).add(r7.mul(EF::from_base(F(9)).add(rc.i2_2))), col[56]);
    n_act[25] = is_st_rd;
    d_act[26] = enc5(TAG_STATE, rc.c_val, rc.ep_in, is_g.mul(rc.id).add(r7.mul(rc.i2_2)), d_in);
    n_act[26] = is_st_rd;
    d_act[27] = enc5(TAG_STATE, rc.c_val, rc.ep_out, is_g.mul(rc.ia).add(r7.scale(F(16))), a2);
    n_act[27] = n_sw0;

    // Group 7
    d_act[28] = enc4(tag_t7_b, col[28], col[46], col[51]);
    n_act[28] = is_xor23.add(is_gkr_blind.mul(m7_blind));
    d_act[29] = enc5(TAG_STATE, rc.c_val, rc.ep_out, rc.ib, r7_z3);
    n_act[29] = n_sw;
    d_act[30] = enc5(TAG_STATE, rc.c_val, rc.ep_out, rc.ic, c2);
    n_act[30] = n_sw;
    d_act[31] = enc5(TAG_STATE, rc.c_val, rc.ep_out, rc.id, r8_z2);
    n_act[31] = n_sw;

    // Combine with T_XOR6/T_XOR7 supply and pack into 8 groups of 4
    let mut out = [(EF::ZERO, EF::ZERO); N_GROUPS];
    for g in 0..N_GROUPS {
        let mut ns = [EF::ZERO; 4];
        let mut ds = [EF::ZERO; 4];
        for j in 0..4 {
            let s = 4 * g + j;
            ns[j] = n_act[s].sub(tbl_sel.mul(col[s]));
            ds[j] = ac.mul(d_act[s]).add(t_tbl[s]);
        }
        out[g] = combine4(ns, ds);
    }
    out
}

/// Evaluate combined GKR4 leaf expression `sum_{g=0}^7 eq3(r_group, g) * (P_g + lambda_lu * Q_g)`.
pub fn eval_m2_v2_leaf_combined(
    rc: &RowCoordsV2,
    col: &[EF; N_COLS],
    gamma: EF,
    beta: EF,
    r_group: &[EF; 3],
    lambda_lu: EF,
) -> EF {
    let groups = eval_m2_v2_leaf_groups(rc, col, gamma, beta);
    let eq_g = eq3_table(r_group[0], r_group[1], r_group[2]);
    let mut acc = EF::ZERO;
    for g in 0..N_GROUPS {
        acc = acc.add(eq_g[g].mul(groups[g].0.add(lambda_lu.mul(groups[g].1))));
    }
    acc
}

/// Build 16,384 = 4^7 GKR4-LogUp leaves with leaf order `leaf = (group << 11) | row`
/// so ALL 4 Layer-0 quadrants contain all 16 GKR TAG_BLIND B2 rows!
pub fn build_gkr4_leaves(trace: &[F], gamma: EF, beta: EF) -> (Vec<EF>, Vec<EF>) {
    let n_leaves = N_GROUPS * N_ROWS; // 16,384
    let mut p_leaves = vec![EF::ZERO; n_leaves];
    let mut q_leaves = vec![EF::ZERO; n_leaves];

    for row in 0..N_ROWS {
        let mut x = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 {
                x[b] = EF::ONE;
            }
        }
        let rc = eval_row_coords_v2(&x);
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            col[c] = EF::from_base(trace[c * N_ROWS + row]);
        }
        let groups = eval_m2_v2_leaf_groups(&rc, &col, gamma, beta);
        for g in 0..N_GROUPS {
            let idx = (g << LOG_ROWS) | row;
            p_leaves[idx] = groups[g].0;
            q_leaves[idx] = groups[g].1;
        }
    }
    (p_leaves, q_leaves)
}

// ===================================================================== Gate 0a Self-Test Suite

fn check_trace_valid(
    trace: &[F],
    root: &[u32; 8],
    nf: &[u32; 8],
    alpha_air: EF,
    gamma: EF,
    beta: EF,
) -> (bool, bool) {
    let mut air_ok = true;
    for row in 0..N_ROWS {
        let mut x = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 { x[b] = EF::ONE; }
        }
        let rc = eval_row_coords_v2(&x);
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS { col[c] = EF::from_base(trace[c * N_ROWS + row]); }
        if eval_m2_v2_air(&rc, &col, root, nf, alpha_air) != EF::ZERO {
            air_ok = false;
            break;
        }
    }
    let (pl, ql) = build_gkr4_leaves(trace, gamma, beta);
    let mut sum = EF::ZERO;
    let mut den_ok = true;
    for i in 0..pl.len() {
        if ql[i] == EF::ZERO {
            den_ok = false;
            break;
        }
        sum = sum.add(pl[i].mul(ql[i].inv()));
    }
    (air_ok, den_ok && sum == EF::ZERO)
}

pub fn self_test() {
    use crate::sha256::hex_encode;

    // 0. Constant checks
    assert_eq!(F(1u64 << 32).mul(F(INV_2_32)), F::ONE, "INV_2_32 mismatch");
    let empty_out = blake3_compress(&BLAKE3_IV, &[0u32; 16], 0, 0, 0x0B);
    assert_eq!(
        hex_encode(&words_to_bytes32(&empty_out)),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "BLAKE3 empty vector mismatch"
    );

    // 1. Build valid witness + 2,048 x 64 trace + B2 blinding
    let wit = build_m2_witness(0, 318);
    let base_trace = build_m2_v2_trace(&wit);
    let mut trace = base_trace.clone();
    let mut rand_vals = vec![F::ZERO; N_COLS * N_B2_ROWS];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for v in rand_vals.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *v = F(seed % P);
    }
    apply_b2_blinding(&mut trace, &rand_vals);

    let alpha_air = EF([F(123456789), F(987654321), F(555555555)]);
    let gamma = EF([F(0x1234_5678_9ABC_DEF1), F(0xFEDC_BA98_7654_3211), F(0x0A1B_2C3D_4E5F_6071)]);
    let beta = EF([F(0x7777_7777_7777_7777), F(0x3141_5926_5358_9793), F(0x2718_2818_2845_9045)]);
    let r_group = [
        EF([F(11), F(22), F(33)]),
        EF([F(44), F(55), F(66)]),
        EF([F(77), F(88), F(99)]),
    ];
    let lambda_lu = EF([F(0xCAFE_BABE), F(0xDEAD_BEEF), F(0x1337_C0DE)]);
    let beta_lu = EF([F(0xABCD_1234), F(0x5678_EF90), F(0x9988_7766)]);

    // 2. Verify AIR == 0 on ALL 2,048 rows AND GKR4-LogUp sum == 0 across all 16,384 leaves
    for row in 0..N_ROWS {
        let mut x = [EF::ZERO; LOG_ROWS];
        for b in 0..LOG_ROWS {
            if ((row >> b) & 1) == 1 { x[b] = EF::ONE; }
        }
        let rc = eval_row_coords_v2(&x);
        let mut col = [EF::ZERO; N_COLS];
        for c in 0..N_COLS { col[c] = EF::from_base(trace[c * N_ROWS + row]); }
        let av = eval_m2_v2_air(&rc, &col, &wit.root, &wit.nf, alpha_air);
        assert_eq!(av, EF::ZERO, "AIR nonzero at row {} (c={}, local={})", row, row >> 6, row & 63);
    }
    let (pl, ql) = build_gkr4_leaves(&trace, gamma, beta);
    let mut sum = EF::ZERO;
    for i in 0..pl.len() {
        assert_ne!(ql[i], EF::ZERO, "zero denom at leaf {}", i);
        sum = sum.add(pl[i].mul(ql[i].inv()));
    }
    assert_eq!(sum, EF::ZERO, "GKR4-LogUp grand sum != 0!");

    // Check that two independent B2 blinding seeds randomize ALL 4 Layer-0 quadrants!
    let mut trace2 = base_trace.clone();
    let mut rand_vals2 = vec![F::ZERO; N_COLS * N_B2_ROWS];
    for v in rand_vals2.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *v = F(seed % P);
    }
    apply_b2_blinding(&mut trace2, &rand_vals2);
    let (pl2, ql2) = build_gkr4_leaves(&trace2, gamma, beta);
    for q in 0..4 {
        let mut s1 = EF::ZERO;
        let mut s2 = EF::ZERO;
        let mut prod1 = EF::ONE;
        let mut prod2 = EF::ONE;
        for idx in (q * 4096)..((q + 1) * 4096) {
            s1 = s1.add(pl[idx].mul(ql[idx].inv()));
            s2 = s2.add(pl2[idx].mul(ql2[idx].inv()));
            prod1 = prod1.mul(ql[idx]);
            prod2 = prod2.mul(ql2[idx]);
        }
        assert_ne!(s1, s2, "Layer-0 quadrant {} rational value NOT blinded!", q);
        assert_ne!(prod1, prod2, "Layer-0 quadrant {} denominator NOT blinded!", q);
    }

    // 3. STRICT DEGREE GUARDRAIL: Verify 10th-order finite difference Delta^{10} == 0
    //    across ALL 11 row variables (axis = 0..11) for the FULL outer Zerocheck polynomial
    //    F(x) = eq(tau, x)*AIR(x, col(x)) + beta_lu*eq(r_row, x)*LEAF(x, col(x))!
    //    Compute exact multilinear col_j(x) from the real trace!
    let mut r_base = [EF::ZERO; LOG_ROWS];
    let mut tau = [EF::ZERO; LOG_ROWS];
    let mut r_row = [EF::ZERO; LOG_ROWS];
    for b in 0..LOG_ROWS {
        r_base[b] = EF([F(1000 + 17 * b as u64), F(2000 + 31 * b as u64), F(3000 + 47 * b as u64)]);
        tau[b] = EF([F(4000 + 13 * b as u64), F(5000 + 29 * b as u64), F(6000 + 53 * b as u64)]);
        r_row[b] = EF([F(7000 + 19 * b as u64), F(8000 + 37 * b as u64), F(9000 + 61 * b as u64)]);
    }

    let eval_col_mle = |pt: &[EF; LOG_ROWS]| -> [EF; N_COLS] {
        let mut eq = vec![EF::ZERO; N_ROWS];
        eq[0] = EF::ONE;
        for b in 0..LOG_ROWS {
            let rb = pt[b];
            let om = EF::ONE.sub(rb);
            let half = 1 << b;
            for i in (0..half).rev() {
                let v = eq[i];
                eq[i] = v.mul(om);
                eq[i + half] = v.mul(rb);
            }
        }
        let mut cols = [EF::ZERO; N_COLS];
        for c in 0..N_COLS {
            let mut acc = EF::ZERO;
            let base = c * N_ROWS;
            for r in 0..N_ROWS {
                let tv = trace[base + r];
                if tv.0 != 0 {
                    acc = acc.add(eq[r].scale(tv));
                }
            }
            cols[c] = acc;
        }
        cols
    };

    let eval_eq_11 = |a: &[EF; LOG_ROWS], b: &[EF; LOG_ROWS]| -> EF {
        let mut acc = EF::ONE;
        for i in 0..LOG_ROWS {
            acc = acc.mul(a[i].mul(b[i]).add(EF::ONE.sub(a[i]).mul(EF::ONE.sub(b[i]))));
        }
        acc
    };

    let eval_full_zc = |pt: &[EF; LOG_ROWS]| -> EF {
        let rc = eval_row_coords_v2(pt);
        let cols = eval_col_mle(pt);
        let air_v = eval_m2_v2_air(&rc, &cols, &wit.root, &wit.nf, alpha_air);
        let leaf_v = eval_m2_v2_leaf_combined(&rc, &cols, gamma, beta, &r_group, lambda_lu);
        eval_eq_11(&tau, pt)
            .mul(air_v)
            .add(beta_lu.mul(eval_eq_11(&r_row, pt)).mul(leaf_v))
    };

    // Check Delta^{10} == 0 for every single axis 0..11!
    for axis in 0..LOG_ROWS {
        let mut y = [EF::ZERO; DEG_ZC + 2]; // 11 points: t = 0..10
        for t in 0..=(DEG_ZC + 1) {
            let mut pt = r_base;
            pt[axis] = r_base[axis].add_base(F(t as u64));
            y[t] = eval_full_zc(&pt);
        }
        let mut diff = y.to_vec();
        for _order in 0..(DEG_ZC + 1) {
            let mut next = Vec::with_capacity(diff.len() - 1);
            for i in 0..(diff.len() - 1) {
                next.push(diff[i + 1].sub(diff[i]));
            }
            diff = next;
        }
        assert_eq!(diff.len(), 1);
        assert_eq!(
            diff[0], EF::ZERO,
            "DEGREE VIOLATION! Delta^{} != 0 on row variable x_{}!",
            DEG_ZC + 1, axis
        );
    }

    // 4. 15/15 Adversarial Tamper Tests (trace, lookup, dir constancy, ROTR16, ROTR8, IV, handoff, pub)!
    let mut tamper_count = 0usize;
    let mut assert_rejected = |name: &str, mut bad: Vec<F>, bad_root: [u32; 8], bad_nf: [u32; 8]| {
        let (a_ok, l_ok) = check_trace_valid(&bad, &bad_root, &bad_nf, alpha_air, gamma, beta);
        assert!(!(a_ok && l_ok), "TAMPER '{}' WAS NOT CAUGHT! (air_ok={}, logup_ok={})", name, a_ok, l_ok);
        tamper_count += 1;
        let _ = &mut bad;
    };

    // T1: Wrong T_XOR6 limb on G row
    { let mut t = trace.clone(); t[10 * N_ROWS + 0] = t[10 * N_ROWS + 0].add(F::ONE); assert_rejected("T1: XOR6 limb", t, wit.root, wit.nf); }
    // T2: Wrong T_XOR7 limb on G row
    { let mut t = trace.clone(); t[12 * N_ROWS + 0] = t[12 * N_ROWS + 0].add(F::ONE); assert_rejected("T2: XOR7 limb", t, wit.root, wit.nf); }
    // T3: Wrong inline carry (a1 += 1)
    { let mut t = trace.clone(); t[5 * N_ROWS + 0] = t[5 * N_ROWS + 0].add(F::ONE); assert_rejected("T3: inline carry a1", t, wit.root, wit.nf); }
    // T4: Wrong ROTR16 bit b0
    { let mut t = trace.clone(); t[59 * N_ROWS + 0] = F::ONE.sub(t[59 * N_ROWS + 0]); assert_rejected("T4: ROTR16 b0", t, wit.root, wit.nf); }
    // T5: Non-boolean ROTR16 b1 = 2
    { let mut t = trace.clone(); t[60 * N_ROWS + 0] = F(2); assert_rejected("T5: ROTR16 b1=2", t, wit.root, wit.nf); }
    // T6: Wrong ROTR16 link (x2[0] += 1)
    { let mut t = trace.clone(); t[30 * N_ROWS + 0] = t[30 * N_ROWS + 0].add(F::ONE); assert_rejected("T6: ROTR16 link D1", t, wit.root, wit.nf); }
    // T7: Wrong ROTR8 split (z2_hi6 += 1)
    { let mut t = trace.clone(); t[63 * N_ROWS + 0] = t[63 * N_ROWS + 0].add(F::ONE); assert_rejected("T7: ROTR8 z2_hi6", t, wit.root, wit.nf); }
    // T8: Non-boolean b8 = 2
    { let mut t = trace.clone(); t[62 * N_ROWS + 0] = F(2); assert_rejected("T8: ROTR8 b8=2", t, wit.root, wit.nf); }
    // T9: Tampered BLAKE3_IV on local 0
    { let mut t = trace.clone(); t[55 * N_ROWS + 0] = t[55 * N_ROWS + 0].add(F::ONE); assert_rejected("T9: direct IV a_in", t, wit.root, wit.nf); }
    // T10: Tampered comp_flags on local 3 (c=0)
    { let mut t = trace.clone(); t[0 * N_ROWS + 3] = t[0 * N_ROWS + 3].add(F::ONE); assert_rejected("T10: comp_flags IV", t, wit.root, wit.nf); }
    // T11: Critic Blocker 1 — inconsistent `dir` across fin rows local 56 vs 57!
    {
        let mut t = trace.clone();
        let row = 57; // c=0, local 57
        let new_dir = F::ONE.sub(t[62 * N_ROWS + row]);
        t[62 * N_ROWS + row] = new_dir;
        t[35 * N_ROWS + row] = new_dir; // also update y2[0] so AIR stays 0, testing dir constancy bus!
        // Swap left/right mux so AIR mux constraints ALSO stay 0!
        let le = t[57 * N_ROWS + row]; let re = t[58 * N_ROWS + row];
        t[57 * N_ROWS + row] = re; t[58 * N_ROWS + row] = le;
        let lo = t[42 * N_ROWS + row]; let ro = t[43 * N_ROWS + row];
        t[42 * N_ROWS + row] = ro; t[43 * N_ROWS + row] = lo;
        assert_rejected("T11: inconsistent dir across fin rows", t, wit.root, wit.nf);
    }
    // T12: Tampered c=0 sk handoff (local 60: z2[4] != col[57])
    { let mut t = trace.clone(); t[44 * N_ROWS + 60] = t[44 * N_ROWS + 60].add(F::ONE); assert_rejected("T12: c=0 sk handoff", t, wit.root, wit.nf); }
    // T13: Tampered c=0 cm handoff (local 56: z2[4] != out_e)
    { let mut t = trace.clone(); t[44 * N_ROWS + 56] = t[44 * N_ROWS + 56].add(F::ONE); assert_rejected("T13: c=0 cm handoff", t, wit.root, wit.nf); }
    // T14: Tampered T_XOR6 table multiplicity
    { let mut t = trace.clone(); t[0 * N_ROWS + 22 * 64] = t[0 * N_ROWS + 22 * 64].add(F::ONE); assert_rejected("T14: T_XOR6 mult", t, wit.root, wit.nf); }
    // T15: Tampered public NF & public ROOT
    {
        let mut bad_nf = wit.nf;
        bad_nf[0] ^= 1;
        assert_rejected("T15a: public NF", trace.clone(), wit.root, bad_nf);
        let mut bad_rt = wit.root;
        bad_rt[7] ^= 1;
        assert_rejected("T15b: public ROOT", trace.clone(), bad_rt, wit.nf);
    }

    println!(
        "Gate 0a PASSED: 2048x64 AIR (29 constraints), 16384 GKR4 leaves, Delta^10 == 0 across ALL 11 row vars, 4/4 Layer-0 quadrants blinded, {}/{} tampers rejected!",
        tamper_count, tamper_count
    );
}
