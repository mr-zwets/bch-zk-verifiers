#![allow(dead_code)]
//! `3-ary DM-GL16` Poseidon2 over Goldilocks (`t = 16, r = 11, c = 5`, `R_F = 8, R_P = 22`, S-box `x^7`):
//! - 320-bit digests (`[F; 5]` = 40 bytes) and capacity (`159.21`-bit collision resistance).
//! - 3-ary Davies-Meyer compression (`compress3`) and add-into-rate leaf sponge (`hash_leaf`).
//! - Parallel 3-ary Merkle tree (`Merkle3Tree`, depth `13` covering `2^20 <= 3^13 = 1,594,323` leaves).
//! - Universal ELF commitment (`compute_prog_hash_gl16`) over `[DOMAIN_ELF_PROG, pc_init]` +
//!   `MAX_ROM = 320` raw 7-F slots + `MAX_INIT = 320` raw 3-F slots (`3,202` F = `292` perms).
//! - Duplex Fiat-Shamir transcript (`Gl16Transcript`) with parallel PoW grinder and
//!   optional permutation-trace recording for recursive outer AIR witness generation.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::field::{EF, EPSILON, F, P};
use crate::rv32im_air::RomEntry;
use crate::sha256::sha256;

pub const T: usize = 16;
pub const RATE: usize = 11;
pub const CAP: usize = 5;
pub const R_F_HALF: usize = 4;
pub const R_P: usize = 22;

pub const MAX_ROM: usize = 320;
pub const MAX_INIT: usize = 320;
pub const ELF_STREAM_ELEMS: usize = 2 + MAX_ROM * 7 + MAX_INIT * 3; // 3,202 F
pub const ELF_STREAM_PERMS: usize = (ELF_STREAM_ELEMS + RATE - 1) / RATE; // 292 perms

pub const MERKLE3_DEPTH_20: usize = 13; // 3^13 = 1,594,323 >= 2^20 = 1,048,576

pub type Digest5 = [F; 5];

pub const DOMAIN_LEAF: F = F(0x524543334c454146);     // "REC3LEAF"
pub const DOMAIN_NODE_3: F = F(0x524543334e4f4433);   // "REC3NOD3"
pub const DOMAIN_ELF_PROG: F = F(0x52454333454c4650); // "REC3ELFP"
pub const TAG_POW: F = F(0x52454333504f5700);         // "REC3POW\0"

pub const DOMAIN_FS_IN: [F; 4] = [
    F(0xe3b0645ad7278c26),
    F(0x07eedc163ed12029),
    F(0xf68382e4c2a86608),
    F(0x6d7761f98e27f793),
];

/// Invertible Plonky3-style small distinct diagonal for `M_I = diag(DIAG_16) + J_16`.
/// Verified full rank (no zero eigenvalues) via `1 + sum(1 / DIAG_16[i]) != 0 mod P`.
pub const DIAG_16: [F; 16] = [
    F(0xfffffffeffffffff), F(0x0000000000000001), F(0x0000000000000002), F(0x0000000000000004),
    F(0x0000000000000008), F(0x0000000000000010), F(0x0000000000000020), F(0x0000000000000040),
    F(0x0000000000000080), F(0x0000000000000100), F(0x0000000000000200), F(0x0000000000000400),
    F(0x0000000000000800), F(0x0000000000001000), F(0x0000000000002000), F(0x0000000000004000),
];

pub const RC_INIT: [[F; 16]; 4] = [
    [
        F(0xf7c109b60b59b537), F(0xcf563b71d3ee3071), F(0x94f1fd88b26268ae), F(0x8e221715e495c582),
        F(0x2b7974dd0b02d87b), F(0x2dcee8f15b84acf0), F(0xf85817774c694b0b), F(0x2b8e89cc43127cf7),
        F(0xe69cd64fe58c1812), F(0xb0771f554cd33942), F(0x10979a85e11b007a), F(0x1fb1ab93bc2d2e57),
        F(0xdc7c6d2d52d3a064), F(0xae5434d5a62f79f6), F(0x969f3efbbbbf53da), F(0x2c7837f3622e54f5),
    ],
    [
        F(0x4bd0eeb87a1e1c53), F(0x7eefa60e5818b560), F(0xe7cf0bdc4b6c709f), F(0xc34230a154abdd91),
        F(0x42fe5cc0274bac01), F(0x0f28ae413fa71a4d), F(0x6dbabe622646cb06), F(0x9e818f6e162d3a79),
        F(0x1cb6785a4c1ad7c0), F(0x477e452d7a36a63c), F(0x58cb29ec0f2e17a6), F(0xaeda42710a853d9a),
        F(0xb3fa00101b1cd77b), F(0x80177cf092264ecf), F(0x22ee1f7087caa6e3), F(0x42e20bc52bb493c7),
    ],
    [
        F(0x75c60577886e3ed8), F(0x2fc81c5285c31bbc), F(0xb670d66590377cd1), F(0x4ac069aed0dfad1b),
        F(0x6f000543fbdbdb63), F(0xd20e32df5e0af0bb), F(0x1de5ac910137ee9c), F(0x82a9003608f1fcc9),
        F(0x37b3068ee138e8e7), F(0xefef4b417130a338), F(0xf8f0e9cf3bd86770), F(0xd80944e0ce22f2d7),
        F(0x3b4d8440d3784b97), F(0x64f5b2ef22e32c9f), F(0xfe44623d0226ff2b), F(0x41437667a9a698a3),
    ],
    [
        F(0x70d364493f0d90b7), F(0xbdad506e12e9624c), F(0xeda261c0006d10e0), F(0xdeec34c9e98d359a),
        F(0x343f613656ca6c2a), F(0xfb62a5576dbc2055), F(0x864af01279efae37), F(0x95746544370924cb),
        F(0xbea8b467633f1f68), F(0x800b515fde6fd4aa), F(0xaa7bc94670dd74a9), F(0x23287ad0c311deac),
        F(0xdb61913711a85b7e), F(0x0980acd2f11a576d), F(0x37aca4ec5253b4cd), F(0x304773a275ee32c1),
    ],
];

pub const RC_INT: [F; 22] = [
    F(0xbd01fbeda9f4d7c8), F(0x723af21f4f5ccde5), F(0x2d12cb97a2e9d937), F(0xc96b282fc4fcd331),
    F(0xa87c548d41f6c7b2), F(0xc33110d595b5b867), F(0x2016667de63bd5a9), F(0x163507d9222d28ac),
    F(0x4b5de72cf982a73b), F(0x13c0187e22426e45), F(0xedaa1fb053ccb50b), F(0xe67b793aea2fef7b),
    F(0x35881639f256ed51), F(0xf4b5bed54f1596a7), F(0xe2d08b68ae907a65), F(0xa47c44ff8dda239f),
    F(0x974e7c6b7dd5dbca), F(0x6251656316920ba9), F(0x3f150040623a9b75), F(0x072d4ff779313906),
    F(0xdb69ea19a305eff1), F(0xeafe790f6e0d8f5c),
];

pub const RC_FINAL: [[F; 16]; 4] = [
    [
        F(0x85dd3ff737b9e3ef), F(0x2445fe12bb713076), F(0x30967065d6670678), F(0xcaddfead241dd955),
        F(0xfbbb67a1f7720965), F(0x9125c9f2160ecee2), F(0xbffcc758eb6259bf), F(0x23d4c7a8e4ac3bcd),
        F(0x8aa1806ac0426dd3), F(0xda5a120d22e3c55c), F(0x1f19221c5c570903), F(0xb7f1b275078a8580),
        F(0x4a5575aa8d7d6333), F(0x80d0e89d76ddcd99), F(0xf23e4f23a6aee265), F(0x1aacf2a9124a83f7),
    ],
    [
        F(0x38d05d354d261cbc), F(0x224e936ff9d58d5b), F(0x2b1e358e4e31c32e), F(0x688e2555bbc3af7d),
        F(0x29036d4b96dad348), F(0x73d544ee792c846f), F(0x5745457044bb654b), F(0x4be4acc2a9d87964),
        F(0x1425bae6f938e749), F(0x43bd84442ad4c6e1), F(0x9e8e4a5440c11acd), F(0xd1afa6b2a7efdaab),
        F(0x90e24abfc09cb25c), F(0xd89d409d4a06ba66), F(0x8f167f10936b538e), F(0x5d96559694d83cbc),
    ],
    [
        F(0x6bb720ef74449c20), F(0xe450e355b8658905), F(0xd73af8b7e09fe686), F(0x4e463bb80cb84185),
        F(0xa06383f202303d73), F(0x3efda405aa671353), F(0x18bb7e5d73cf69a3), F(0x43d14038bbfb241e),
        F(0x7c7ad6c158b478d9), F(0x112fe3c76ae3e470), F(0x5f9c31253bb48a43), F(0x47b8f51d4f56fe9e),
        F(0xb9ca58bb9b72c6f8), F(0x86d9cda38fb884c2), F(0x7502c4a98b4c8c68), F(0x7eb000a78825f03c),
    ],
    [
        F(0x8beff0d9d89f1927), F(0x5d502f278f636e69), F(0xd7919a2d0a4598f5), F(0x0c3c5942eb4432c8),
        F(0xf892ed54cc626c89), F(0x4a0efa6a124164ae), F(0x48d2d7c29cbbd971), F(0x850a0c3178a4c1fc),
        F(0xcf0446d4ac6c1fd7), F(0xaa20980f4ce3a315), F(0x64421e5f88f1a7dc), F(0xda01e85f8c0f1940),
        F(0xb3b4e25a0e92925e), F(0xf4e2d481777dd0b5), F(0x8ae1f73643ca7f5d), F(0x3d215c7c84147bc0),
    ],
];

/// Recorded single `DM-GL16` permutation call (used by Agent 3B to populate the 5-row outer AIR trace).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermRecord {
    pub input: [F; T],
    pub output: [F; T],
    pub is_dm: bool,
    pub dm_out: Option<Digest5>,
}

#[inline(always)]
pub fn sbox7(x: F) -> F {
    let x2 = x.square();
    let x4 = x2.square();
    let x3 = x2.mul(x);
    x4.mul(x3)
}

/// Apply Plonky3 `M4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]` to a 4-element chunk in-place.
#[inline(always)]
pub fn apply_m4(chunk: &mut [F; 4]) {
    let x0 = chunk[0];
    let x1 = chunk[1];
    let x2 = chunk[2];
    let x3 = chunk[3];
    let t01 = x0.add(x1);
    let t23 = x2.add(x3);
    let t0123 = t01.add(t23);
    let t01123 = t0123.add(x1);
    let t01233 = t0123.add(x3);
    chunk[3] = t01233.add(x0.add(x0));
    chunk[1] = t01123.add(x2.add(x2));
    chunk[0] = t01123.add(t01);
    chunk[2] = t01233.add(t23);
}

/// External linear layer `M_E`: 4× Plonky3 `M4` + 4-lane cross-chunk sum.
#[inline(always)]
pub fn apply_me(state: &mut [F; T]) {
    for g in 0..4 {
        let base = 4 * g;
        let mut c = [state[base], state[base + 1], state[base + 2], state[base + 3]];
        apply_m4(&mut c);
        state[base] = c[0];
        state[base + 1] = c[1];
        state[base + 2] = c[2];
        state[base + 3] = c[3];
    }
    let mut s = [F::ZERO; 4];
    for g in 0..4 {
        let base = 4 * g;
        s[0] = s[0].add(state[base]);
        s[1] = s[1].add(state[base + 1]);
        s[2] = s[2].add(state[base + 2]);
        s[3] = s[3].add(state[base + 3]);
    }
    for g in 0..4 {
        let base = 4 * g;
        state[base] = state[base].add(s[0]);
        state[base + 1] = state[base + 1].add(s[1]);
        state[base + 2] = state[base + 2].add(s[2]);
        state[base + 3] = state[base + 3].add(s[3]);
    }
}

#[inline(always)]
fn mul_pow2(x: F, k: u32) -> F {
    debug_assert!(k >= 1 && k <= 31);
    let lo = x.0 << k;
    let hi = x.0 >> (64 - k);
    let (mut res, carry) = lo.overflowing_add(hi * EPSILON);
    if carry {
        res = res.wrapping_add(EPSILON);
    }
    if res >= P {
        res -= P;
    }
    F(res)
}

/// Internal linear layer `M_I`: `state[i] = DIAG_16[i] * state[i] + sum_j state[j]`.
#[inline(always)]
pub fn apply_mi(state: &mut [F; T]) {
    let mut sum = state[0];
    for i in 1..T {
        sum = sum.add(state[i]);
    }
    // lane 0: DIAG_16[0] = P - 2 = -2 -> sum - 2 * state[0]
    let two_s0 = state[0].add(state[0]);
    state[0] = sum.sub(two_s0);
    // lane 1: DIAG_16[1] = 1 -> state[1] + sum
    state[1] = state[1].add(sum);
    // lanes 2..16: DIAG_16[i] = 2^(i-1)
    for i in 2..T {
        state[i] = mul_pow2(state[i], (i - 1) as u32).add(sum);
    }
}

/// Poseidon2 `GL16` permutation (`t = 16, R_F = 8, R_P = 22`, S-box `x^7`).
/// Applies `M_E` 9 times total: once before initial full rounds, after each of 4 initial FRs,
/// and after each of 4 final FRs.
#[inline]
pub fn permute(state: &mut [F; T]) {
    // Initial external linear layer (1)
    apply_me(state);

    // 4 initial full rounds (2..5)
    for r in 0..R_F_HALF {
        let rc = &RC_INIT[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }

    // 22 partial rounds
    for r in 0..R_P {
        state[0] = sbox7(state[0].add(RC_INT[r]));
        apply_mi(state);
    }

    // 4 final full rounds (6..9)
    for r in 0..R_F_HALF {
        let rc = &RC_FINAL[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }
}

/// 3-ary Davies-Meyer compression:
/// `x = [c0(5), c1(5), c2(5), DOMAIN_NODE_3]`, `out[i] = P_16(x)[i] + x[i]` for `i = 0..5`.
#[inline]
pub fn compress3(children: [Digest5; 3]) -> Digest5 {
    let mut x = [F::ZERO; T];
    x[0..5].copy_from_slice(&children[0]);
    x[5..10].copy_from_slice(&children[1]);
    x[10..15].copy_from_slice(&children[2]);
    x[15] = DOMAIN_NODE_3;
    let mut s = x;
    permute(&mut s);
    [
        s[0].add(x[0]),
        s[1].add(x[1]),
        s[2].add(x[2]),
        s[3].add(x[3]),
        s[4].add(x[4]),
    ]
}

/// Traced 3-ary Davies-Meyer compression recording the exact `PermRecord`.
pub fn compress3_traced(children: [Digest5; 3]) -> (Digest5, PermRecord) {
    let mut x = [F::ZERO; T];
    x[0..5].copy_from_slice(&children[0]);
    x[5..10].copy_from_slice(&children[1]);
    x[10..15].copy_from_slice(&children[2]);
    x[15] = DOMAIN_NODE_3;
    let mut s = x;
    permute(&mut s);
    let out = [
        s[0].add(x[0]),
        s[1].add(x[1]),
        s[2].add(x[2]),
        s[3].add(x[3]),
        s[4].add(x[4]),
    ];
    (
        out,
        PermRecord {
            input: x,
            output: s,
            is_dm: true,
            dm_out: Some(out),
        },
    )
}

/// Add-into-rate leaf sponge (`rate = 11, cap = 5`, `state[11..16] = [DOMAIN_LEAF, len, 0, 0, 0]`).
pub fn hash_leaf(elems: &[F]) -> Digest5 {
    let mut state = [F::ZERO; T];
    state[11] = DOMAIN_LEAF;
    state[12] = F(elems.len() as u64);
    if elems.is_empty() {
        permute(&mut state);
    } else {
        for chunk in elems.chunks(RATE) {
            for (i, &e) in chunk.iter().enumerate() {
                state[i] = state[i].add(e);
            }
            permute(&mut state);
        }
    }
    [state[0], state[1], state[2], state[3], state[4]]
}

/// Traced leaf sponge recording every `PermRecord`.
pub fn hash_leaf_traced(elems: &[F]) -> (Digest5, Vec<PermRecord>) {
    let mut state = [F::ZERO; T];
    state[11] = DOMAIN_LEAF;
    state[12] = F(elems.len() as u64);
    let mut recs = Vec::with_capacity((elems.len() + RATE - 1).max(1) / RATE);
    if elems.is_empty() {
        let inp = state;
        permute(&mut state);
        recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
    } else {
        for chunk in elems.chunks(RATE) {
            for (i, &e) in chunk.iter().enumerate() {
                state[i] = state[i].add(e);
            }
            let inp = state;
            permute(&mut state);
            recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
        }
    }
    ([state[0], state[1], state[2], state[3], state[4]], recs)
}

// ===================================================================== Universal ELF Commitment (`PROG_HASH_GL16`)

/// Build the exact fixed-length `3,202`-F ELF stream absorbed by `compute_prog_hash_gl16`:
/// - `[DOMAIN_ELF_PROG, F(pc_init)]` (2 F)
/// - `MAX_ROM = 320` raw 7-F slots `(rom_act, pc, ctl_pack, rd, rs1, rs2, imm)` (2,240 F, zero-padded)
/// - `MAX_INIT = 320` raw 3-F slots `(init_act, addr, val)` (960 F, zero-padded)
pub fn build_elf_stream_elems(
    pc_init: u32,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> Vec<F> {
    assert!(rom.len() <= MAX_ROM, "ROM len {} > MAX_ROM {}", rom.len(), MAX_ROM);
    assert!(elf_init.len() <= MAX_INIT, "elf_init len {} > MAX_INIT {}", elf_init.len(), MAX_INIT);

    let mut elems = Vec::with_capacity(ELF_STREAM_ELEMS);
    elems.push(DOMAIN_ELF_PROG);
    elems.push(F(pc_init as u64));

    for i in 0..MAX_ROM {
        if i < rom.len() {
            let e = &rom[i];
            elems.push(F::ONE);
            elems.push(F(e.pc as u64));
            elems.push(F(e.ctl_pack()));
            elems.push(F(e.rd as u64));
            elems.push(F(e.rs1 as u64));
            elems.push(F(e.rs2 as u64));
            elems.push(F(e.imm as u64));
        } else {
            elems.extend_from_slice(&[F::ZERO; 7]);
        }
    }

    for k in 0..MAX_INIT {
        if k < elf_init.len() {
            let (addr, val) = elf_init[k];
            elems.push(F::ONE);
            elems.push(F(addr as u64));
            elems.push(F(val as u64));
        } else {
            elems.extend_from_slice(&[F::ZERO; 3]);
        }
    }

    debug_assert_eq!(elems.len(), ELF_STREAM_ELEMS);
    elems
}

/// Compute `PROG_HASH_GL16` (`Digest5`, 40 B) via fixed-length `DM-GL16` add-into-rate sponge
/// (`state` initialized to zeros, absorbing `ELF_STREAM_ELEMS = 3,202` F in `RATE = 11` chunks,
/// `ELF_STREAM_PERMS = 292` permutations, output `state[0..5]`).
pub fn compute_prog_hash_gl16(
    pc_init: u32,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> Digest5 {
    let elems = build_elf_stream_elems(pc_init, rom, elf_init);
    let mut state = [F::ZERO; T];
    for chunk in elems.chunks(RATE) {
        for (i, &e) in chunk.iter().enumerate() {
            state[i] = state[i].add(e);
        }
        permute(&mut state);
    }
    [state[0], state[1], state[2], state[3], state[4]]
}

/// Traced `compute_prog_hash_gl16` returning `(digest, stream_elems, perm_records)` for Agent 3B.
pub fn compute_prog_hash_gl16_traced(
    pc_init: u32,
    rom: &[RomEntry],
    elf_init: &[(u32, u32)],
) -> (Digest5, Vec<F>, Vec<PermRecord>) {
    let elems = build_elf_stream_elems(pc_init, rom, elf_init);
    let mut state = [F::ZERO; T];
    let mut recs = Vec::with_capacity(ELF_STREAM_PERMS);
    for chunk in elems.chunks(RATE) {
        for (i, &e) in chunk.iter().enumerate() {
            state[i] = state[i].add(e);
        }
        let inp = state;
        permute(&mut state);
        recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
    }
    debug_assert_eq!(recs.len(), ELF_STREAM_PERMS);
    ([state[0], state[1], state[2], state[3], state[4]], elems, recs)
}

// ===================================================================== 3-ary DM-GL16 Merkle Tree

/// Precompute canonical empty subtree digests `empty[lvl]` for `lvl = 0..=depth`.
/// `empty[0] = [0; 5]`, `empty[lvl] = compress3([empty[lvl - 1]; 3])`.
pub fn empty_hashes_3ary(depth: usize) -> Vec<Digest5> {
    let mut empty = Vec::with_capacity(depth + 1);
    let mut cur = [F::ZERO; 5];
    empty.push(cur);
    for _ in 0..depth {
        cur = compress3([cur, cur, cur]);
        empty.push(cur);
    }
    empty
}

pub fn pow3(depth: usize) -> usize {
    let mut p = 1usize;
    for _ in 0..depth {
        p = p.checked_mul(3).expect("3^depth overflow");
    }
    p
}

pub struct Merkle3Tree {
    pub depth: usize,
    pub n_leaves: usize,
    /// `layers[0]` = `n_leaves` leaf digests; `layers[lvl]` stores active prefix
    /// `ceil(layers[lvl - 1].len() / 3)`; `layers[depth]` = `[root]`.
    pub layers: Vec<Vec<Digest5>>,
    /// Canonical empty subtree digests `empty[0..=depth]`.
    pub empty: Vec<Digest5>,
}

impl Merkle3Tree {
    /// Build a 3-ary `DM-GL16` Merkle tree of fixed `depth` (`leaf_digests.len() <= 3^depth`)
    /// in parallel across all available CPU threads.
    pub fn from_leaves_with_depth(leaf_digests: Vec<Digest5>, depth: usize) -> Self {
        let n_leaves = leaf_digests.len();
        assert!(depth >= 1 && depth <= 20);
        let cap = pow3(depth);
        assert!(
            n_leaves > 0 && n_leaves <= cap,
            "Merkle3Tree depth {} holds at most 3^{} = {} leaves, got {}",
            depth, depth, cap, n_leaves
        );

        let empty = empty_hashes_3ary(depth);
        let mut layers = Vec::with_capacity(depth + 1);
        layers.push(leaf_digests);

        let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);

        for lvl in 0..depth {
            let prev = &layers[lvl];
            let pad = empty[lvl];
            let next_len = (prev.len() + 2) / 3;
            let mut next = vec![[F::ZERO; 5]; next_len];
            if next_len >= 1024 {
                let chunk = (next_len + n_threads - 1) / n_threads;
                std::thread::scope(|s| {
                    for (t_idx, out_chunk) in next.chunks_mut(chunk).enumerate() {
                        let start = t_idx * chunk;
                        s.spawn(move || {
                            for (k, dst) in out_chunk.iter_mut().enumerate() {
                                let idx = start + k;
                                let b = 3 * idx;
                                let c0 = prev[b];
                                let c1 = if b + 1 < prev.len() { prev[b + 1] } else { pad };
                                let c2 = if b + 2 < prev.len() { prev[b + 2] } else { pad };
                                *dst = compress3([c0, c1, c2]);
                            }
                        });
                    }
                });
            } else {
                for idx in 0..next_len {
                    let b = 3 * idx;
                    let c0 = prev[b];
                    let c1 = if b + 1 < prev.len() { prev[b + 1] } else { pad };
                    let c2 = if b + 2 < prev.len() { prev[b + 2] } else { pad };
                    next[idx] = compress3([c0, c1, c2]);
                }
            }
            layers.push(next);
        }
        debug_assert_eq!(layers[depth].len(), 1);

        Self { depth, n_leaves, layers, empty }
    }

    /// Build a 3-ary `DM-GL16` Merkle tree with minimal depth `d` such that `3^d >= n_leaves`.
    pub fn from_leaves(leaf_digests: Vec<Digest5>) -> Self {
        let n = leaf_digests.len();
        assert!(n > 0);
        let mut depth = 1usize;
        let mut cap = 3usize;
        while cap < n {
            depth += 1;
            cap *= 3;
        }
        Self::from_leaves_with_depth(leaf_digests, depth)
    }

    pub fn root(&self) -> Digest5 {
        self.layers[self.depth][0]
    }

    /// Open `leaf_idx`, returning `depth` levels of 2 sibling digests in ascending child-slot order
    /// (skipping self's slot `trit = idx % 3`).
    pub fn open(&self, leaf_idx: usize) -> Vec<[Digest5; 2]> {
        assert!(leaf_idx < self.n_leaves);
        let mut sibs = Vec::with_capacity(self.depth);
        let mut idx = leaf_idx;
        for lvl in 0..self.depth {
            let trit = idx % 3;
            let group_base = idx - trit;
            let layer = &self.layers[lvl];
            let pad = self.empty[lvl];
            let mut s2 = [[F::ZERO; 5]; 2];
            let mut k = 0;
            for c in 0..3 {
                if c != trit {
                    let pos = group_base + c;
                    s2[k] = if pos < layer.len() { layer[pos] } else { pad };
                    k += 1;
                }
            }
            sibs.push(s2);
            idx /= 3;
        }
        sibs
    }

    /// Verify a 3-ary Merkle opening path against `root`.
    pub fn verify_path(
        root: Digest5,
        leaf_idx: usize,
        leaf_digest: Digest5,
        sibs: &[[Digest5; 2]],
    ) -> bool {
        let depth = sibs.len();
        if depth == 0 || depth > 20 {
            return false;
        }
        let mut cur = leaf_digest;
        let mut idx = leaf_idx;
        for lvl in 0..depth {
            let trit = idx % 3;
            let children = match trit {
                0 => [cur, sibs[lvl][0], sibs[lvl][1]],
                1 => [sibs[lvl][0], cur, sibs[lvl][1]],
                _ => [sibs[lvl][0], sibs[lvl][1], cur],
            };
            cur = compress3(children);
            idx /= 3;
        }
        idx == 0 && cur == root
    }

    /// Traced 3-ary Merkle path verification returning `(ok, computed_root, trits, perm_records)`.
    pub fn verify_path_traced(
        root: Digest5,
        leaf_idx: usize,
        leaf_digest: Digest5,
        sibs: &[[Digest5; 2]],
    ) -> (bool, Digest5, Vec<u8>, Vec<PermRecord>) {
        let depth = sibs.len();
        let mut trits = Vec::with_capacity(depth);
        let mut recs = Vec::with_capacity(depth);
        if depth == 0 || depth > 20 {
            return (false, [F::ZERO; 5], trits, recs);
        }
        let mut cur = leaf_digest;
        let mut idx = leaf_idx;
        for lvl in 0..depth {
            let trit = idx % 3;
            trits.push(trit as u8);
            let children = match trit {
                0 => [cur, sibs[lvl][0], sibs[lvl][1]],
                1 => [sibs[lvl][0], cur, sibs[lvl][1]],
                _ => [sibs[lvl][0], sibs[lvl][1], cur],
            };
            let (parent, rec) = compress3_traced(children);
            recs.push(rec);
            cur = parent;
            idx /= 3;
        }
        (idx == 0 && cur == root, cur, trits, recs)
    }
}

// ===================================================================== Duplex GL16 Fiat-Shamir Transcript

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SpongeMode {
    Absorb(usize),
    Squeeze(usize),
}

#[derive(Clone, Debug)]
pub struct Gl16Transcript {
    pub state: [F; T],
    mode: SpongeMode,
    trace: Option<Vec<PermRecord>>,
}

impl Gl16Transcript {
    /// Initialize transcript by absorbing `DOMAIN_FS_IN` into lanes `0..4` and permuting once.
    pub fn init() -> Self {
        Self::init_with_trace(false)
    }

    pub fn init_with_trace(record_trace: bool) -> Self {
        let mut state = [F::ZERO; T];
        state[0..4].copy_from_slice(&DOMAIN_FS_IN);
        let inp = state;
        permute(&mut state);
        let trace = if record_trace {
            Some(vec![PermRecord { input: inp, output: state, is_dm: false, dm_out: None }])
        } else {
            None
        };
        Self { state, mode: SpongeMode::Absorb(0), trace }
    }

    pub fn take_trace(&mut self) -> Vec<PermRecord> {
        self.trace.take().unwrap_or_default()
    }

    pub fn trace_len(&self) -> usize {
        self.trace.as_ref().map_or(0, |t| t.len())
    }

    #[inline(always)]
    fn run_perm(&mut self) {
        let inp = self.state;
        permute(&mut self.state);
        if let Some(ref mut tr) = self.trace {
            tr.push(PermRecord { input: inp, output: self.state, is_dm: false, dm_out: None });
        }
    }

    /// Add-into-rate duplex absorb (`RATE = 11`).
    pub fn absorb(&mut self, elems: &[F]) {
        let mut pos = match self.mode {
            SpongeMode::Absorb(p) => p,
            SpongeMode::Squeeze(_) => 0,
        };
        for &e in elems {
            if pos == RATE {
                self.run_perm();
                pos = 0;
            }
            self.state[pos] = self.state[pos].add(e);
            pos += 1;
        }
        self.mode = SpongeMode::Absorb(pos);
    }

    #[inline]
    pub fn absorb_digest(&mut self, d: &Digest5) {
        self.absorb(d);
    }

    #[inline]
    pub fn absorb_ef(&mut self, v: EF) {
        self.absorb(&v.0);
    }

    pub fn absorb_efs(&mut self, vals: &[EF]) {
        let mut buf = Vec::with_capacity(vals.len() * 3);
        for &v in vals {
            buf.extend_from_slice(&v.0);
        }
        self.absorb(&buf);
    }

    /// Ensure at least `need` (`<= RATE`) squeezed lanes are ready, permuting if needed.
    #[inline]
    fn ensure_squeeze(&mut self, need: usize) -> usize {
        debug_assert!(need <= RATE);
        match self.mode {
            SpongeMode::Absorb(p) => {
                if p > 0 {
                    self.run_perm();
                }
                self.mode = SpongeMode::Squeeze(0);
                0
            }
            SpongeMode::Squeeze(q) => {
                if q + need > RATE {
                    self.run_perm();
                    self.mode = SpongeMode::Squeeze(0);
                    0
                } else {
                    q
                }
            }
        }
    }

    pub fn squeeze_f(&mut self) -> F {
        let q = self.ensure_squeeze(1);
        let v = self.state[q];
        self.mode = SpongeMode::Squeeze(q + 1);
        v
    }

    pub fn squeeze_ef(&mut self) -> EF {
        let q = self.ensure_squeeze(3);
        let v = EF([self.state[q], self.state[q + 1], self.state[q + 2]]);
        self.mode = SpongeMode::Squeeze(q + 3);
        v
    }

    /// Squeeze `count` raw (non-deduped, unsorted) query indices in `[0, 2^log_domain)`.
    /// Consumes 1 Goldilocks lane per index (`lane.0 & ((1u64 << log_domain) - 1)`).
    pub fn squeeze_indices_raw(&mut self, count: usize, log_domain: usize) -> Vec<usize> {
        assert!(log_domain > 0 && log_domain <= 30);
        let mask = (1u64 << log_domain) - 1;
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let lane = self.squeeze_f();
            out.push((lane.0 & mask) as usize);
        }
        out
    }

    fn prepare_pow_slot(&mut self) -> ([F; T], usize) {
        self.absorb(&[TAG_POW]);
        let mut pos = match self.mode {
            SpongeMode::Absorb(p) => p,
            SpongeMode::Squeeze(_) => unreachable!(),
        };
        if pos == RATE {
            self.run_perm();
            pos = 0;
        }
        (self.state, pos)
    }

    /// Verify a PoW nonce: absorb `[TAG_POW, F(nonce)]`, permute, require low `bits` of `state[0]` == 0.
    /// Leaves transcript in `Squeeze(1)` so `state[1..11]` remain available without a redundant permute.
    pub fn check_pow(&mut self, bits: u32, nonce: u64) -> bool {
        if bits == 0 {
            return true;
        }
        assert!(bits <= 32);
        if nonce >= P {
            return false;
        }
        self.absorb(&[TAG_POW, F(nonce)]);
        self.run_perm();
        self.mode = SpongeMode::Squeeze(1);
        let mask = (1u64 << bits) - 1;
        (self.state[0].0 & mask) == 0
    }

    /// Advance transcript with an arbitrary PoW nonce without checking the low-bit predicate (for defect proofs).
    pub fn advance_pow_unchecked(&mut self, nonce: u64) {
        self.absorb(&[TAG_POW, F(nonce)]);
        self.run_perm();
        self.mode = SpongeMode::Squeeze(1);
    }

    /// Parallel PoW grinder across all available CPU threads. Returns the winning nonce and advances transcript.
    pub fn grind_pow(&mut self, bits: u32) -> u64 {
        if bits == 0 {
            return 0;
        }
        assert!(bits <= 32);
        let mask = (1u64 << bits) - 1;

        let mut tmp = Self { state: self.state, mode: self.mode, trace: None };
        let (base_state, nonce_slot) = tmp.prepare_pow_slot();

        if bits <= 14 {
            let mut nonce = 0u64;
            loop {
                let mut s = base_state;
                s[nonce_slot] = s[nonce_slot].add(F(nonce));
                permute(&mut s);
                if (s[0].0 & mask) == 0 {
                    assert!(self.check_pow(bits, nonce));
                    return nonce;
                }
                nonce += 1;
            }
        }

        let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
        let found = AtomicBool::new(false);
        let best_nonce = AtomicU64::new(u64::MAX);
        let chunk_size: u64 = 1 << 15;
        let next_chunk = AtomicU64::new(0);

        std::thread::scope(|scope| {
            for _ in 0..n_threads {
                let found_ref = &found;
                let best_ref = &best_nonce;
                let next_ref = &next_chunk;
                scope.spawn(move || {
                    while !found_ref.load(Ordering::Relaxed) {
                        let start = next_ref.fetch_add(chunk_size, Ordering::Relaxed);
                        let end = start + chunk_size;
                        for nonce in start..end {
                            let mut s = base_state;
                            s[nonce_slot] = s[nonce_slot].add(F(nonce));
                            permute(&mut s);
                            if (s[0].0 & mask) == 0 {
                                best_ref.fetch_min(nonce, Ordering::Relaxed);
                                found_ref.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                    }
                });
            }
        });

        let nonce = best_nonce.load(Ordering::Relaxed);
        assert!(self.check_pow(bits, nonce), "grind_pow produced invalid nonce");
        nonce
    }
}

/// Regenerate round constants from SHA-256 and assert bit-exact match with pinned constants.
pub fn verify_pinned_constants() {
    let mut rcs = Vec::with_capacity(4 * T + R_P + 4 * T);
    let mut idx = 0u32;
    let mut buf = [0u8; 22];
    buf[0..18].copy_from_slice(b"rec3-dm-gl16-rc-v1");
    while rcs.len() < 4 * T + R_P + 4 * T {
        buf[18..22].copy_from_slice(&idx.to_le_bytes());
        idx += 1;
        let h = sha256(&buf);
        let v = u64::from_le_bytes(h[0..8].try_into().unwrap());
        if v < P {
            rcs.push(F(v));
        }
    }
    for r in 0..4 {
        for i in 0..T {
            assert_eq!(RC_INIT[r][i], rcs[r * T + i], "RC_INIT[{}][{}] mismatch", r, i);
        }
    }
    for r in 0..R_P {
        assert_eq!(RC_INT[r], rcs[4 * T + r], "RC_INT[{}] mismatch", r);
    }
    for r in 0..4 {
        for i in 0..T {
            assert_eq!(
                RC_FINAL[r][i],
                rcs[4 * T + R_P + r * T + i],
                "RC_FINAL[{}][{}] mismatch",
                r,
                i
            );
        }
    }
    let h_fs = sha256(b"rec3-rv32im-inner-v1");
    for k in 0..4 {
        let v = u64::from_le_bytes(h_fs[8 * k..8 * k + 8].try_into().unwrap()) % P;
        assert_eq!(DOMAIN_FS_IN[k], F(v), "DOMAIN_FS_IN[{}] mismatch", k);
    }
}

fn matrix_rank_16(mut m: [[F; T]; T]) -> usize {
    let mut rank = 0;
    for col in 0..T {
        let mut pivot = None;
        for row in rank..T {
            if m[row][col].0 != 0 {
                pivot = Some(row);
                break;
            }
        }
        let Some(p) = pivot else { continue };
        m.swap(rank, p);
        let inv = m[rank][col].inv();
        for j in col..T {
            m[rank][j] = m[rank][j].mul(inv);
        }
        for row in 0..T {
            if row != rank && m[row][col].0 != 0 {
                let factor = m[row][col];
                for j in col..T {
                    m[row][j] = m[row][j].sub(factor.mul(m[rank][j]));
                }
            }
        }
        rank += 1;
    }
    rank
}

pub fn self_test() {
    verify_pinned_constants();

    // 1. Verify fast apply_mi matches reference DIAG_16[i] * state[i] + sum bit-for-bit
    let edge_vals = [
        0u64, 1, 2, EPSILON, P - 1, P - 2,
        0xFFFF_FFFF_0000_0000, 0x8000_0000_0000_0000, 0x1234_5678_9abc_def0,
    ];
    for &v in &edge_vals {
        for k in 1..=14u32 {
            assert_eq!(mul_pow2(F(v), k), F(v).mul(F(1u64 << k)));
        }
    }
    let mut ref_in = [F::ZERO; T];
    for i in 0..T {
        ref_in[i] = F(edge_vals[i % edge_vals.len()]).add(F(i as u64 * 1234567));
    }
    let mut fast_out = ref_in;
    apply_mi(&mut fast_out);
    let mut sum_ref = F::ZERO;
    for i in 0..T {
        sum_ref = sum_ref.add(ref_in[i]);
    }
    for i in 0..T {
        assert_eq!(fast_out[i], ref_in[i].mul(DIAG_16[i]).add(sum_ref));
    }

    // 2. Check DIAG_16 distinctness, non-zero, Sherman-Morrison criterion, and full matrix rank of M_I and M_E
    for i in 0..T {
        assert_ne!(DIAG_16[i], F::ZERO, "DIAG_16[{}] is zero", i);
        for j in (i + 1)..T {
            assert_ne!(DIAG_16[i], DIAG_16[j], "DIAG_16 duplicate at {},{}", i, j);
        }
    }
    let mut inv_sum = F::ZERO;
    for i in 0..T {
        inv_sum = inv_sum.add(DIAG_16[i].inv());
    }
    assert_ne!(inv_sum.add(F::ONE), F::ZERO, "M_I singular (Sherman-Morrison)");

    let mut mi_mat = [[F::ZERO; T]; T];
    let mut me_mat = [[F::ZERO; T]; T];
    for col in 0..T {
        let mut e = [F::ZERO; T];
        e[col] = F::ONE;
        let mut out_i = e;
        apply_mi(&mut out_i);
        let mut out_e = e;
        apply_me(&mut out_e);
        for row in 0..T {
            mi_mat[row][col] = out_i[row];
            me_mat[row][col] = out_e[row];
        }
    }
    assert_eq!(matrix_rank_16(mi_mat), T, "M_I not full rank 16!");
    assert_eq!(matrix_rank_16(me_mat), T, "M_E not full rank 16!");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dm_gl16_constants_and_permutation() {
        self_test();

        // Check permute non-degeneracy and avalanche
        let mut s0 = [F::ZERO; T];
        let mut s1 = [F::ZERO; T];
        s1[0] = F::ONE;
        permute(&mut s0);
        permute(&mut s1);
        assert_ne!(s0, [F::ZERO; T]);
        for i in 0..T {
            assert_ne!(s0[i], s1[i], "avalanche failed at lane {}", i);
        }

        // Check compress3 vs compress3_traced and sensitivity to each child
        let c0 = [F(1), F(2), F(3), F(4), F(5)];
        let c1 = [F(6), F(7), F(8), F(9), F(10)];
        let c2 = [F(11), F(12), F(13), F(14), F(15)];
        let d = compress3([c0, c1, c2]);
        let (dt, rec) = compress3_traced([c0, c1, c2]);
        assert_eq!(d, dt);
        assert!(rec.is_dm);
        assert_eq!(rec.dm_out, Some(d));
        assert_eq!(rec.input[15], DOMAIN_NODE_3);
        for i in 0..5 {
            assert_eq!(rec.output[i].add(rec.input[i]), d[i]);
        }
        let mut c2_bad = c2;
        c2_bad[4] = c2_bad[4].add(F::ONE);
        assert_ne!(d, compress3([c0, c1, c2_bad]));

        // Check hash_leaf perm counts: 66 F -> 6 perms exact, 98 F -> 9 perms exact
        let leaf66: Vec<F> = (0..66u64).map(F).collect();
        let (h66, r66) = hash_leaf_traced(&leaf66);
        assert_eq!(h66, hash_leaf(&leaf66));
        assert_eq!(r66.len(), 6);

        let leaf98: Vec<F> = (0..98u64).map(F).collect();
        let (h98, r98) = hash_leaf_traced(&leaf98);
        assert_eq!(h98, hash_leaf(&leaf98));
        assert_eq!(r98.len(), 9);
    }

    #[test]
    fn test_merkle3_tree_depth13_and_tamper() {
        // Test exact depth 13 covering non-power-of-3 counts (e.g. 2,000 leaves in depth 13,
        // and verify exact root equivalence with full explicit padding on depth 4!).
        let n_small = 50usize; // <= 3^4 = 81
        let leaves_small: Vec<Digest5> = (0..n_small)
            .map(|i| hash_leaf(&[F(i as u64), F(i as u64 * 37 + 1)]))
            .collect();
        let mut leaves_padded = leaves_small.clone();
        leaves_padded.resize(81, [F::ZERO; 5]);

        let t_compact = Merkle3Tree::from_leaves_with_depth(leaves_small.clone(), 4);
        let t_full = Merkle3Tree::from_leaves_with_depth(leaves_padded, 4);
        assert_eq!(t_compact.root(), t_full.root(), "compact vs full-padded 3-ary root mismatch!");

        for idx in [0, 1, 2, 3, 17, 48, 49] {
            let sibs = t_compact.open(idx);
            assert_eq!(sibs.len(), 4);
            assert!(Merkle3Tree::verify_path(t_compact.root(), idx, leaves_small[idx], &sibs));
            let (ok, rt, trits, recs) =
                Merkle3Tree::verify_path_traced(t_compact.root(), idx, leaves_small[idx], &sibs);
            assert!(ok);
            assert_eq!(rt, t_compact.root());
            assert_eq!(trits.len(), 4);
            assert_eq!(recs.len(), 4);
            // Tamper sibling
            let mut bad_sibs = sibs.clone();
            bad_sibs[2][1][0] = bad_sibs[2][1][0].add(F::ONE);
            assert!(!Merkle3Tree::verify_path(t_compact.root(), idx, leaves_small[idx], &bad_sibs));
            // Wrong index
            assert!(!Merkle3Tree::verify_path(t_compact.root(), idx + 1, leaves_small[idx], &sibs));
        }

        // Depth 13 test (exact WHIR depth for 2^20 <= 3^13 = 1,594,323)
        let n13 = 4096usize;
        let leaves13: Vec<Digest5> = (0..n13)
            .map(|i| hash_leaf(&[F(i as u64 + 1000)]))
            .collect();
        let tree13 = Merkle3Tree::from_leaves_with_depth(leaves13.clone(), MERKLE3_DEPTH_20);
        for idx in [0, 1, 2, 1234, 4095] {
            let sibs = tree13.open(idx);
            assert_eq!(sibs.len(), MERKLE3_DEPTH_20);
            assert!(Merkle3Tree::verify_path(tree13.root(), idx, leaves13[idx], &sibs));
            let mut bad = sibs.clone();
            bad[12][0][4] = bad[12][0][4].add(F::ONE);
            assert!(!Merkle3Tree::verify_path(tree13.root(), idx, leaves13[idx], &bad));
        }
        // Out-of-range index >= 3^13 rejected
        let sibs0 = tree13.open(0);
        assert!(!Merkle3Tree::verify_path(tree13.root(), pow3(MERKLE3_DEPTH_20), leaves13[0], &sibs0));
    }

    #[test]
    fn test_gl16_transcript_pow_and_prog_hash() {
        let mut tr_p = Gl16Transcript::init();
        let mut tr_v = Gl16Transcript::init_with_trace(true);
        tr_p.absorb(&[F(1), F(2), F(3)]);
        tr_v.absorb(&[F(1), F(2), F(3)]);
        let nonce = tr_p.grind_pow(10);
        assert!(tr_v.check_pow(10, nonce));
        assert_eq!(tr_p.squeeze_ef(), tr_v.squeeze_ef());
        assert_eq!(tr_p.squeeze_indices_raw(23, 20), tr_v.squeeze_indices_raw(23, 20));
        assert!(tr_v.take_trace().len() >= 4);

        // PROG_HASH_GL16 determinism & sensitivity
        let rom = vec![
            RomEntry { pc: 0x10000, class_idx: 0, sub: 0, use_imm: 1, rd_nz: 1, rd: 1, rs1: 0, rs2: 0, imm: 42 },
            RomEntry { pc: 0x10004, class_idx: 7, sub: 0, use_imm: 0, rd_nz: 0, rd: 10, rs1: 17, rs2: 11, imm: 0 },
        ];
        let init = vec![(0x10000u32, 0x02a00093u32), (0x10004u32, 0x00000073u32)];
        let h1 = compute_prog_hash_gl16(0x10000, &rom, &init);
        let (h2, elems, recs) = compute_prog_hash_gl16_traced(0x10000, &rom, &init);
        assert_eq!(h1, h2);
        assert_eq!(elems.len(), ELF_STREAM_ELEMS);
        assert_eq!(recs.len(), ELF_STREAM_PERMS);
        assert_ne!(h1, compute_prog_hash_gl16(0x10004, &rom, &init));
        let mut rom_bad = rom.clone();
        rom_bad[0].imm = 43;
        assert_ne!(h1, compute_prog_hash_gl16(0x10000, &rom_bad, &init));
        let mut init_bad = init.clone();
        init_bad[1].1 ^= 1;
        assert_ne!(h1, compute_prog_hash_gl16(0x10000, &rom, &init_bad));

        // Verify dm_gl16_consts.json contains all pinned hex constants bit-for-bit
        let json_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("dm_gl16_consts.json");
        let txt = std::fs::read_to_string(&json_path).expect("dm_gl16_consts.json missing");
        for &v in &DIAG_16 {
            assert!(txt.contains(&format!("0x{:016x}", v.0)), "DIAG_16 missing from JSON");
        }
        for row in &RC_INIT {
            for &v in row {
                assert!(txt.contains(&format!("0x{:016x}", v.0)), "RC_INIT missing from JSON");
            }
        }
        for &v in &RC_INT {
            assert!(txt.contains(&format!("0x{:016x}", v.0)), "RC_INT missing from JSON");
        }
        for row in &RC_FINAL {
            for &v in row {
                assert!(txt.contains(&format!("0x{:016x}", v.0)), "RC_FINAL missing from JSON");
            }
        }
        for &v in &DOMAIN_FS_IN {
            assert!(txt.contains(&format!("0x{:016x}", v.0)), "DOMAIN_FS_IN missing from JSON");
        }
        for v in [DOMAIN_LEAF, DOMAIN_NODE_3, DOMAIN_ELF_PROG, TAG_POW] {
            assert!(txt.contains(&format!("0x{:016x}", v.0)), "domain tag missing from JSON");
        }
    }
}
