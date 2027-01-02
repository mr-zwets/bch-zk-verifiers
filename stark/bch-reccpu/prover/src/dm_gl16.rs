#![allow(dead_code)]
//! Hardened `3-ary DM-GL16` Poseidon2 over Goldilocks (`t = 16, r = 11, c = 5`, `R_F = 8, R_P = 26`, S-box `x^7`):
//! - Hardened `R_P = 26` against 2026 wide-state GSR subspace-skipping attacks.
//! - Deterministic round constants via `sha256("rec3-dm-gl16-rc-v1" || u32le(idx))` rejection sampling `< P`
//!   (bit-exact with Stage 3 on `RC_INIT` & `RC_INT[0..22]` and bit-exact with `BCH-RecCPU` `reccpu_air_spec.mjs`).
//! - Exact inverses `apply_me_inv` / `apply_me_inv_ef` (`175 * M_E^{-1} = (5 I_4 - J_4) ⊗ circ(-4, 3, -11, 17)`)
//!   and Sherman-Morrison `apply_mi_inv` / `apply_mi_inv_ef` (`1/40959` closed form).
//! - **8-lane AVX-512F Goldilocks `DM-GL16` kernel** (`permute_8x`, `compress3_8x`, `hash_leaf_8x`,
//!   and AVX-512 `grind_pow`) with runtime `is_x86_feature_detected!("avx512f")` dispatch and scalar fallback.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::field::{EF, EPSILON, F, P};
use crate::rv32im_air::RomEntry;
use crate::sha256::sha256;

pub const T: usize = 16;
pub const RATE: usize = 11;
pub const RATE_EF: usize = 9; // EF-aligned rate (`3` EFs = `9` F, `CAP = 7` = 448-bit capacity!)
pub const CAP: usize = 5;
pub const R_F_HALF: usize = 4;
pub const R_P: usize = 26;

pub const MAX_ROM: usize = 320;
pub const MAX_INIT: usize = 320;
pub const ELF_STREAM_ELEMS: usize = 3 + MAX_ROM * 7 + MAX_INIT * 3; // 3,203 F
pub const ELF_STREAM_PERMS: usize = (ELF_STREAM_ELEMS + RATE - 1) / RATE; // 292 perms

pub type Digest5 = [F; 5];

pub const DOMAIN_LEAF: F = F(0x524543334c454146);     // "REC3LEAF"
pub const DOMAIN_NODE_3: F = F(0x524543334e4f4433);   // "REC3NOD3"
pub const DOMAIN_ELF_PROG: F = F(0x52454333454c4650); // "REC3ELFP"
pub const DOMAIN_GUEST_P2: F = F(0x5032_4755_0000_0000); // "P2GU\0\0\0\0"
pub const TAG_POW: F = F(0x52454333504f5700);         // "REC3POW\0"

pub const DOMAIN_FS_IN: [F; 4] = [
    F(0xe3b0645ad7278c26),
    F(0x07eedc163ed12029),
    F(0xf68382e4c2a86608),
    F(0x6d7761f98e27f793),
];

pub const INV_175: F = F(0xf7390d2975075076);
pub const INV_40959: F = F(0x8eb8e45a783f26cc);

/// Invertible Plonky3-style small distinct diagonal for `M_I = diag(DIAG_16) + J_16`.
/// `DIAG_16 = [-2, 1, 2, 4, 8, ..., 2^14]`.
pub const DIAG_16: [F; 16] = [
    F(0xfffffffeffffffff), F(0x0000000000000001), F(0x0000000000000002), F(0x0000000000000004),
    F(0x0000000000000008), F(0x0000000000000010), F(0x0000000000000020), F(0x0000000000000040),
    F(0x0000000000000080), F(0x0000000000000100), F(0x0000000000000200), F(0x0000000000000400),
    F(0x0000000000000800), F(0x0000000000001000), F(0x0000000000002000), F(0x0000000000004000),
];

pub const DIAG_16_INV: [F; 16] = [
    F(0x7fffffff80000000), F(0x0000000000000001), F(0x7fffffff80000001), F(0xbfffffff40000001),
    F(0xdfffffff20000001), F(0xefffffff10000001), F(0xf7ffffff08000001), F(0xfbffffff04000001),
    F(0xfdffffff02000001), F(0xfeffffff01000001), F(0xff7fffff00800001), F(0xffbfffff00400001),
    F(0xffdfffff00200001), F(0xffefffff00100001), F(0xfff7ffff00080001), F(0xfffbffff00040001),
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

pub const RC_INT: [F; R_P] = [
    F(0xbd01fbeda9f4d7c8), F(0x723af21f4f5ccde5), F(0x2d12cb97a2e9d937), F(0xc96b282fc4fcd331),
    F(0xa87c548d41f6c7b2), F(0xc33110d595b5b867), F(0x2016667de63bd5a9), F(0x163507d9222d28ac),
    F(0x4b5de72cf982a73b), F(0x13c0187e22426e45), F(0xedaa1fb053ccb50b), F(0xe67b793aea2fef7b),
    F(0x35881639f256ed51), F(0xf4b5bed54f1596a7), F(0xe2d08b68ae907a65), F(0xa47c44ff8dda239f),
    F(0x974e7c6b7dd5dbca), F(0x6251656316920ba9), F(0x3f150040623a9b75), F(0x072d4ff779313906),
    F(0xdb69ea19a305eff1), F(0xeafe790f6e0d8f5c), F(0x85dd3ff737b9e3ef), F(0x2445fe12bb713076),
    F(0x30967065d6670678), F(0xcaddfead241dd955),
];

pub const RC_FINAL: [[F; 16]; 4] = [
    [
        F(0xfbbb67a1f7720965), F(0x9125c9f2160ecee2), F(0xbffcc758eb6259bf), F(0x23d4c7a8e4ac3bcd),
        F(0x8aa1806ac0426dd3), F(0xda5a120d22e3c55c), F(0x1f19221c5c570903), F(0xb7f1b275078a8580),
        F(0x4a5575aa8d7d6333), F(0x80d0e89d76ddcd99), F(0xf23e4f23a6aee265), F(0x1aacf2a9124a83f7),
        F(0x38d05d354d261cbc), F(0x224e936ff9d58d5b), F(0x2b1e358e4e31c32e), F(0x688e2555bbc3af7d),
    ],
    [
        F(0x29036d4b96dad348), F(0x73d544ee792c846f), F(0x5745457044bb654b), F(0x4be4acc2a9d87964),
        F(0x1425bae6f938e749), F(0x43bd84442ad4c6e1), F(0x9e8e4a5440c11acd), F(0xd1afa6b2a7efdaab),
        F(0x90e24abfc09cb25c), F(0xd89d409d4a06ba66), F(0x8f167f10936b538e), F(0x5d96559694d83cbc),
        F(0x6bb720ef74449c20), F(0xe450e355b8658905), F(0xd73af8b7e09fe686), F(0x4e463bb80cb84185),
    ],
    [
        F(0xa06383f202303d73), F(0x3efda405aa671353), F(0x18bb7e5d73cf69a3), F(0x43d14038bbfb241e),
        F(0x7c7ad6c158b478d9), F(0x112fe3c76ae3e470), F(0x5f9c31253bb48a43), F(0x47b8f51d4f56fe9e),
        F(0xb9ca58bb9b72c6f8), F(0x86d9cda38fb884c2), F(0x7502c4a98b4c8c68), F(0x7eb000a78825f03c),
        F(0x8beff0d9d89f1927), F(0x5d502f278f636e69), F(0xd7919a2d0a4598f5), F(0x0c3c5942eb4432c8),
    ],
    [
        F(0xf892ed54cc626c89), F(0x4a0efa6a124164ae), F(0x48d2d7c29cbbd971), F(0x850a0c3178a4c1fc),
        F(0xcf0446d4ac6c1fd7), F(0xaa20980f4ce3a315), F(0x64421e5f88f1a7dc), F(0xda01e85f8c0f1940),
        F(0xb3b4e25a0e92925e), F(0xf4e2d481777dd0b5), F(0x8ae1f73643ca7f5d), F(0x3d215c7c84147bc0),
        F(0xb4ab1cb91ccba9ce), F(0x39075d74de43d2f9), F(0x71425baf5b3e6153), F(0x735e39fad2ece536),
    ],
];

/// Returns true if the current CPU supports AVX-512F for 8-lane Goldilocks `DM-GL16`.
#[inline(always)]
pub fn has_avx512f() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("avx512f")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

/// Recorded single `DM-GL16` permutation call (for recursive outer AIR witness generation).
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

#[inline(always)]
pub fn sbox7_ef(x: EF) -> EF {
    let x2 = x.square();
    let x4 = x2.square();
    let x3 = x2.mul(x);
    x4.mul(x3)
}

// ===================================================================== Scalar M_E, M_E^{-1}, M_I, M_I^{-1}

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

/// Exact inverse external linear layer `M_E^{-1} = (1/175) * ((5 I_4 - J_4) ⊗ circ(-4, 3, -11, 17))`.
#[inline]
pub fn apply_me_inv(state: &mut [F; T]) {
    let mut s = [F::ZERO; 4];
    for g in 0..4 {
        let b = 4 * g;
        s[0] = s[0].add(state[b]);
        s[1] = s[1].add(state[b + 1]);
        s[2] = s[2].add(state[b + 2]);
        s[3] = s[3].add(state[b + 3]);
    }
    let f5 = F(5);
    let f3 = F(3);
    let f4 = F(4);
    let f11 = F(11);
    let f17 = F(17);
    let mut w = [F::ZERO; T];
    for g in 0..4 {
        let b = 4 * g;
        for j in 0..4 {
            w[b + j] = state[b + j].mul(f5).sub(s[j]);
        }
    }
    #[inline(always)]
    fn comb(a: F, b: F, c: F, d: F, f3: F, f4: F, f11: F, f17: F) -> F {
        d.mul(f17)
            .add(b.mul(f3))
            .sub(a.mul(f4))
            .sub(c.mul(f11))
            .mul(INV_175)
    }
    for g in 0..4 {
        let b = 4 * g;
        let (w0, w1, w2, w3) = (w[b], w[b + 1], w[b + 2], w[b + 3]);
        state[b] = comb(w0, w1, w2, w3, f3, f4, f11, f17);
        state[b + 1] = comb(w1, w2, w3, w0, f3, f4, f11, f17);
        state[b + 2] = comb(w2, w3, w0, w1, f3, f4, f11, f17);
        state[b + 3] = comb(w3, w0, w1, w2, f3, f4, f11, f17);
    }
}

/// Exact `M_E` over `EF`.
pub fn apply_me_ef(state: &mut [EF; T]) {
    for g in 0..4 {
        let b = 4 * g;
        let (x0, x1, x2, x3) = (state[b], state[b + 1], state[b + 2], state[b + 3]);
        let t01 = x0.add(x1);
        let t23 = x2.add(x3);
        let t0123 = t01.add(t23);
        let t01123 = t0123.add(x1);
        let t01233 = t0123.add(x3);
        state[b] = t01123.add(t01);
        state[b + 1] = t01123.add(x2.add(x2));
        state[b + 2] = t01233.add(t23);
        state[b + 3] = t01233.add(x0.add(x0));
    }
    let mut s = [EF::ZERO; 4];
    for g in 0..4 {
        let b = 4 * g;
        for j in 0..4 {
            s[j] = s[j].add(state[b + j]);
        }
    }
    for g in 0..4 {
        let b = 4 * g;
        for j in 0..4 {
            state[b + j] = state[b + j].add(s[j]);
        }
    }
}

/// Exact inverse external linear layer `M_E^{-1}` over `EF`.
pub fn apply_me_inv_ef(state: &mut [EF; T]) {
    let mut s = [EF::ZERO; 4];
    for g in 0..4 {
        let b = 4 * g;
        for j in 0..4 {
            s[j] = s[j].add(state[b + j]);
        }
    }
    let mut w = [EF::ZERO; T];
    for g in 0..4 {
        let b = 4 * g;
        for j in 0..4 {
            w[b + j] = state[b + j].scale(F(5)).sub(s[j]);
        }
    }
    #[inline(always)]
    fn comb_ef(a: EF, b: EF, c: EF, d: EF) -> EF {
        d.scale(F(17))
            .add(b.scale(F(3)))
            .sub(a.scale(F(4)))
            .sub(c.scale(F(11)))
            .scale(INV_175)
    }
    for g in 0..4 {
        let b = 4 * g;
        let (w0, w1, w2, w3) = (w[b], w[b + 1], w[b + 2], w[b + 3]);
        state[b] = comb_ef(w0, w1, w2, w3);
        state[b + 1] = comb_ef(w1, w2, w3, w0);
        state[b + 2] = comb_ef(w2, w3, w0, w1);
        state[b + 3] = comb_ef(w3, w0, w1, w2);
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
    let two_s0 = state[0].add(state[0]);
    state[0] = sum.sub(two_s0);
    state[1] = state[1].add(sum);
    for i in 2..T {
        state[i] = mul_pow2(state[i], (i - 1) as u32).add(sum);
    }
}

/// Exact Sherman-Morrison inverse `M_I^{-1}` over `F`:
/// `s = (1 / 40959) * (-8192 * x_0 + sum_{j=1}^{15} 2^{15 - j} * x_j)`,
/// `u_i = DIAG_16_INV[i] * (x_i - s)`.
#[inline]
pub fn apply_mi_inv(state: &mut [F; T]) {
    let mut t = F::ZERO;
    for j in 1..T {
        t = t.add(state[j].mul(F(1u64 << (15 - j))));
    }
    t = t.sub(state[0].mul(F(8192)));
    let s = t.mul(INV_40959);
    for i in 0..T {
        state[i] = state[i].sub(s).mul(DIAG_16_INV[i]);
    }
}

/// Exact `M_I` over `EF`.
pub fn apply_mi_ef(state: &mut [EF; T]) {
    let mut sum = state[0];
    for i in 1..T {
        sum = sum.add(state[i]);
    }
    state[0] = sum.sub(state[0].add(state[0]));
    state[1] = state[1].add(sum);
    for i in 2..T {
        state[i] = state[i].scale(F(1u64 << (i - 1))).add(sum);
    }
}

/// Exact Sherman-Morrison inverse `M_I^{-1}` over `EF`.
pub fn apply_mi_inv_ef(state: &mut [EF; T]) {
    let mut t = EF::ZERO;
    for j in 1..T {
        t = t.add(state[j].scale(F(1u64 << (15 - j))));
    }
    t = t.sub(state[0].scale(F(8192)));
    let s = t.scale(INV_40959);
    for i in 0..T {
        state[i] = state[i].sub(s).scale(DIAG_16_INV[i]);
    }
}

/// Scalar Poseidon2 `GL16` permutation (`t = 16, R_F = 8, R_P = 26`, S-box `x^7`).
#[inline]
pub fn permute(state: &mut [F; T]) {
    apply_me(state);
    for r in 0..R_F_HALF {
        let rc = &RC_INIT[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }
    for r in 0..R_P {
        state[0] = sbox7(state[0].add(RC_INT[r]));
        apply_mi(state);
    }
    for r in 0..R_F_HALF {
        let rc = &RC_FINAL[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }
}

/// Guest precompile `SYSCALL_POSEIDON2_COMPRESS` (`a7 = 4`) 16-word -> 8-word (`64 B -> 32 B`)
/// Davies-Meyer `DM-GL16` compression function:
/// - `x[0] = F(inp[0]) + DOMAIN_GUEST_P2`, `x[1..16] = F(inp[i])`
/// - `y = permute(x)` (`R_F = 8, R_P = 26`)
/// - `s_out[k] = y[k] + x[k]` for `k = 0..4` (Davies-Meyer feed-forward, including `DOMAIN_GUEST_P2` on `k = 0`)
/// - Canonical little-endian `(lo32, hi32)` split of each `s_out[k].0 < P` -> `[lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3]`.
#[inline]
pub fn compress16_u32(inp: &[u32; 16]) -> [u32; 8] {
    let mut x = [F::ZERO; T];
    x[0] = F(inp[0] as u64).add(DOMAIN_GUEST_P2);
    for i in 1..T {
        x[i] = F(inp[i] as u64);
    }
    let mut y = x;
    permute(&mut y);
    let mut out = [0u32; 8];
    for k in 0..4 {
        let s = y[k].add(x[k]).0;
        debug_assert!(s < P);
        out[2 * k] = (s & 0xFFFF_FFFF) as u32;
        out[2 * k + 1] = (s >> 32) as u32;
    }
    out
}

// ===================================================================== 8-Lane AVX-512F Goldilocks DM-GL16 Kernel

#[cfg(target_arch = "x86_64")]
mod avx512 {
    use super::*;
    use std::arch::x86_64::*;

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_add(a: __m512i, b: __m512i, p_vec: __m512i, eps_vec: __m512i) -> __m512i {
        let s = _mm512_add_epi64(a, b);
        let c = _mm512_cmplt_epu64_mask(s, a);
        let ge = _mm512_cmpge_epu64_mask(s, p_vec);
        _mm512_mask_add_epi64(s, c | ge, s, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_sub(a: __m512i, b: __m512i, eps_vec: __m512i) -> __m512i {
        let d = _mm512_sub_epi64(a, b);
        let borrow = _mm512_cmplt_epu64_mask(a, b);
        _mm512_mask_sub_epi64(d, borrow, d, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_mul(a: __m512i, b: __m512i, p_vec: __m512i, eps_vec: __m512i) -> __m512i {
        let a_hi = _mm512_srli_epi64(a, 32);
        let b_hi = _mm512_srli_epi64(b, 32);

        let ll = _mm512_mul_epu32(a, b);
        let lh = _mm512_mul_epu32(a, b_hi);
        let hl = _mm512_mul_epu32(a_hi, b);
        let hh = _mm512_mul_epu32(a_hi, b_hi);

        let ll_hi = _mm512_srli_epi64(ll, 32);
        let t1 = _mm512_add_epi64(lh, ll_hi);
        let t1_lo = _mm512_and_si512(t1, eps_vec);
        let t1_hi = _mm512_srli_epi64(t1, 32);

        let t2 = _mm512_add_epi64(hl, t1_lo);
        let t2_hi = _mm512_srli_epi64(t2, 32);

        let x_lo = _mm512_or_si512(_mm512_and_si512(ll, eps_vec), _mm512_slli_epi64(t2, 32));
        let x_hi = _mm512_add_epi64(_mm512_add_epi64(hh, t1_hi), t2_hi);

        // Fast Goldilocks reduction: x_lo - x_hi_hi + x_hi_lo * EPSILON (mod P)
        let x_hi_hi = _mm512_srli_epi64(x_hi, 32);
        let t0_raw = _mm512_sub_epi64(x_lo, x_hi_hi);
        let borrow = _mm512_cmplt_epu64_mask(x_lo, x_hi_hi);
        let t0 = _mm512_mask_sub_epi64(t0_raw, borrow, t0_raw, eps_vec);

        let t_hi = _mm512_mul_epu32(x_hi, eps_vec); // _mm512_mul_epu32 reads low 32 bits = x_hi_lo
        let res = _mm512_add_epi64(t0, t_hi);
        let carry = _mm512_cmplt_epu64_mask(res, t0);
        let ge = _mm512_cmpge_epu64_mask(res, p_vec);
        // carry and ge are disjoint: when carry == 1, res <= 2^64 - 2^33 < P, so res + EPSILON <= P - 2 < P.
        _mm512_mask_add_epi64(res, carry | ge, res, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_square(a: __m512i, p_vec: __m512i, eps_vec: __m512i) -> __m512i {
        let a_hi = _mm512_srli_epi64(a, 32);
        let ll = _mm512_mul_epu32(a, a);
        let lh = _mm512_mul_epu32(a, a_hi);
        let hh = _mm512_mul_epu32(a_hi, a_hi);

        let ll_hi = _mm512_srli_epi64(ll, 32);
        let t1 = _mm512_add_epi64(lh, ll_hi);
        let t1_lo = _mm512_and_si512(t1, eps_vec);
        let t1_hi = _mm512_srli_epi64(t1, 32);

        let t2 = _mm512_add_epi64(lh, t1_lo);
        let t2_hi = _mm512_srli_epi64(t2, 32);

        let x_lo = _mm512_or_si512(_mm512_and_si512(ll, eps_vec), _mm512_slli_epi64(t2, 32));
        let x_hi = _mm512_add_epi64(_mm512_add_epi64(hh, t1_hi), t2_hi);

        let x_hi_hi = _mm512_srli_epi64(x_hi, 32);
        let t0_raw = _mm512_sub_epi64(x_lo, x_hi_hi);
        let borrow = _mm512_cmplt_epu64_mask(x_lo, x_hi_hi);
        let t0 = _mm512_mask_sub_epi64(t0_raw, borrow, t0_raw, eps_vec);

        let t_hi = _mm512_mul_epu32(x_hi, eps_vec);
        let res = _mm512_add_epi64(t0, t_hi);
        let carry = _mm512_cmplt_epu64_mask(res, t0);
        let ge = _mm512_cmpge_epu64_mask(res, p_vec);
        _mm512_mask_add_epi64(res, carry | ge, res, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_sbox7(x: __m512i, p_vec: __m512i, eps_vec: __m512i) -> __m512i {
        let x2 = gl_square(x, p_vec, eps_vec);
        let x4 = gl_square(x2, p_vec, eps_vec);
        let x3 = gl_mul(x2, x, p_vec, eps_vec);
        gl_mul(x4, x3, p_vec, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn gl_mul_pow2<const K: u32, const RK: u32>(
        x: __m512i,
        p_vec: __m512i,
        eps_vec: __m512i,
    ) -> __m512i {
        let lo = _mm512_slli_epi64(x, K);
        let hi = _mm512_srli_epi64(x, RK);
        let hi_eps = _mm512_mul_epu32(hi, eps_vec);
        let res = _mm512_add_epi64(lo, hi_eps);
        let carry = _mm512_cmplt_epu64_mask(res, lo);
        let ge = _mm512_cmpge_epu64_mask(res, p_vec);
        _mm512_mask_add_epi64(res, carry | ge, res, eps_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn apply_me_8x(st: &mut [__m512i; T], p_vec: __m512i, eps_vec: __m512i) {
        for g in 0..4 {
            let b = 4 * g;
            let x0 = st[b];
            let x1 = st[b + 1];
            let x2 = st[b + 2];
            let x3 = st[b + 3];
            let t01 = gl_add(x0, x1, p_vec, eps_vec);
            let t23 = gl_add(x2, x3, p_vec, eps_vec);
            let t0123 = gl_add(t01, t23, p_vec, eps_vec);
            let t01123 = gl_add(t0123, x1, p_vec, eps_vec);
            let t01233 = gl_add(t0123, x3, p_vec, eps_vec);
            st[b + 3] = gl_add(t01233, gl_add(x0, x0, p_vec, eps_vec), p_vec, eps_vec);
            st[b + 1] = gl_add(t01123, gl_add(x2, x2, p_vec, eps_vec), p_vec, eps_vec);
            st[b] = gl_add(t01123, t01, p_vec, eps_vec);
            st[b + 2] = gl_add(t01233, t23, p_vec, eps_vec);
        }
        let s0 = gl_add(
            gl_add(st[0], st[4], p_vec, eps_vec),
            gl_add(st[8], st[12], p_vec, eps_vec),
            p_vec,
            eps_vec,
        );
        let s1 = gl_add(
            gl_add(st[1], st[5], p_vec, eps_vec),
            gl_add(st[9], st[13], p_vec, eps_vec),
            p_vec,
            eps_vec,
        );
        let s2 = gl_add(
            gl_add(st[2], st[6], p_vec, eps_vec),
            gl_add(st[10], st[14], p_vec, eps_vec),
            p_vec,
            eps_vec,
        );
        let s3 = gl_add(
            gl_add(st[3], st[7], p_vec, eps_vec),
            gl_add(st[11], st[15], p_vec, eps_vec),
            p_vec,
            eps_vec,
        );
        for g in 0..4 {
            let b = 4 * g;
            st[b] = gl_add(st[b], s0, p_vec, eps_vec);
            st[b + 1] = gl_add(st[b + 1], s1, p_vec, eps_vec);
            st[b + 2] = gl_add(st[b + 2], s2, p_vec, eps_vec);
            st[b + 3] = gl_add(st[b + 3], s3, p_vec, eps_vec);
        }
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn apply_mi_8x(st: &mut [__m512i; T], p_vec: __m512i, eps_vec: __m512i) {
        let a0 = gl_add(st[0], st[1], p_vec, eps_vec);
        let a1 = gl_add(st[2], st[3], p_vec, eps_vec);
        let a2 = gl_add(st[4], st[5], p_vec, eps_vec);
        let a3 = gl_add(st[6], st[7], p_vec, eps_vec);
        let a4 = gl_add(st[8], st[9], p_vec, eps_vec);
        let a5 = gl_add(st[10], st[11], p_vec, eps_vec);
        let a6 = gl_add(st[12], st[13], p_vec, eps_vec);
        let a7 = gl_add(st[14], st[15], p_vec, eps_vec);
        let b0 = gl_add(a0, a1, p_vec, eps_vec);
        let b1 = gl_add(a2, a3, p_vec, eps_vec);
        let b2 = gl_add(a4, a5, p_vec, eps_vec);
        let b3 = gl_add(a6, a7, p_vec, eps_vec);
        let sum = gl_add(gl_add(b0, b1, p_vec, eps_vec), gl_add(b2, b3, p_vec, eps_vec), p_vec, eps_vec);

        let two_s0 = gl_add(st[0], st[0], p_vec, eps_vec);
        st[0] = gl_sub(sum, two_s0, eps_vec);
        st[1] = gl_add(st[1], sum, p_vec, eps_vec);
        st[2] = gl_add(gl_mul_pow2::<1, 63>(st[2], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[3] = gl_add(gl_mul_pow2::<2, 62>(st[3], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[4] = gl_add(gl_mul_pow2::<3, 61>(st[4], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[5] = gl_add(gl_mul_pow2::<4, 60>(st[5], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[6] = gl_add(gl_mul_pow2::<5, 59>(st[6], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[7] = gl_add(gl_mul_pow2::<6, 58>(st[7], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[8] = gl_add(gl_mul_pow2::<7, 57>(st[8], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[9] = gl_add(gl_mul_pow2::<8, 56>(st[9], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[10] = gl_add(gl_mul_pow2::<9, 55>(st[10], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[11] = gl_add(gl_mul_pow2::<10, 54>(st[11], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[12] = gl_add(gl_mul_pow2::<11, 53>(st[12], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[13] = gl_add(gl_mul_pow2::<12, 52>(st[13], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[14] = gl_add(gl_mul_pow2::<13, 51>(st[14], p_vec, eps_vec), sum, p_vec, eps_vec);
        st[15] = gl_add(gl_mul_pow2::<14, 50>(st[15], p_vec, eps_vec), sum, p_vec, eps_vec);
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn permute_vecs_8x(st: &mut [__m512i; T]) {
        let p_vec = _mm512_set1_epi64(P as i64);
        let eps_vec = _mm512_set1_epi64(EPSILON as i64);

        apply_me_8x(st, p_vec, eps_vec);

        for r in 0..R_F_HALF {
            let rc = &RC_INIT[r];
            for i in 0..T {
                let rci = _mm512_set1_epi64(rc[i].0 as i64);
                st[i] = gl_sbox7(gl_add(st[i], rci, p_vec, eps_vec), p_vec, eps_vec);
            }
            apply_me_8x(st, p_vec, eps_vec);
        }

        for r in 0..R_P {
            let rci = _mm512_set1_epi64(RC_INT[r].0 as i64);
            st[0] = gl_sbox7(gl_add(st[0], rci, p_vec, eps_vec), p_vec, eps_vec);
            apply_mi_8x(st, p_vec, eps_vec);
        }

        for r in 0..R_F_HALF {
            let rc = &RC_FINAL[r];
            for i in 0..T {
                let rci = _mm512_set1_epi64(rc[i].0 as i64);
                st[i] = gl_sbox7(gl_add(st[i], rci, p_vec, eps_vec), p_vec, eps_vec);
            }
            apply_me_8x(st, p_vec, eps_vec);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn permute_8x_avx512(states: &mut [[F; T]; 8]) {
        let mut st = [_mm512_setzero_si512(); T];
        for i in 0..T {
            st[i] = _mm512_setr_epi64(
                states[0][i].0 as i64,
                states[1][i].0 as i64,
                states[2][i].0 as i64,
                states[3][i].0 as i64,
                states[4][i].0 as i64,
                states[5][i].0 as i64,
                states[6][i].0 as i64,
                states[7][i].0 as i64,
            );
        }
        permute_vecs_8x(&mut st);
        let mut buf = [0u64; 8];
        for i in 0..T {
            _mm512_storeu_si512(buf.as_mut_ptr() as *mut __m512i, st[i]);
            for lane in 0..8 {
                states[lane][i] = F(buf[lane]);
            }
        }
    }

    /// Grind a chunk `[start, end)` (multiple of 8) of PoW nonces 8 lanes at a time using AVX-512F.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn grind_pow_chunk_avx512(
        base_state: &[F; T],
        nonce_slot: usize,
        start: u64,
        end: u64,
        mask: u64,
    ) -> Option<u64> {
        let p_vec = _mm512_set1_epi64(P as i64);
        let eps_vec = _mm512_set1_epi64(EPSILON as i64);
        let mask_vec = _mm512_set1_epi64(mask as i64);
        let zero_vec = _mm512_setzero_si512();
        let offsets = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);

        let mut base_vecs = [_mm512_setzero_si512(); T];
        for i in 0..T {
            base_vecs[i] = _mm512_set1_epi64(base_state[i].0 as i64);
        }

        let mut nonce = start;
        while nonce + 8 <= end {
            let mut st = base_vecs;
            let n_vec = _mm512_add_epi64(_mm512_set1_epi64(nonce as i64), offsets);
            st[nonce_slot] = gl_add(st[nonce_slot], n_vec, p_vec, eps_vec);

            permute_vecs_8x(&mut st);

            let masked = _mm512_and_si512(st[0], mask_vec);
            let hits = _mm512_cmpeq_epi64_mask(masked, zero_vec);
            if hits != 0 {
                let lane = hits.trailing_zeros() as u64;
                return Some(nonce + lane);
            }
            nonce += 8;
        }
        None
    }

    /// Grind a chunk `[start, end)` (multiple of 8) for top-bits-zero PoW (`st[0] < thresh`).
    #[target_feature(enable = "avx512f")]
    pub unsafe fn grind_pow_lt_chunk_avx512(
        base_state: &[F; T],
        nonce_slot: usize,
        start: u64,
        end: u64,
        thresh: u64,
    ) -> Option<u64> {
        let p_vec = _mm512_set1_epi64(P as i64);
        let eps_vec = _mm512_set1_epi64(EPSILON as i64);
        let thresh_vec = _mm512_set1_epi64(thresh as i64);
        let offsets = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);

        let mut base_vecs = [_mm512_setzero_si512(); T];
        for i in 0..T {
            base_vecs[i] = _mm512_set1_epi64(base_state[i].0 as i64);
        }

        let mut nonce = start;
        while nonce + 8 <= end {
            let mut st = base_vecs;
            let n_vec = _mm512_add_epi64(_mm512_set1_epi64(nonce as i64), offsets);
            st[nonce_slot] = gl_add(st[nonce_slot], n_vec, p_vec, eps_vec);

            permute_vecs_8x(&mut st);

            let hits = _mm512_cmplt_epu64_mask(st[0], thresh_vec);
            if hits != 0 {
                let lane = hits.trailing_zeros() as u64;
                return Some(nonce + lane);
            }
            nonce += 8;
        }
        None
    }
}

/// Parallel AVX-512F top-bits-zero PoW grinder (`permute(base + nonce@slot)[0] < (1 << (64 - bits))`).
pub fn grind_pow_lt_state(base_state: &[F; T], nonce_slot: usize, bits: u32) -> u64 {
    if bits == 0 {
        return 0;
    }
    assert!(bits <= 32);
    let thresh = 1u64 << (64 - bits);
    let use_avx512 = has_avx512f();

    if bits <= 14 {
        #[cfg(target_arch = "x86_64")]
        if use_avx512 {
            let mut start = 0u64;
            let step = 1u64 << 12;
            loop {
                if let Some(n) = unsafe {
                    avx512::grind_pow_lt_chunk_avx512(base_state, nonce_slot, start, start + step, thresh)
                } {
                    return n;
                }
                start += step;
            }
        }
        let mut nonce = 0u64;
        loop {
            let mut s = *base_state;
            s[nonce_slot] = s[nonce_slot].add(F(nonce));
            permute(&mut s);
            if s[0].0 < thresh {
                return nonce;
            }
            nonce += 1;
        }
    }

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let found = AtomicBool::new(false);
    let best_nonce = AtomicU64::new(u64::MAX);
    let chunk_size: u64 = 1 << 16;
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
                    #[cfg(target_arch = "x86_64")]
                    if use_avx512 {
                        if let Some(n) = unsafe {
                            avx512::grind_pow_lt_chunk_avx512(base_state, nonce_slot, start, end, thresh)
                        } {
                            best_ref.fetch_min(n, Ordering::Relaxed);
                            found_ref.store(true, Ordering::Relaxed);
                            return;
                        }
                        continue;
                    }
                    for nonce in start..end {
                        let mut s = *base_state;
                        s[nonce_slot] = s[nonce_slot].add(F(nonce));
                        permute(&mut s);
                        if s[0].0 < thresh {
                            best_ref.fetch_min(nonce, Ordering::Relaxed);
                            found_ref.store(true, Ordering::Relaxed);
                            return;
                        }
                    }
                }
            });
        }
    });

    best_nonce.load(Ordering::Relaxed)
}

/// Permute 8 independent `DM-GL16` states in parallel (uses 8-lane AVX-512F when available, scalar fallback otherwise).
#[inline]
pub fn permute_8x(states: &mut [[F; T]; 8]) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f") {
            unsafe { avx512::permute_8x_avx512(states) };
            return;
        }
    }
    for s in states.iter_mut() {
        permute(s);
    }
}

/// 8-way batched 3-ary Davies-Meyer compression (`compress3_8x`).
#[inline]
pub fn compress3_8x(children: &[[Digest5; 3]; 8]) -> [Digest5; 8] {
    let mut x = [[F::ZERO; T]; 8];
    for lane in 0..8 {
        x[lane][0..5].copy_from_slice(&children[lane][0]);
        x[lane][5..10].copy_from_slice(&children[lane][1]);
        x[lane][10..15].copy_from_slice(&children[lane][2]);
        x[lane][15] = DOMAIN_NODE_3;
    }
    let mut s = x;
    permute_8x(&mut s);
    let mut out = [[F::ZERO; 5]; 8];
    for lane in 0..8 {
        for i in 0..5 {
            out[lane][i] = s[lane][i].add(x[lane][i]);
        }
    }
    out
}

/// 8-way batched leaf sponge (`hash_leaf_8x`) for 8 equal-length leaves.
pub fn hash_leaf_8x(leaves: &[&[F]; 8]) -> [Digest5; 8] {
    let len = leaves[0].len();
    for l in leaves.iter() {
        debug_assert_eq!(l.len(), len);
    }
    let mut states = [[F::ZERO; T]; 8];
    for lane in 0..8 {
        states[lane][11] = DOMAIN_LEAF;
        states[lane][12] = F(len as u64);
    }
    if len == 0 {
        permute_8x(&mut states);
    } else {
        let mut off = 0usize;
        while off < len {
            let end = (off + RATE).min(len);
            let cnt = end - off;
            for lane in 0..8 {
                let src = &leaves[lane][off..end];
                for i in 0..cnt {
                    states[lane][i] = states[lane][i].add(src[i]);
                }
            }
            permute_8x(&mut states);
            off = end;
        }
    }
    let mut out = [[F::ZERO; 5]; 8];
    for lane in 0..8 {
        out[lane].copy_from_slice(&states[lane][0..5]);
    }
    out
}

/// Rate-8 base-field leaf sponge (`RATE = 8, cap = 8`, `state[11..13] = [DOMAIN_LEAF, len]`).
/// Matches `WCPU-64` `ABS8_PACK4` (4 chunks of 8 = 32 elements for `Tree_w`, 1 chunk of 8 for `Tree_pre`).
pub fn hash_leaf_r8(leaf: &[F]) -> Digest5 {
    let mut state = [F::ZERO; T];
    state[11] = DOMAIN_LEAF;
    state[12] = F(leaf.len() as u64);
    if leaf.is_empty() {
        permute(&mut state);
    } else {
        for chunk in leaf.chunks(8) {
            for (i, &v) in chunk.iter().enumerate() {
                state[i] = state[i].add(v);
            }
            permute(&mut state);
        }
    }
    [state[0], state[1], state[2], state[3], state[4]]
}

/// 8-way batched rate-8 base-field leaf sponge (`hash_leaf_r8_8x`).
pub fn hash_leaf_r8_8x(leaves: &[&[F]; 8]) -> [Digest5; 8] {
    let len = leaves[0].len();
    for l in leaves.iter() {
        debug_assert_eq!(l.len(), len);
    }
    let mut states = [[F::ZERO; T]; 8];
    for lane in 0..8 {
        states[lane][11] = DOMAIN_LEAF;
        states[lane][12] = F(len as u64);
    }
    if len == 0 {
        permute_8x(&mut states);
    } else {
        let mut off = 0usize;
        while off < len {
            let end = (off + 8).min(len);
            let cnt = end - off;
            for lane in 0..8 {
                let src = &leaves[lane][off..end];
                for i in 0..cnt {
                    states[lane][i] = states[lane][i].add(src[i]);
                }
            }
            permute_8x(&mut states);
            off = end;
        }
    }
    let mut out = [[F::ZERO; 5]; 8];
    for lane in 0..8 {
        out[lane].copy_from_slice(&states[lane][0..5]);
    }
    out
}

/// 8-way batched EF-aligned leaf sponge (`RATE_EF = 9, cap = 7`, `state[11..13] = [DOMAIN_LEAF, len]`).
pub fn hash_leaf_r9_8x(leaves: &[&[F]; 8]) -> [Digest5; 8] {
    let len = leaves[0].len();
    for l in leaves.iter() {
        debug_assert_eq!(l.len(), len);
    }
    let mut states = [[F::ZERO; T]; 8];
    for lane in 0..8 {
        states[lane][11] = DOMAIN_LEAF;
        states[lane][12] = F(len as u64);
    }
    if len == 0 {
        permute_8x(&mut states);
    } else {
        let mut off = 0usize;
        while off < len {
            let end = (off + RATE_EF).min(len);
            let cnt = end - off;
            for lane in 0..8 {
                let src = &leaves[lane][off..end];
                for i in 0..cnt {
                    states[lane][i] = states[lane][i].add(src[i]);
                }
            }
            permute_8x(&mut states);
            off = end;
        }
    }
    let mut out = [[F::ZERO; 5]; 8];
    for lane in 0..8 {
        out[lane].copy_from_slice(&states[lane][0..5]);
    }
    out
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

/// EF-aligned add-into-rate leaf sponge (`RATE_EF = 9, cap = 7`, `state[11..13] = [DOMAIN_LEAF, len]`).
pub fn hash_leaf_r9(elems: &[F]) -> Digest5 {
    let mut state = [F::ZERO; T];
    state[11] = DOMAIN_LEAF;
    state[12] = F(elems.len() as u64);
    if elems.is_empty() {
        permute(&mut state);
    } else {
        for chunk in elems.chunks(RATE_EF) {
            for (i, &e) in chunk.iter().enumerate() {
                state[i] = state[i].add(e);
            }
            permute(&mut state);
        }
    }
    [state[0], state[1], state[2], state[3], state[4]]
}

/// Traced EF-aligned leaf sponge (`RATE_EF = 9, cap = 7`) recording every `PermRecord`.
pub fn hash_leaf_r9_traced(elems: &[F]) -> (Digest5, Vec<PermRecord>) {
    let mut state = [F::ZERO; T];
    state[11] = DOMAIN_LEAF;
    state[12] = F(elems.len() as u64);
    let mut recs = Vec::with_capacity((elems.len() + RATE_EF - 1).max(1) / RATE_EF);
    if elems.is_empty() {
        let inp = state;
        permute(&mut state);
        recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
    } else {
        for chunk in elems.chunks(RATE_EF) {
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
    elems.push(F(elf_init.len() as u64));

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

// ===================================================================== 3-ary DM-GL16 Merkle Tree (AVX-512 Accelerated)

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

/// Minimal 3-ary tree depth `d` such that `3^d >= 2^tree_h`.
pub const fn merkle3_depth_for_log2(tree_h: usize) -> usize {
    let target = 1u128 << tree_h;
    let mut d = 1usize;
    let mut cap = 3u128;
    while cap < target {
        d += 1;
        cap *= 3;
    }
    d
}

pub struct Merkle3Tree {
    pub depth: usize,
    pub n_leaves: usize,
    pub layers: Vec<Vec<Digest5>>,
    pub empty: Vec<Digest5>,
}

impl Merkle3Tree {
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

        let compute_slice = |prev: &[Digest5], pad: Digest5, start: usize, out_chunk: &mut [Digest5]| {
            let mut k = 0usize;
            let len = out_chunk.len();
            while k + 8 <= len {
                let mut ch8 = [[[F::ZERO; 5]; 3]; 8];
                for lane in 0..8 {
                    let b = 3 * (start + k + lane);
                    ch8[lane][0] = prev[b];
                    ch8[lane][1] = if b + 1 < prev.len() { prev[b + 1] } else { pad };
                    ch8[lane][2] = if b + 2 < prev.len() { prev[b + 2] } else { pad };
                }
                let res = compress3_8x(&ch8);
                out_chunk[k..k + 8].copy_from_slice(&res);
                k += 8;
            }
            while k < len {
                let b = 3 * (start + k);
                let c0 = prev[b];
                let c1 = if b + 1 < prev.len() { prev[b + 1] } else { pad };
                let c2 = if b + 2 < prev.len() { prev[b + 2] } else { pad };
                out_chunk[k] = compress3([c0, c1, c2]);
                k += 1;
            }
        };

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
                            compute_slice(prev, pad, start, out_chunk);
                        });
                    }
                });
            } else {
                compute_slice(prev, pad, 0, &mut next);
            }
            layers.push(next);
        }
        debug_assert_eq!(layers[depth].len(), 1);

        Self { depth, n_leaves, layers, empty }
    }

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

    /// Absorb field elements into the additive duplex sponge.
    ///
    /// Note: callers MUST use fixed-length schedules or explicit length/domain framing
    /// (`CVE-2026-32129`), because the sponge does not append an internal `10*` pad.
    /// Empty slices are a strict no-op so they cannot reset `Squeeze(q)` back to `Squeeze(0)`.
    pub fn absorb(&mut self, elems: &[F]) {
        if elems.is_empty() {
            return;
        }
        let mut pos = match self.mode {
            SpongeMode::Absorb(p) => p,
            SpongeMode::Squeeze(_) => 0,
        };
        for &e in elems {
            if pos == RATE_EF {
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

    #[inline]
    fn ensure_squeeze(&mut self, need: usize) -> usize {
        debug_assert!(need <= RATE_EF);
        match self.mode {
            SpongeMode::Absorb(p) => {
                if p > 0 {
                    self.run_perm();
                }
                self.mode = SpongeMode::Squeeze(0);
                0
            }
            SpongeMode::Squeeze(q) => {
                if q + need > RATE_EF {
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

    /// Return the 3-F `EF` chunk and lane index `0..3` of the most recently squeezed base-F lane.
    pub fn last_squeezed_ef_and_lane(&self) -> (EF, usize) {
        let q_prev = match self.mode {
            SpongeMode::Squeeze(q) if q >= 1 => q - 1,
            _ => panic!("last_squeezed_ef_and_lane called outside Squeeze mode"),
        };
        let ef_idx = q_prev / 3;
        let lane = q_prev % 3;
        let base = ef_idx * 3;
        (EF([self.state[base], self.state[base + 1], self.state[base + 2]]), lane)
    }

    /// Current `state[0..3]` as an `EF` (used right after `check_pow` for advice generation).
    pub fn state_r0_ef(&self) -> EF {
        EF([self.state[0], self.state[1], self.state[2]])
    }

    /// Snapshot `(sqz_pos, state[0..3], state[3..6], state[6..9])` while in `Squeeze` mode.
    pub fn squeeze_state_snapshot(&self) -> (usize, EF, EF, EF) {
        let q = match self.mode {
            SpongeMode::Squeeze(q) => q,
            _ => panic!("squeeze_state_snapshot called outside Squeeze mode"),
        };
        (
            q,
            EF([self.state[0], self.state[1], self.state[2]]),
            EF([self.state[3], self.state[4], self.state[5]]),
            EF([self.state[6], self.state[7], self.state[8]]),
        )
    }

    pub fn squeeze_ef(&mut self) -> EF {
        let q = self.ensure_squeeze(3);
        let v = EF([self.state[q], self.state[q + 1], self.state[q + 2]]);
        self.mode = SpongeMode::Squeeze(q + 3);
        v
    }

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
        if pos == RATE_EF {
            self.run_perm();
            pos = 0;
        }
        (self.state, pos)
    }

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

    pub fn advance_pow_unchecked(&mut self, nonce: u64) {
        self.absorb(&[TAG_POW, F(nonce)]);
        self.run_perm();
        self.mode = SpongeMode::Squeeze(1);
    }

    /// Parallel PoW grinder using 8-lane AVX-512F when available (with automatic scalar fallback).
    pub fn grind_pow(&mut self, bits: u32) -> u64 {
        self.grind_pow_impl(bits, has_avx512f())
    }

    /// Explicit scalar PoW grinder (for apples-to-apples AVX-512 speedup benchmarking).
    pub fn grind_pow_scalar(&mut self, bits: u32) -> u64 {
        self.grind_pow_impl(bits, false)
    }

    fn grind_pow_impl(&mut self, bits: u32, use_avx512: bool) -> u64 {
        if bits == 0 {
            return 0;
        }
        assert!(bits <= 32);
        let mask = (1u64 << bits) - 1;

        let mut tmp = Self { state: self.state, mode: self.mode, trace: None };
        let (base_state, nonce_slot) = tmp.prepare_pow_slot();

        if bits <= 14 {
            #[cfg(target_arch = "x86_64")]
            if use_avx512 {
                let mut start = 0u64;
                let step = 1u64 << 12;
                loop {
                    if let Some(n) = unsafe {
                        avx512::grind_pow_chunk_avx512(&base_state, nonce_slot, start, start + step, mask)
                    } {
                        assert!(self.check_pow(bits, n));
                        return n;
                    }
                    start += step;
                }
            }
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
        let chunk_size: u64 = 1 << 16; // multiple of 8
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
                        #[cfg(target_arch = "x86_64")]
                        if use_avx512 {
                            if let Some(n) = unsafe {
                                avx512::grind_pow_chunk_avx512(&base_state, nonce_slot, start, end, mask)
                            } {
                                best_ref.fetch_min(n, Ordering::Relaxed);
                                found_ref.store(true, Ordering::Relaxed);
                                return;
                            }
                            continue;
                        }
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

/// Regenerate round constants from SHA-256 and assert bit-exact match with pinned `R_P = 26` constants.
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
    assert_eq!(F(175).mul(INV_175), F::ONE);
    assert_eq!(F(40959).mul(INV_40959), F::ONE);
    for i in 0..T {
        assert_eq!(DIAG_16[i].mul(DIAG_16_INV[i]), F::ONE);
    }
}

pub fn self_test() {
    verify_pinned_constants();

    // 1. Verify M_E * M_E^{-1} == I_16 and M_I * M_I^{-1} == I_16 on all 16 basis vectors (both F and EF)
    for j in 0..T {
        let mut e = [F::ZERO; T];
        e[j] = F::ONE;

        let mut v_me = e;
        apply_me(&mut v_me);
        apply_me_inv(&mut v_me);
        assert_eq!(v_me, e, "M_E^-1 * M_E != I at col {}", j);

        let mut v_me2 = e;
        apply_me_inv(&mut v_me2);
        apply_me(&mut v_me2);
        assert_eq!(v_me2, e, "M_E * M_E^-1 != I at col {}", j);

        let mut v_mi = e;
        apply_mi(&mut v_mi);
        apply_mi_inv(&mut v_mi);
        assert_eq!(v_mi, e, "M_I^-1 * M_I != I at col {}", j);

        let mut v_mi2 = e;
        apply_mi_inv(&mut v_mi2);
        apply_mi(&mut v_mi2);
        assert_eq!(v_mi2, e, "M_I * M_I^-1 != I at col {}", j);

        let mut e_ef = [EF::ZERO; T];
        e_ef[j] = EF([F(3 + j as u64), F(17 + j as u64), F(99 + j as u64)]);
        let mut ef_me = e_ef;
        apply_me_ef(&mut ef_me);
        apply_me_inv_ef(&mut ef_me);
        assert_eq!(ef_me, e_ef, "EF M_E^-1 * M_E != I at col {}", j);

        let mut ef_mi = e_ef;
        apply_mi_ef(&mut ef_mi);
        apply_mi_inv_ef(&mut ef_mi);
        assert_eq!(ef_mi, e_ef, "EF M_I^-1 * M_I != I at col {}", j);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn splitmix64(s: &mut u64) -> u64 {
        *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn rand_f(s: &mut u64) -> F {
        loop {
            let v = splitmix64(s);
            if v < P {
                return F(v);
            }
        }
    }

    #[test]
    fn test_dm_gl16_rp26_constants_inverses_and_avx512_parity() {
        self_test();

        // Bit-exact check on 1,000 random + edge-case states: AVX-512 8-lane vs scalar!
        let mut rng = 0x2026_1219_CAFE_BABEu64;
        let edge_vals = [
            0u64, 1, 2, EPSILON, EPSILON + 1, P - 1, P - 2,
            0xFFFF_FFFF_0000_0000, 0x8000_0000_0000_0000, 0x7FFF_FFFF_FFFF_FFFF,
        ];
        // 125 batches of 8 = 1,000 states
        for batch in 0..125usize {
            let mut st8 = [[F::ZERO; T]; 8];
            for lane in 0..8 {
                for i in 0..T {
                    st8[lane][i] = if batch == 0 {
                        F(edge_vals[(lane * T + i) % edge_vals.len()])
                    } else {
                        rand_f(&mut rng)
                    };
                }
            }
            let mut expected = st8;
            for lane in 0..8 {
                permute(&mut expected[lane]);
            }
            permute_8x(&mut st8);
            assert_eq!(st8, expected, "permute_8x != scalar permute at batch {}", batch);
        }

        // Verify compress3_8x & hash_leaf_8x parity
        let mut ch8 = [[[F::ZERO; 5]; 3]; 8];
        for lane in 0..8 {
            for c in 0..3 {
                for i in 0..5 {
                    ch8[lane][c][i] = rand_f(&mut rng);
                }
            }
        }
        let res8 = compress3_8x(&ch8);
        for lane in 0..8 {
            assert_eq!(res8[lane], compress3(ch8[lane]), "compress3_8x mismatch lane {}", lane);
        }

        let leaves_vec: Vec<Vec<F>> = (0..8)
            .map(|_| (0..34).map(|_| rand_f(&mut rng)).collect())
            .collect();
        let leaf_refs: [&[F]; 8] = std::array::from_fn(|i| leaves_vec[i].as_slice());
        let h8 = hash_leaf_8x(&leaf_refs);
        for lane in 0..8 {
            assert_eq!(h8[lane], hash_leaf(&leaves_vec[lane]), "hash_leaf_8x mismatch lane {}", lane);
        }
    }

    #[test]
    fn test_avx512_pow_benchmark_and_parity() {
        let mut tr_base = Gl16Transcript::init();
        tr_base.absorb(&[F(12345), F(67890), F(0xDEAD_BEEF)]);

        // Exact correctness on 18-bit PoW for both AVX-512 and scalar
        let mut tr_sc = tr_base.clone();
        let t_sc = Instant::now();
        let n_sc = tr_sc.grind_pow_scalar(20);
        let ms_sc = t_sc.elapsed().as_secs_f64() * 1000.0;

        let mut tr_vx = tr_base.clone();
        let t_vx = Instant::now();
        let n_vx = tr_vx.grind_pow(20);
        let ms_vx = t_vx.elapsed().as_secs_f64() * 1000.0;

        let mut chk1 = tr_base.clone();
        let mut chk2 = tr_base.clone();
        assert!(chk1.check_pow(20, n_sc));
        assert!(chk2.check_pow(20, n_vx));

        // Direct throughput benchmark (160,000 perms single-threaded scalar vs AVX-512 8-lane)
        let mut s_sc = [[F(1); T]; 8];
        let t1 = Instant::now();
        for _ in 0..20_000 {
            for lane in 0..8 {
                permute(&mut s_sc[lane]);
            }
        }
        let dt_sc = t1.elapsed().as_secs_f64();

        let mut s_vx = [[F(1); T]; 8];
        let t2 = Instant::now();
        for _ in 0..20_000 {
            permute_8x(&mut s_vx);
        }
        let dt_vx = t2.elapsed().as_secs_f64();
        assert_eq!(s_sc, s_vx);

        let speedup = dt_sc / dt_vx;
        eprintln!(
            "[DM-GL16 R_P=26 AVX-512={}] 160k perms 1-thread: scalar={:.2} ms ({:.2} M/s) vs avx512={:.2} ms ({:.2} M/s) => {:.2}x speedup | 20-bit MT PoW: scalar={:.1} ms vs avx512={:.1} ms",
            has_avx512f(),
            dt_sc * 1000.0,
            0.16 / dt_sc,
            dt_vx * 1000.0,
            0.16 / dt_vx,
            speedup,
            ms_sc,
            ms_vx,
        );
    }

    #[test]
    fn test_merkle3_depths_and_tamper() {
        assert_eq!(merkle3_depth_for_log2(20), 13);
        assert_eq!(merkle3_depth_for_log2(21), 14);
        assert_eq!(merkle3_depth_for_log2(22), 14);
        assert_eq!(merkle3_depth_for_log2(23), 15);

        let n_small = 50usize;
        let leaves_small: Vec<Digest5> = (0..n_small)
            .map(|i| hash_leaf(&[F(i as u64), F(i as u64 * 37 + 1)]))
            .collect();
        let mut leaves_padded = leaves_small.clone();
        leaves_padded.resize(81, [F::ZERO; 5]);

        let t_compact = Merkle3Tree::from_leaves_with_depth(leaves_small.clone(), 4);
        let t_full = Merkle3Tree::from_leaves_with_depth(leaves_padded, 4);
        assert_eq!(t_compact.root(), t_full.root());

        for idx in [0, 1, 2, 17, 49] {
            let sibs = t_compact.open(idx);
            assert!(Merkle3Tree::verify_path(t_compact.root(), idx, leaves_small[idx], &sibs));
            let mut bad = sibs.clone();
            bad[2][1][0] = bad[2][1][0].add(F::ONE);
            assert!(!Merkle3Tree::verify_path(t_compact.root(), idx, leaves_small[idx], &bad));
        }
    }

    #[test]
    fn test_gl16_transcript_empty_absorb_is_noop() {
        let mut t1 = Gl16Transcript::init();
        t1.absorb(&[F(42), F(99)]);
        let a1 = t1.squeeze_f();
        t1.absorb(&[]);
        let a2 = t1.squeeze_f();

        let mut t2 = Gl16Transcript::init();
        t2.absorb(&[F(42), F(99)]);
        let b1 = t2.squeeze_f();
        let b2 = t2.squeeze_f();

        assert_eq!(a1, b1);
        assert_eq!(a2, b2);
        assert_ne!(a1, a2);
    }
}
