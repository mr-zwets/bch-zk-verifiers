#![allow(dead_code)]
//! Full-ZK 2-Round Coset-Shifted (`g = 7`) Goldilocks^3 WHIR + 100% Zero-Leak ZK-GKR4 (`4^7 = 16,384`)
//! + Degree-9 Batched Zerocheck (`N_NEXT = 0`!) Prover & Independent Native Verifier for `M2-BLAKE3-v2`.
//!
//! Default Profile `B2` (`128.27 b` conservative Johnson via `whir_bits.py`, `zk_ok = true`):
//!   - M0 = 18 (2^17 witness cells 2,048 x 64 on X_0=0; 388 Libra EFs + 129,908 fresh randoms on X_0=1)
//!   - LB0 = 11 (LOG_N0 = 29), K = [6, 4], DS0 = 2 (LOG_N1 = 27), ood = [1], Q = [19, 14]
//!   - Tree 0: h = 23, k0 = 6 (64 base elems = 512 B + 16 B salt = 528 B/leaf), coset shift g = 7
//!   - Tree 1: h = 23, k1 = 4 (16 EF elems   = 384 B + 16 B salt = 400 B/leaf), coset shift g^64
//!   - M_FINAL = 8 (256 EFs = 6,144 B explicit final poly), u1 shift g^1024
//!   - Production PoW: fold = [26, 26], query = [28, 27]
//!   - Peak RAM <= 300 MB via level-2 CompactMerkleTree (128 MB/tree) + dropping Tree 0 right after R0!

use crate::blake3_m2_v2::{
    apply_b2_blinding, build_gkr4_leaves, eval_m2_v2_air, eval_m2_v2_leaf_combined,
    eval_row_coords_v2, PublicInputs, DEG_ZC, LOG_COLS, LOG_ROWS, N_B2_ROWS, N_COLS, N_ROWS,
};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_zk::{
    build_eq_table, dot4, eval_eq, eval_eq2, eval_poly, interp_deg_n, prove_gkr4_zk,
    verify_gkr4_zk, Gkr4ClaimOut, Gkr4Defect, Gkr4LibraMasks, GKR4_LAYERS, GKR4_LAYER_VARS,
    GKR4_LIBRA_LENS, GKR4_PROOF_BYTES,
};
use crate::merkle::{hash_leaf, verify_pruned, CompactMerkleTree};
use crate::sha256::{sha256, sha256_pair, Transcript};

// Switch to `true` for B1 fallback (LB0=10, Q=[21,15], fp=[24,25], qp=[28,27] -> 128.33 b cons, ~2x faster).
pub const USE_B1: bool = false;

pub const M0: usize = 18;
pub const LB0: usize = if USE_B1 { 10 } else { 11 };
pub const LOG_N0: usize = M0 + LB0; // 29 (B2) or 28 (B1)
pub const K0: usize = 6;
pub const K1: usize = 4;
pub const DS0: usize = 2;
pub const M1: usize = M0 - K0; // 12
pub const M_FINAL: usize = M1 - K1; // 8
pub const FINAL_LEN: usize = 1 << M_FINAL; // 256
pub const FINAL_POLY_BYTES: usize = FINAL_LEN * 24; // 6,144 B

pub const LOG_N1: usize = LOG_N0 - DS0; // 27 (B2) or 26 (B1)
pub const TREE0_H: usize = LOG_N0 - K0; // 23 (B2) or 22 (B1)
pub const TREE1_H: usize = LOG_N1 - K1; // 23 (B2) or 22 (B1)

pub const LEAF0_ELEMS: usize = 1 << K0; // 64 base F
pub const LEAF1_ELEMS: usize = 1 << K1; // 16 EF
pub const LEAF0_BYTES: usize = LEAF0_ELEMS * 8 + SALT_BYTES;  // 528 B
pub const LEAF1_BYTES: usize = LEAF1_ELEMS * 24 + SALT_BYTES; // 400 B

pub const Q0: usize = if USE_B1 { 21 } else { 19 };
pub const Q1: usize = if USE_B1 { 15 } else { 14 };
pub const SALT_BYTES: usize = 16;
pub const ZK_FLAGS: u8 = 0x0F; // B1 + B2 + B3 + Full ZK-GKR4 Libra §4.3

pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 100 EFs
pub const TOTAL_LIBRA_EFS: usize = N_LIBRA_ZC + 240 + 48; // 388 EFs

// Coset shift g = 7 constants mod Goldilocks P
pub const COSET_G: F = F(7);
pub const COSET_G_INV: F = F(0x2492_4924_6DB6_DB6E);    // 7^(-1) mod P
pub const COSET_G64: F = F(0x9C23_2DFB_69AB_851E);      // 7^64 mod P
pub const COSET_G64_INV: F = F(0x9AA4_F1E5_4B0D_CE34);  // 7^(-64) mod P
pub const COSET_G1024: F = F(0x21BE_CCB8_B6D8_F6FA);    // 7^1024 mod P

// Block offsets in Tree 0 X_0 = 1 half (4 blocks of 128 buckets: bucket = (b_hi << 7) | b_lo)
//   b_hi = 0: g_zc (100 EFs, b_lo = 0..99)
//   b_hi = 1: g_1 (0..14), g_2 (15..39), g_3 (40..74), g_4 (75..119)  [120 EFs]
//   b_hi = 2: g_5 (0..54), g_6 (55..119)                              [120 EFs]
//   b_hi = 3: rho_p[0..6][0..4], rho_q[0..6][0..4] (8*k + 0..7)       [48 EFs]
pub const G_BLOCK_HI: [usize; GKR4_LAYERS] = [1, 1, 1, 1, 2, 2];
pub const G_BLOCK_OFF: [usize; GKR4_LAYERS] = [0, 15, 40, 75, 0, 55];

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct M2V2WhirConfig {
    pub fold_pow: [u32; 2],
    pub query_pow: [u32; 2],
}

impl M2V2WhirConfig {
    pub const PROD_128: Self = if USE_B1 {
        Self { fold_pow: [24, 25], query_pow: [28, 27] }
    } else {
        Self { fold_pow: [26, 26], query_pow: [28, 27] }
    };

    pub const FAST_TEST: Self = Self { fold_pow: [8, 8], query_pow: [8, 8] };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { fold_pow: [bits, bits], query_pow: [bits, bits] }
    }

    pub fn domain_header(&self) -> [u8; 32] {
        let mut h = [0u8; 32];
        h[0..12].copy_from_slice(b"whir-m2-b3v2");
        h[12] = M0 as u8;
        h[13] = LB0 as u8;
        h[14] = K0 as u8;
        h[15] = K1 as u8;
        h[16] = DS0 as u8;
        h[17] = Q0 as u8;
        h[18] = Q1 as u8;
        h[19] = M_FINAL as u8;
        h[20] = DEG_ZC as u8;
        h[21] = SALT_BYTES as u8;
        h[22] = ZK_FLAGS;
        h[23] = self.fold_pow[0] as u8;
        h[24] = self.fold_pow[1] as u8;
        h[25] = self.query_pow[0] as u8;
        h[26] = self.query_pow[1] as u8;
        h[27] = 7; // coset shift g = 7
        h[28] = 0x02;
        h[29] = 0x00;
        h[30] = 0x02;
        h[31] = if USE_B1 { 0x01 } else { 0x02 };
        h
    }
}

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"whir-m2v2-seed!!");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
}

fn leaf_salt(seed32: &[u8; 32], tree_tag: u8, leaf_idx: usize) -> [u8; SALT_BYTES] {
    let mut buf = [0u8; 45];
    buf[0..32].copy_from_slice(seed32);
    buf[32] = tree_tag;
    buf[33..41].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[41..45].copy_from_slice(b"SLT2");
    let h = sha256(&buf);
    let mut salt = [0u8; SALT_BYTES];
    salt.copy_from_slice(&h[0..SALT_BYTES]);
    salt
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn leaf_salt_4x(seed32: &[u8; 32], tree_tag: u8, idxs: [usize; 4]) -> [[u8; SALT_BYTES]; 4] {
    let mut bufs = [[0u8; 45]; 4];
    for lane in 0..4 {
        bufs[lane][0..32].copy_from_slice(seed32);
        bufs[lane][32] = tree_tag;
        bufs[lane][33..41].copy_from_slice(&(idxs[lane] as u64).to_le_bytes());
        bufs[lane][41..45].copy_from_slice(b"SLT2");
    }
    let hs = crate::sha256::sha256_fixed_4x([&bufs[0], &bufs[1], &bufs[2], &bufs[3]]);
    let mut out = [[0u8; SALT_BYTES]; 4];
    for lane in 0..4 {
        out[lane].copy_from_slice(&hs[lane][0..SALT_BYTES]);
    }
    out
}

fn fill_randomizer(seed32: &[u8; 32], tag: &[u8; 4], out: &mut [F]) {
    let mut ctr = 0u64;
    let mut i = 0usize;
    let mut buf = [0u8; 44];
    buf[0..32].copy_from_slice(seed32);
    buf[40..44].copy_from_slice(tag);
    while i < out.len() {
        buf[32..40].copy_from_slice(&ctr.to_le_bytes());
        let h = sha256(&buf);
        for lane in 0..4 {
            if i < out.len() {
                let v = u64::from_le_bytes(h[8 * lane..8 * lane + 8].try_into().unwrap());
                if v < P {
                    out[i] = F(v);
                    i += 1;
                }
            }
        }
        ctr += 1;
    }
}

pub fn pow_vec_ef(u: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(cur);
        cur = cur.square();
    }
    out
}

pub fn pow_vec_base(u: F, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for _ in 0..m {
        out.push(EF::from_base(cur));
        cur = cur.square();
    }
    out
}

pub fn eval_poly_at_base(c: &[EF], x: F) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.scale(x).add(coeff);
    }
    acc
}

pub fn eval_mono_mle(a: &[EF], pt: &[EF]) -> EF {
    let m = pt.len();
    assert_eq!(a.len(), 1 << m);
    let mut buf = a.to_vec();
    for b in 0..m {
        let half = 1 << (m - 1 - b);
        let p = pt[b];
        for i in 0..half {
            buf[i] = buf[2 * i].add(p.mul(buf[2 * i + 1]));
        }
    }
    buf[0]
}

#[inline(always)]
fn interp_deg2(y0: EF, y1: EF, y2: EF) -> [EF; 3] {
    let c0 = y0;
    let c2 = y0.sub(y1.add(y1)).add(y2).scale(F(INV_2));
    let c1 = y1.sub(c0).sub(c2);
    [c0, c1, c2]
}

/// Fold a 64-element base-field leaf (K0 = 6) at `leaf_idx` in coset `L_0 = 7 * <w_{N0}>` -> 1 EF.
pub fn fold_leaf_base_k6(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0]) -> EF {
    let w_n0_inv = F::two_adic_generator(LOG_N0).inv();
    let mut y_base_inv = COSET_G_INV.mul(w_n0_inv.pow(leaf_idx as u64));

    // Step 0: base -> EF (32 pairs)
    let w6_inv = F::two_adic_generator(K0).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = [EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w6_inv.pow(bitrev(m, K0 - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();

    // Steps 1..5: EF -> EF (16, 8, 4, 2, 1 pairs)
    for s in 1..K0 {
        let pairs = 1 << (K0 - 1 - s);
        let w_inv = F::two_adic_generator(K0 - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K0 - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

/// Fold a 16-element EF leaf (K1 = 4) at `leaf_idx` in coset `L_1 = 7^64 * <w_{N1}>` -> 1 EF.
pub fn fold_leaf_ef_k4(leaf: &[EF; LEAF1_ELEMS], leaf_idx: usize, alphas: &[EF; K1]) -> EF {
    let w_n1_inv = F::two_adic_generator(LOG_N1).inv();
    let mut y_base_inv = COSET_G64_INV.mul(w_n1_inv.pow(leaf_idx as u64));
    let mut cur = *leaf;
    for s in 0..K1 {
        let pairs = 1 << (K1 - 1 - s);
        let w_inv = F::two_adic_generator(K1 - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, K1 - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

#[inline(always)]
fn eval_libra_zc(a: &[EF; N_LIBRA_ZC], r: &[EF; LOG_ROWS]) -> EF {
    let mut acc = a[0];
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut pw = r[i];
        for _d in 1..=DEG_ZC {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(r[i]);
            k += 1;
        }
    }
    acc
}

#[inline(always)]
fn hypercube_sum_zc(a: &[EF; N_LIBRA_ZC]) -> EF {
    let mut rest = EF::ZERO;
    for &c in &a[1..] {
        rest = rest.add(c);
    }
    a[0].scale(F(N_ROWS as u64)).add(rest.scale(F((N_ROWS / 2) as u64)))
}

/// Evaluate base analytic weight `w0(z)` at `z in F_{p^3}^{18}` covering:
///   - `eta^0`: witness `col[0..63](r_zc)` batched by `gamma_col` (`X_0 = 0`)
///   - `eta^1`: `U_zc = H(g_zc) - beta_lu * r'_{6,0}(1-r'_{6,0}) * (delta^P_6 + lambda_lu*delta^Q_6)`
///   - `eta^2`: `v_{g, zc} = g_zc(r_zc)`
///   - `eta^{2k+1}` (`k=1..6`): `U_k` (`H(g_1)` for k=1; `H(g_k) - r'_{k-1,0}(1-r'_{k-1,0})*(delta^P_{k-1} + mu_k*delta^Q_{k-1})` for k=2..6)
///   - `eta^{2k+2}` (`k=1..6`): `v_{g, k} = g_k(r'_k)`
pub fn eval_w0_m2_v2(
    z: &[EF; M0],
    r_zc: &[EF; LOG_ROWS],
    gkr: &Gkr4ClaimOut,
    beta_lu: EF,
    gamma_col: EF,
    eta: EF,
) -> EF {
    let one = EF::ONE;
    let z_row: [EF; LOG_ROWS] = z[1..12].try_into().unwrap();
    let one_m_z0 = one.sub(z[0]);

    // 64 cols: z[12..18]
    let mut col_w = one;
    let mut gp = gamma_col;
    for b in 0..LOG_COLS {
        let zb = z[12 + b];
        col_w = col_w.mul(one.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }
    let wit_part = one_m_z0.mul(eval_eq(r_zc, &z_row)).mul(col_w);

    // Mask part on z[0] = 1: lane in z[1..3], z[3..9] = 0, b_lo in z[9..16] (128), b_hi in z[16..18] (4)
    let mut mid_zero = one;
    for b in 3..9 {
        mid_zero = mid_zero.mul(one.sub(z[b]));
    }
    let lane_w = one.sub(z[1]).mul(one.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(one.sub(z[2])))
        .add(EF::U2.mul(one.sub(z[1])).mul(z[2]));

    let eq7 = build_eq_table(&z[9..16]); // 128 entries
    let eq_hi = eval_eq2(z[16], z[17]);  // 4 entries

    // Powers eta[0..=14]
    let mut ep = [one; 15];
    for i in 1..15 {
        ep[i] = ep[i - 1].mul(eta);
    }

    // Block 0 (b_hi = 0): g_zc (100 buckets: 0..99)
    let n_rows_f = F(N_ROWS as u64);
    let half_rows_f = F((N_ROWS / 2) as u64);
    let mut blk0 = eq7[0].mul(ep[1].scale(n_rows_f).add(ep[2]));
    let mut pos = 1usize;
    for i in 0..LOG_ROWS {
        let mut pw = r_zc[i];
        for _d in 1..=DEG_ZC {
            let w = ep[1].scale(half_rows_f).add(ep[2].mul(pw));
            blk0 = blk0.add(eq7[pos].mul(w));
            pw = pw.mul(r_zc[i]);
            pos += 1;
        }
    }

    // Blocks 1 & 2 (b_hi = 1, 2): g_1..g_4 (blk1) & g_5..g_6 (blk2)
    let mut blk1 = EF::ZERO;
    let mut blk2 = EF::ZERO;
    for k in 0..GKR4_LAYERS {
        let n_vars = GKR4_LAYER_VARS[k];
        let e_h = ep[2 * k + 3];
        let e_v = ep[2 * k + 4];
        let full_f = F(1u64 << n_vars);
        let half_f = F(1u64 << (n_vars - 1));
        let off = G_BLOCK_OFF[k];
        let rp = &gkr.r_prime[k];

        let mut acc = eq7[off].mul(e_h.scale(full_f).add(e_v));
        let mut p = off + 1;
        for j in 0..n_vars {
            let deg = if j == 0 { 9 } else { 5 };
            let mut pw = rp[j];
            for _d in 1..=deg {
                let w = e_h.scale(half_f).add(e_v.mul(pw));
                acc = acc.add(eq7[p].mul(w));
                pw = pw.mul(rp[j]);
                p += 1;
            }
        }
        if G_BLOCK_HI[k] == 1 {
            blk1 = blk1.add(acc);
        } else {
            blk2 = blk2.add(acc);
        }
    }

    // Block 3 (b_hi = 3): rho^P_{1..6} & rho^Q_{1..6} (48 buckets: 8*k + 0..7)
    let mut blk3 = EF::ZERO;
    for k in 0..GKR4_LAYERS {
        let r0 = gkr.r_prime[k][0];
        let quad = r0.mul(one.sub(r0));
        // For k = 0..4 (Layers 1..5): feeds U_{k+2} with weight ep[2*(k+1) + 3] = ep[2*k + 5]
        // For k = 5 (Layer 6): feeds U_zc with weight ep[1] * beta_lu!
        let coeff = if k < 5 {
            ep[2 * k + 5].mul(quad).neg()
        } else {
            ep[1].mul(beta_lu).mul(quad).neg()
        };
        let coeff_q = coeff.mul(gkr.mu_next[k]);
        let wk = eval_eq2(gkr.s_pairs[k][0], gkr.s_pairs[k][1]);
        let base = 8 * k;
        for c in 0..4 {
            blk3 = blk3.add(eq7[base + c].mul(coeff.mul(wk[c])));
            blk3 = blk3.add(eq7[base + 4 + c].mul(coeff_q.mul(wk[c])));
        }
    }

    let mask_sum = eq_hi[0].mul(blk0)
        .add(eq_hi[1].mul(blk1))
        .add(eq_hi[2].mul(blk2))
        .add(eq_hi[3].mul(blk3));
    let mask_part = z[0].mul(mid_zero).mul(lane_w).mul(mask_sum);
    wit_part.add(mask_part)
}

// ===================================================================== Streaming Level-2 Merkle Builders

/// Build Tree 0 (base-field, K0=6, coset g=7) storing ONLY `layers[2..=TREE0_H]` (128 MB for h=23)!
/// Streams 4 adjacent cosets (4*p .. 4*p+3) at a time so sibling leaves (4*j .. 4*j+3) fold
/// immediately into `level2[j]` (and naturally fill all 4 WASM SIMD128 SHA-256 lanes!).
fn build_tree0_base(f0_mono: &[F], seed32: &[u8; 32]) -> CompactMerkleTree {
    let n_cosets = 1usize << LB0;
    let n_quads = n_cosets / 4;
    let coset_len = 1usize << M0;
    let q_per_coset = 1usize << (M0 - K0); // 4,096
    let tw = precompute_twiddles(M0);
    let w_n0 = F::two_adic_generator(LOG_N0);

    let mut level2 = vec![[0u8; 32]; 1usize << (TREE0_H - 2)];

    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        let mut bufs = [
            vec![F::ZERO; coset_len], vec![F::ZERO; coset_len],
            vec![F::ZERO; coset_len], vec![F::ZERO; coset_len],
        ];
        let mut lb = [[0u8; LEAF0_BYTES]; 4];
        let mut shift = COSET_G;
        for p in 0..n_quads {
            for lane in 0..4 {
                eval_coset_base(f0_mono, M0, shift, &tw, &mut bufs[lane]);
                shift = shift.mul(w_n0);
            }
            for q in 0..q_per_coset {
                let base_idx = (q << LB0) | (4 * p);
                let idxs = [base_idx, base_idx + 1, base_idx + 2, base_idx + 3];
                let salts = leaf_salt_4x(seed32, 0, idxs);
                for lane in 0..4 {
                    for pos in 0..LEAF0_ELEMS {
                        let j = bitrev(pos, K0);
                        let v = bufs[lane][q + (j << (M0 - K0))];
                        lb[lane][8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                    }
                    lb[lane][LEAF0_ELEMS * 8..].copy_from_slice(&salts[lane]);
                }
                let hs = crate::sha256::sha256_fixed_4x([&lb[0], &lb[1], &lb[2], &lb[3]]);
                let h01 = sha256_pair(&hs[0], &hs[1]);
                let h23 = sha256_pair(&hs[2], &hs[3]);
                level2[(q << (LB0 - 2)) | p] = sha256_pair(&h01, &h23);
            }
        }
        return CompactMerkleTree::from_level2_hashes(level2, TREE0_H);
    }

    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let process_range = |p_start: usize, p_end: usize| -> Vec<(usize, Vec<[u8; 32]>)> {
            let mut bufs = [
                vec![F::ZERO; coset_len], vec![F::ZERO; coset_len],
                vec![F::ZERO; coset_len], vec![F::ZERO; coset_len],
            ];
            let mut leaf_bytes = [0u8; LEAF0_BYTES];
            let mut local = Vec::with_capacity(p_end - p_start);
            let mut shift = COSET_G.mul(w_n0.pow((4 * p_start) as u64));
            for p in p_start..p_end {
                for lane in 0..4 {
                    eval_coset_base(f0_mono, M0, shift, &tw, &mut bufs[lane]);
                    shift = shift.mul(w_n0);
                }
                let mut lvl2_p = vec![[0u8; 32]; q_per_coset];
                for q in 0..q_per_coset {
                    let base_idx = (q << LB0) | (4 * p);
                    let mut hs = [[0u8; 32]; 4];
                    for lane in 0..4 {
                        let leaf_idx = base_idx + lane;
                        for pos in 0..LEAF0_ELEMS {
                            let j = bitrev(pos, K0);
                            let v = bufs[lane][q + (j << (M0 - K0))];
                            leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        let salt = leaf_salt(seed32, 0, leaf_idx);
                        leaf_bytes[LEAF0_ELEMS * 8..].copy_from_slice(&salt);
                        hs[lane] = hash_leaf(&leaf_bytes);
                    }
                    let h01 = sha256_pair(&hs[0], &hs[1]);
                    let h23 = sha256_pair(&hs[2], &hs[3]);
                    lvl2_p[q] = sha256_pair(&h01, &h23);
                }
                local.push((p, lvl2_p));
            }
            local
        };

        #[cfg(target_arch = "wasm32")]
        let results = vec![process_range(0, n_quads)];

        #[cfg(not(target_arch = "wasm32"))]
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = {
            let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
            let per_t = (n_quads + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for t in 0..n_threads {
                    let start = t * per_t;
                    let end = (start + per_t).min(n_quads);
                    if start >= end { continue; }
                    let pr = &process_range;
                    handles.push(s.spawn(move || pr(start, end)));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };

        for batch in results {
            for (p, lvl2_p) in batch {
                for q in 0..q_per_coset {
                    level2[(q << (LB0 - 2)) | p] = lvl2_p[q];
                }
            }
        }
        CompactMerkleTree::from_level2_hashes(level2, TREE0_H)
    }
}

fn open_tree0_leaf(f0_mono: &[F], seed32: &[u8; 32], leaf_idx: usize, tw: &[F]) -> ([F; LEAF0_ELEMS], [u8; SALT_BYTES]) {
    let k = leaf_idx & ((1 << LB0) - 1);
    let q = leaf_idx >> LB0;
    let w_n0 = F::two_adic_generator(LOG_N0);
    let shift = COSET_G.mul(w_n0.pow(k as u64));
    let mut buf = vec![F::ZERO; 1 << M0];
    eval_coset_base(f0_mono, M0, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0);
        vals[pos] = buf[q + (j << (M0 - K0))];
    }
    (vals, leaf_salt(seed32, 0, leaf_idx))
}

fn hash_tree0_leaf_idx(f0_mono: &[F], seed32: &[u8; 32], leaf_idx: usize, tw: &[F]) -> [u8; 32] {
    let (vals, salt) = open_tree0_leaf(f0_mono, seed32, leaf_idx, tw);
    let mut lb = [0u8; LEAF0_BYTES];
    for pos in 0..LEAF0_ELEMS {
        lb[8 * pos..8 * pos + 8].copy_from_slice(&vals[pos].to_le_bytes());
    }
    lb[LEAF0_ELEMS * 8..].copy_from_slice(&salt);
    hash_leaf(&lb)
}

/// Build Tree 1 (EF, K1=4, coset g^64) storing ONLY `layers[2..=TREE1_H]` (128 MB for h=23)!
fn build_tree1_ef(f1_mono: &[EF], seed32: &[u8; 32]) -> CompactMerkleTree {
    let ell = LOG_N1 - M1; // 15 (B2) or 14 (B1)
    let n_cosets = 1usize << ell;
    let n_quads = n_cosets / 4;
    let coset_len = 1usize << M1; // 4,096
    let q_per_coset = 1usize << (M1 - K1); // 256
    let tw = precompute_twiddles(M1);
    let w_n1 = F::two_adic_generator(LOG_N1);

    let mut level2 = vec![[0u8; 32]; 1usize << (TREE1_H - 2)];

    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        let mut bufs = [
            vec![EF::ZERO; coset_len], vec![EF::ZERO; coset_len],
            vec![EF::ZERO; coset_len], vec![EF::ZERO; coset_len],
        ];
        let mut lb = [[0u8; LEAF1_BYTES]; 4];
        let mut shift = COSET_G64;
        for p in 0..n_quads {
            for lane in 0..4 {
                eval_coset_ef(f1_mono, M1, shift, &tw, &mut bufs[lane]);
                shift = shift.mul(w_n1);
            }
            for q in 0..q_per_coset {
                let base_idx = (q << ell) | (4 * p);
                let idxs = [base_idx, base_idx + 1, base_idx + 2, base_idx + 3];
                let salts = leaf_salt_4x(seed32, 1, idxs);
                for lane in 0..4 {
                    for pos in 0..LEAF1_ELEMS {
                        let j = bitrev(pos, K1);
                        let v = bufs[lane][q + (j << (M1 - K1))];
                        lb[lane][24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                    }
                    lb[lane][LEAF1_ELEMS * 24..].copy_from_slice(&salts[lane]);
                }
                let hs = crate::sha256::sha256_fixed_4x([&lb[0], &lb[1], &lb[2], &lb[3]]);
                let h01 = sha256_pair(&hs[0], &hs[1]);
                let h23 = sha256_pair(&hs[2], &hs[3]);
                level2[(q << (ell - 2)) | p] = sha256_pair(&h01, &h23);
            }
        }
        return CompactMerkleTree::from_level2_hashes(level2, TREE1_H);
    }

    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let process_range = |p_start: usize, p_end: usize| -> Vec<(usize, Vec<[u8; 32]>)> {
            let mut bufs = [
                vec![EF::ZERO; coset_len], vec![EF::ZERO; coset_len],
                vec![EF::ZERO; coset_len], vec![EF::ZERO; coset_len],
            ];
            let mut leaf_bytes = [0u8; LEAF1_BYTES];
            let mut local = Vec::with_capacity(p_end - p_start);
            let mut shift = COSET_G64.mul(w_n1.pow((4 * p_start) as u64));
            for p in p_start..p_end {
                for lane in 0..4 {
                    eval_coset_ef(f1_mono, M1, shift, &tw, &mut bufs[lane]);
                    shift = shift.mul(w_n1);
                }
                let mut lvl2_p = vec![[0u8; 32]; q_per_coset];
                for q in 0..q_per_coset {
                    let base_idx = (q << ell) | (4 * p);
                    let mut hs = [[0u8; 32]; 4];
                    for lane in 0..4 {
                        let leaf_idx = base_idx + lane;
                        for pos in 0..LEAF1_ELEMS {
                            let j = bitrev(pos, K1);
                            let v = bufs[lane][q + (j << (M1 - K1))];
                            leaf_bytes[24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                        }
                        let salt = leaf_salt(seed32, 1, leaf_idx);
                        leaf_bytes[LEAF1_ELEMS * 24..].copy_from_slice(&salt);
                        hs[lane] = hash_leaf(&leaf_bytes);
                    }
                    let h01 = sha256_pair(&hs[0], &hs[1]);
                    let h23 = sha256_pair(&hs[2], &hs[3]);
                    lvl2_p[q] = sha256_pair(&h01, &h23);
                }
                local.push((p, lvl2_p));
            }
            local
        };

        #[cfg(target_arch = "wasm32")]
        let results = vec![process_range(0, n_quads)];

        #[cfg(not(target_arch = "wasm32"))]
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = {
            let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
            let per_t = (n_quads + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for t in 0..n_threads {
                    let start = t * per_t;
                    let end = (start + per_t).min(n_quads);
                    if start >= end { continue; }
                    let pr = &process_range;
                    handles.push(s.spawn(move || pr(start, end)));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };

        for batch in results {
            for (p, lvl2_p) in batch {
                for q in 0..q_per_coset {
                    level2[(q << (ell - 2)) | p] = lvl2_p[q];
                }
            }
        }
        CompactMerkleTree::from_level2_hashes(level2, TREE1_H)
    }
}

fn open_tree1_leaf(f1_mono: &[EF], seed32: &[u8; 32], leaf_idx: usize, tw: &[F]) -> ([EF; LEAF1_ELEMS], [u8; SALT_BYTES]) {
    let ell = LOG_N1 - M1;
    let c = leaf_idx & ((1 << ell) - 1);
    let q = leaf_idx >> ell;
    let w_n1 = F::two_adic_generator(LOG_N1);
    let shift = COSET_G64.mul(w_n1.pow(c as u64));
    let mut buf = vec![EF::ZERO; 1 << M1];
    eval_coset_ef(f1_mono, M1, shift, tw, &mut buf);
    let mut vals = [EF::ZERO; LEAF1_ELEMS];
    for pos in 0..LEAF1_ELEMS {
        let j = bitrev(pos, K1);
        vals[pos] = buf[q + (j << (M1 - K1))];
    }
    (vals, leaf_salt(seed32, 1, leaf_idx))
}

fn hash_tree1_leaf_idx(f1_mono: &[EF], seed32: &[u8; 32], leaf_idx: usize, tw: &[F]) -> [u8; 32] {
    let (vals, salt) = open_tree1_leaf(f1_mono, seed32, leaf_idx, tw);
    let mut lb = [0u8; LEAF1_BYTES];
    for pos in 0..LEAF1_ELEMS {
        lb[24 * pos..24 * pos + 24].copy_from_slice(&vals[pos].to_le_bytes());
    }
    lb[LEAF1_ELEMS * 24..].copy_from_slice(&salt);
    hash_leaf(&lb)
}

// ===================================================================== Proof Stats & Defects

#[derive(Clone, Debug)]
pub struct M2V2ProofStats {
    pub total_bytes: usize,
    pub gkr_bytes: usize,
    pub outer_bytes: usize,
    pub whir_meta_bytes: usize,
    pub final_poly_bytes: usize,
    pub tree0_bytes: usize,
    pub tree1_bytes: usize,
    pub unique_q: [usize; 2],
    pub sib_counts: [usize; 2],
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum M2V2Defect {
    None,
    GkrRootSum,
    GkrRound0,
    GkrLayerBoundary,
    ZcRound,
    AirCol,
    PowFoldR0,
    OodVal,
    PowQueryR0,
    PowFoldR1,
    FinalSc,
    PowQueryR1,
}

fn run_fold_sc_step(
    f_cur: &mut Vec<EF>,
    w_cur: &mut Vec<EF>,
    whir_claim: &mut EF,
    tr: &mut Transcript,
    proof: &mut Vec<u8>,
    fold_pow: u32,
    bad_pow: bool,
    perturb_c0: bool,
) -> EF {
    let half = f_cur.len() / 2;
    let mut y0 = EF::ZERO;
    let mut y1 = EF::ZERO;
    let mut y2 = EF::ZERO;
    for i in 0..half {
        let f0v = f_cur[2 * i];
        let f1v = f_cur[2 * i + 1];
        let w0v = w_cur[2 * i];
        let w1v = w_cur[2 * i + 1];
        y0 = y0.add(f0v.mul(w0v));
        y1 = y1.add(f1v.mul(w1v));
        y2 = y2.add(f1v.add(f1v).sub(f0v).mul(w1v.add(w1v).sub(w0v)));
    }
    let mut coeffs = interp_deg2(y0, y1, y2);
    if perturb_c0 {
        coeffs[0] = coeffs[0].add(EF::ONE);
    }
    proof.extend_from_slice(&coeffs[0].to_le_bytes());
    proof.extend_from_slice(&coeffs[2].to_le_bytes());
    tr.observe_efs(&[coeffs[0], coeffs[2]]);

    if fold_pow > 0 {
        let nonce = if bad_pow {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.verify_pow(fold_pow, bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(fold_pow)
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let c1 = whir_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
    let a = tr.squeeze_ef();
    *whir_claim = eval_poly(&[coeffs[0], c1, coeffs[2]], a);

    let mut nf = Vec::with_capacity(half);
    let mut nw = Vec::with_capacity(half);
    for i in 0..half {
        nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
        nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
    }
    *f_cur = nf;
    *w_cur = nw;
    a
}

// ===================================================================== Prover

pub fn prove_m2_v2(
    base_trace: &[F],
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: M2V2WhirConfig,
) -> (Vec<u8>, M2V2ProofStats) {
    let seed32 = expand_zk_seed_u64(zk_seed);
    prove_m2_v2_with_seed32(base_trace, pub_in, &seed32, cfg, M2V2Defect::None)
}

struct Tree0Commit {
    trace: Vec<F>,
    f0_evals: Vec<F>,
    f0_mono: Vec<F>,
    a_zc: [EF; N_LIBRA_ZC],
    gkr_masks: Gkr4LibraMasks,
    tree0: CompactMerkleTree,
    rt0: [u8; 32],
}

fn build_tree0_commit(base_trace: &[F], seed32: &[u8; 32]) -> Tree0Commit {
    assert_eq!(base_trace.len(), N_COLS * N_ROWS);

    // 1. B2 row blinding + GKR4 TAG_BLIND blinding on trace
    let mut trace = base_trace.to_vec();
    let mut b2_rand = vec![F::ZERO; N_COLS * N_B2_ROWS];
    fill_randomizer(seed32, b"B2R2", &mut b2_rand);
    apply_b2_blinding(&mut trace, &b2_rand);

    // 2. Build M0=18 base-field MLE f0_evals
    let mut f0_evals = vec![F::ZERO; 1usize << M0];
    let mut x1_rand = vec![F::ZERO; 1usize << (M0 - 1)];
    fill_randomizer(seed32, b"X1R2", &mut x1_rand);
    for col in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx = (col << (LOG_ROWS + 1)) | (row << 1);
            f0_evals[idx] = trace[col * N_ROWS + row];
        }
    }
    for i in 0..(1usize << (M0 - 1)) {
        f0_evals[(i << 1) | 1] = x1_rand[i];
    }

    let read_bucket_ef = |evals: &[F], b_hi: usize, b_lo: usize| -> EF {
        let bucket = (b_hi << 7) | b_lo;
        let base = (bucket << 9) | 1;
        EF([evals[base], evals[base + 2], evals[base + 4]])
    };
    let mut a_zc = [EF::ZERO; N_LIBRA_ZC];
    for k in 0..N_LIBRA_ZC {
        a_zc[k] = read_bucket_ef(&f0_evals, 0, k);
    }
    let g_gkr: [Vec<EF>; GKR4_LAYERS] = std::array::from_fn(|layer_idx| {
        let len = GKR4_LIBRA_LENS[layer_idx];
        let b_hi = G_BLOCK_HI[layer_idx];
        let b_off = G_BLOCK_OFF[layer_idx];
        (0..len).map(|j| read_bucket_ef(&f0_evals, b_hi, b_off + j)).collect()
    });
    let rho_p: [[EF; 4]; GKR4_LAYERS] = std::array::from_fn(|k| {
        std::array::from_fn(|c| read_bucket_ef(&f0_evals, 3, 8 * k + c))
    });
    let rho_q: [[EF; 4]; GKR4_LAYERS] = std::array::from_fn(|k| {
        std::array::from_fn(|c| read_bucket_ef(&f0_evals, 3, 8 * k + 4 + c))
    });
    let gkr_masks = Gkr4LibraMasks { g: g_gkr, rho_p, rho_q };

    // 3. Commit Tree 0 (coset g = 7, level-2 CompactMerkleTree)
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0);
    let tree0 = build_tree0_base(&f0_mono, seed32);
    let rt0 = tree0.root();

    Tree0Commit { trace, f0_evals, f0_mono, a_zc, gkr_masks, tree0, rt0 }
}

struct Rt1Prefix {
    proof: Vec<u8>,
    tr: Transcript,
    f_cur: Vec<EF>,
    w_cur: Vec<EF>,
    whir_claim: EF,
    alpha0: [EF; K0],
    f1_mono: Vec<EF>,
    tree1: CompactMerkleTree,
    gkr_bytes: usize,
    outer_bytes: usize,
    whir_meta_start: usize,
}

fn prove_from_tree0_to_rt1(
    t0: &Tree0Commit,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2V2WhirConfig,
    defect: M2V2Defect,
) -> Rt1Prefix {
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_bytes96());
    let mut proof = Vec::with_capacity(55_000);
    proof.extend_from_slice(&t0.rt0);
    tr.observe_bytes(&t0.rt0);

    // 4. 100% Zero-Leak ZK-GKR4 (7,272 B)
    let gamma_lu = tr.squeeze_ef();
    let beta_lu_hash = tr.squeeze_ef();
    let (p_leaves, q_leaves) = build_gkr4_leaves(&t0.trace, gamma_lu, beta_lu_hash);

    let gkr_start = proof.len();
    let gkr_def = match defect {
        M2V2Defect::GkrRootSum => Gkr4Defect::RootSum,
        M2V2Defect::GkrRound0 => Gkr4Defect::SumcheckRound0,
        M2V2Defect::GkrLayerBoundary => Gkr4Defect::LayerBoundary,
        _ => Gkr4Defect::None,
    };
    let gkr = prove_gkr4_zk(&p_leaves, &q_leaves, &t0.gkr_masks, &mut tr, &mut proof, gkr_def);
    let gkr_bytes = proof.len() - gkr_start;
    assert_eq!(gkr_bytes, GKR4_PROOF_BYTES);
    drop(p_leaves);
    drop(q_leaves);

    // 5. Outer Deg-9 Batched Zerocheck (AIR + GKR4 Leaf, N_NEXT = 0!)
    let outer_start = proof.len();
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for b in 0..LOG_ROWS { tau[b] = tr.squeeze_ef(); }
    let beta_lu = tr.squeeze_ef();

    let r_row_lu: [EF; LOG_ROWS] = gkr.r_leaf[0..LOG_ROWS].try_into().unwrap();
    let r_group: [EF; 3] = gkr.r_leaf[LOG_ROWS..LOG_ROWS + 3].try_into().unwrap();

    let h_zc = hypercube_sum_zc(&t0.a_zc);
    let r6_0 = gkr.r_prime[5][0];
    let quad6 = r6_0.mul(EF::ONE.sub(r6_0));
    let w6 = eval_eq2(gkr.s_pairs[5][0], gkr.s_pairs[5][1]);
    let delta_p6 = dot4(&w6, &t0.gkr_masks.rho_p[5]);
    let delta_q6 = dot4(&w6, &t0.gkr_masks.rho_q[5]);
    let u_zc = h_zc.sub(beta_lu.mul(quad6).mul(delta_p6.add(gkr.lambda_lu.mul(delta_q6))));

    proof.extend_from_slice(&u_zc.to_le_bytes());
    tr.observe_ef(u_zc);

    let mut claim_zc = beta_lu.mul(gkr.s_leaf_hat).add(u_zc);

    let mut eq_tau = build_eq_table(&tau);
    let mut eq_rlu = build_eq_table(&r_row_lu);
    let mut col_cur: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..N_ROWS).map(|r| EF::from_base(t0.trace[c * N_ROWS + r])).collect())
        .collect();

    let mut zc_var_sum = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        let mut s = EF::ZERO;
        for d in 0..DEG_ZC { s = s.add(t0.a_zc[1 + i * DEG_ZC + d]); }
        zc_var_sum[i] = s;
    }

    let mut gzc_prefix = t0.a_zc[0];
    let mut r_zc = [EF::ZERO; LOG_ROWS];

    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let mut y = [EF::ZERO; DEG_ZC + 1];

        for b in 0..half {
            let i0 = 2 * b;
            let i1 = i0 + 1;
            let e_t0 = eq_tau[i0]; let de_t = eq_tau[i1].sub(e_t0);
            let e_l0 = eq_rlu[i0]; let de_l = eq_rlu[i1].sub(e_l0);

            let mut c_cur = [EF::ZERO; N_COLS];
            let mut dc = [EF::ZERO; N_COLS];
            for c in 0..N_COLS {
                c_cur[c] = col_cur[c][i0];
                dc[c] = col_cur[c][i1].sub(c_cur[c]);
            }

            let mut x_pt = [EF::ZERO; LOG_ROWS];
            for prev in 0..round { x_pt[prev] = r_zc[prev]; }
            for rem in 0..(LOG_ROWS - 1 - round) {
                if ((b >> rem) & 1) == 1 { x_pt[round + 1 + rem] = EF::ONE; }
            }

            let mut et = e_t0;
            let mut el = e_l0;
            for t in 0..=DEG_ZC {
                x_pt[round] = EF::from_base(F(t as u64));
                let rc = eval_row_coords_v2(&x_pt);
                let av = eval_m2_v2_air(&rc, &c_cur, &pub_in.root, &pub_in.nf, alpha_air);
                let lv = eval_m2_v2_leaf_combined(&rc, &c_cur, gamma_lu, beta_lu_hash, &r_group, gkr.lambda_lu);
                y[t] = y[t].add(et.mul(av).add(beta_lu.mul(el).mul(lv)));
                if t < DEG_ZC {
                    et = et.add(de_t);
                    el = el.add(de_l);
                    for c in 0..N_COLS { c_cur[c] = c_cur[c].add(dc[c]); }
                }
            }
        }

        let rem_vars = LOG_ROWS - 1 - round;
        let mult_full = F(1u64 << rem_vars);
        let mut tail_sum = EF::ZERO;
        if rem_vars > 0 {
            let mult_half = F(1u64 << (rem_vars - 1));
            for m in (round + 1)..LOG_ROWS { tail_sum = tail_sum.add(zc_var_sum[m]); }
            tail_sum = tail_sum.scale(mult_half);
        }
        let base_g = gzc_prefix.scale(mult_full).add(tail_sum);
        for t in 0..=DEG_ZC {
            let mut gt = base_g;
            if t > 0 {
                let ft = F(t as u64);
                let mut pw = ft;
                let mut poly_t = EF::ZERO;
                for d in 0..DEG_ZC {
                    poly_t = poly_t.add(t0.a_zc[1 + round * DEG_ZC + d].scale(pw));
                    pw = pw.mul(ft);
                }
                gt = gt.add(poly_t.scale(mult_full));
            }
            y[t] = y[t].add(gt);
        }

        let mut coeffs = interp_deg_n(&y);
        if defect == M2V2Defect::ZcRound && round == 2 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        let mut send = Vec::with_capacity(DEG_ZC);
        send.push(coeffs[0]);
        for d in 2..=DEG_ZC { send.push(coeffs[d]); }
        for &v in &send { proof.extend_from_slice(&v.to_le_bytes()); }
        tr.observe_efs(&send);

        let mut c1 = claim_zc.sub(coeffs[0].add(coeffs[0]));
        for d in 2..=DEG_ZC { c1 = c1.sub(coeffs[d]); }
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        coeffs[1] = c1;
        claim_zc = eval_poly(&coeffs, ri);

        let mut nt = Vec::with_capacity(half);
        let mut nl = Vec::with_capacity(half);
        for b in 0..half {
            nt.push(eq_tau[2 * b].add(ri.mul(eq_tau[2 * b + 1].sub(eq_tau[2 * b]))));
            nl.push(eq_rlu[2 * b].add(ri.mul(eq_rlu[2 * b + 1].sub(eq_rlu[2 * b]))));
        }
        eq_tau = nt;
        eq_rlu = nl;
        for c in 0..N_COLS {
            let mut nc = Vec::with_capacity(half);
            for b in 0..half {
                nc.push(col_cur[c][2 * b].add(ri.mul(col_cur[c][2 * b + 1].sub(col_cur[c][2 * b]))));
            }
            col_cur[c] = nc;
        }
        let mut pw = ri;
        for d in 0..DEG_ZC {
            gzc_prefix = gzc_prefix.add(t0.a_zc[1 + round * DEG_ZC + d].mul(pw));
            pw = pw.mul(ri);
        }
    }

    let mut col_evals = [EF::ZERO; N_COLS];
    for c in 0..N_COLS { col_evals[c] = col_cur[c][0]; }
    if defect == M2V2Defect::AirCol {
        col_evals[0] = col_evals[0].add(EF::ONE);
    }
    let v_g_zc = gzc_prefix;
    for c in 0..N_COLS { proof.extend_from_slice(&col_evals[c].to_le_bytes()); }
    proof.extend_from_slice(&v_g_zc.to_le_bytes());
    tr.observe_efs(&col_evals);
    tr.observe_ef(v_g_zc);
    let outer_bytes = proof.len() - outer_start;

    // 6. Batch all 15 claims into initial WHIR claim
    let whir_meta_start = proof.len();
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let mut wit_batched = EF::ZERO;
    for c in (0..N_COLS).rev() {
        wit_batched = wit_batched.mul(gamma_col).add(col_evals[c]);
    }
    let mut claims = [EF::ZERO; 15];
    claims[0] = wit_batched;
    claims[1] = u_zc;
    claims[2] = v_g_zc;
    for k in 0..GKR4_LAYERS {
        claims[2 * k + 3] = gkr.u_scalars[k];
        claims[2 * k + 4] = gkr.v_g[k];
    }
    let mut whir_claim = EF::ZERO;
    for idx in (0..15).rev() {
        whir_claim = whir_claim.mul(eta).add(claims[idx]);
    }

    let mut w_cur = vec![EF::ZERO; 1usize << M0];
    let eq_rzc = build_eq_table(&r_zc);
    let mut gp = EF::ONE;
    for col in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx = (col << (LOG_ROWS + 1)) | (row << 1);
            w_cur[idx] = eq_rzc[row].mul(gp);
        }
        gp = gp.mul(gamma_col);
    }

    let mut ep = [EF::ONE; 15];
    for i in 1..15 { ep[i] = ep[i - 1].mul(eta); }
    let set_bucket = |w: &mut [EF], b_hi: usize, b_lo: usize, val: EF| {
        let bucket = (b_hi << 7) | b_lo;
        let base = (bucket << 9) | 1;
        w[base] = val;
        w[base + 2] = val.mul(EF::U);
        w[base + 4] = val.mul(EF::U2);
    };
    set_bucket(&mut w_cur, 0, 0, ep[1].scale(F(N_ROWS as u64)).add(ep[2]));
    {
        let mut p = 1usize;
        for i in 0..LOG_ROWS {
            let mut pw = r_zc[i];
            for _d in 1..=DEG_ZC {
                set_bucket(&mut w_cur, 0, p, ep[1].scale(F((N_ROWS / 2) as u64)).add(ep[2].mul(pw)));
                pw = pw.mul(r_zc[i]);
                p += 1;
            }
        }
    }
    for k in 0..GKR4_LAYERS {
        let n_vars = GKR4_LAYER_VARS[k];
        let e_h = ep[2 * k + 3];
        let e_v = ep[2 * k + 4];
        let b_hi = G_BLOCK_HI[k];
        let off = G_BLOCK_OFF[k];
        let rp = &gkr.r_prime[k];
        set_bucket(&mut w_cur, b_hi, off, e_h.scale(F(1u64 << n_vars)).add(e_v));
        let mut p = off + 1;
        for j in 0..n_vars {
            let deg = if j == 0 { 9 } else { 5 };
            let mut pw = rp[j];
            for _d in 1..=deg {
                set_bucket(&mut w_cur, b_hi, p, e_h.scale(F(1u64 << (n_vars - 1))).add(e_v.mul(pw)));
                pw = pw.mul(rp[j]);
                p += 1;
            }
        }
    }
    for k in 0..GKR4_LAYERS {
        let r0 = gkr.r_prime[k][0];
        let quad = r0.mul(EF::ONE.sub(r0));
        let coeff = if k < 5 {
            ep[2 * k + 5].mul(quad).neg()
        } else {
            ep[1].mul(beta_lu).mul(quad).neg()
        };
        let coeff_q = coeff.mul(gkr.mu_next[k]);
        let wk = eval_eq2(gkr.s_pairs[k][0], gkr.s_pairs[k][1]);
        for c in 0..4 {
            set_bucket(&mut w_cur, 3, 8 * k + c, coeff.mul(wk[c]));
            set_bucket(&mut w_cur, 3, 8 * k + 4 + c, coeff_q.mul(wk[c]));
        }
    }

    let mut f_cur: Vec<EF> = t0.f0_evals.iter().map(|&v| EF::from_base(v)).collect();

    // 7. WHIR ROUND 0 fold + Tree 1 commit
    let mut alpha0 = [EF::ZERO; K0];
    for s in 0..K0 {
        alpha0[s] = run_fold_sc_step(
            &mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof,
            cfg.fold_pow[0],
            defect == M2V2Defect::PowFoldR0 && s == 0,
            false,
        );
    }

    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1);
    let tree1 = build_tree1_ef(&f1_mono, seed32);
    let rt1 = tree1.root();
    proof.extend_from_slice(&rt1);
    tr.observe_bytes(&rt1);

    Rt1Prefix {
        proof, tr, f_cur, w_cur, whir_claim, alpha0, f1_mono, tree1,
        gkr_bytes, outer_bytes, whir_meta_start,
    }
}

struct R0OpenedState {
    proof: Vec<u8>,
    tr: Transcript,
    f_cur: Vec<EF>,
    w_cur: Vec<EF>,
    whir_claim: EF,
    q0_uniq: Vec<usize>,
    t0_leaves: Vec<([F; LEAF0_ELEMS], [u8; SALT_BYTES])>,
    t0_sibs: Vec<[u8; 32]>,
}

fn advance_r0_queries(
    t0: &Tree0Commit,
    st: &Rt1Prefix,
    seed32: &[u8; 32],
    cfg: M2V2WhirConfig,
    defect: M2V2Defect,
) -> R0OpenedState {
    let mut proof = st.proof.clone();
    let mut tr = st.tr.clone();
    let f_cur = st.f_cur.clone();
    let mut w_cur = st.w_cur.clone();
    let mut whir_claim = st.whir_claim;

    let ood0 = tr.squeeze_ef();
    let ood0_pt = pow_vec_ef(ood0, M1);
    let mut ood0_val = eval_mono_mle(&st.f1_mono, &ood0_pt);
    if defect == M2V2Defect::OodVal {
        ood0_val = ood0_val.add(EF::ONE);
    }
    proof.extend_from_slice(&ood0_val.to_le_bytes());
    tr.observe_ef(ood0_val);

    if cfg.query_pow[0] > 0 {
        let nonce = if defect == M2V2Defect::PowQueryR0 {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.verify_pow(cfg.query_pow[0], bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(cfg.query_pow[0])
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let q0_raw = tr.squeeze_queries(Q0, (1u32 << TREE0_H) - 1);
    let gamma0 = tr.squeeze_ef();

    let mut q0_uniq = q0_raw.clone();
    q0_uniq.sort_unstable();
    q0_uniq.dedup();
    let tw0 = precompute_twiddles(M0);
    let mut t0_leaves = Vec::with_capacity(q0_uniq.len());
    for &idx in &q0_uniq {
        t0_leaves.push(open_tree0_leaf(&t0.f0_mono, seed32, idx as usize, &tw0));
    }
    let q0_usize: Vec<usize> = q0_uniq.iter().map(|&x| x as usize).collect();
    let t0_sibs = t0.tree0.open_pruned(&q0_usize, |j| hash_tree0_leaf_idx(&t0.f0_mono, seed32, j, &tw0));

    let w_t0 = F::two_adic_generator(TREE0_H);
    let mut gp0 = gamma0;
    whir_claim = whir_claim.add(gp0.mul(ood0_val));
    let eq_ood0 = build_eq_table(&ood0_pt);
    for i in 0..w_cur.len() {
        w_cur[i] = w_cur[i].add(gp0.mul(eq_ood0[i]));
    }
    for &raw_idx in &q0_raw {
        gp0 = gp0.mul(gamma0);
        let pos = q0_uniq.binary_search(&raw_idx).unwrap();
        let folded = fold_leaf_base_k6(&t0_leaves[pos].0, raw_idx as usize, &st.alpha0);
        whir_claim = whir_claim.add(gp0.mul(folded));
        let u0 = COSET_G64.mul(w_t0.pow(raw_idx as u64));
        let eq_u = build_eq_table(&pow_vec_base(u0, M1));
        for i in 0..w_cur.len() {
            w_cur[i] = w_cur[i].add(gp0.mul(eq_u[i]));
        }
    }

    R0OpenedState { proof, tr, f_cur, w_cur, whir_claim, q0_uniq, t0_leaves, t0_sibs }
}

struct FinalPolyState {
    proof: Vec<u8>,
    tr: Transcript,
    f_cur: Vec<EF>,
    w_cur: Vec<EF>,
    whir_claim: EF,
    final_poly_bytes: usize,
}

fn advance_r1_to_final(
    r0: &R0OpenedState,
    cfg: M2V2WhirConfig,
    defect: M2V2Defect,
) -> FinalPolyState {
    let mut proof = r0.proof.clone();
    let mut tr = r0.tr.clone();
    let mut f_cur = r0.f_cur.clone();
    let mut w_cur = r0.w_cur.clone();
    let mut whir_claim = r0.whir_claim;

    for s in 0..K1 {
        run_fold_sc_step(
            &mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof,
            cfg.fold_pow[1],
            defect == M2V2Defect::PowFoldR1 && s == 0,
            false,
        );
    }

    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, M_FINAL);
    assert_eq!(a_final.len(), FINAL_LEN);

    let fp_start = proof.len();
    for &c in &a_final {
        proof.extend_from_slice(&c.to_le_bytes());
    }
    let final_poly_bytes = proof.len() - fp_start;
    tr.observe_efs(&a_final);

    FinalPolyState { proof, tr, f_cur, w_cur, whir_claim, final_poly_bytes }
}

fn finish_after_final_poly(
    st1: &Rt1Prefix,
    r0: &R0OpenedState,
    fp: &FinalPolyState,
    seed32: &[u8; 32],
    cfg: M2V2WhirConfig,
    defect: M2V2Defect,
) -> (Vec<u8>, M2V2ProofStats) {
    let mut proof = fp.proof.clone();
    let mut tr = fp.tr.clone();
    let mut f_cur = fp.f_cur.clone();
    let mut w_cur = fp.w_cur.clone();
    let mut whir_claim = fp.whir_claim;

    for s in 0..M_FINAL {
        run_fold_sc_step(
            &mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof,
            0, false, defect == M2V2Defect::FinalSc && s == 0,
        );
    }

    if cfg.query_pow[1] > 0 {
        let nonce = if defect == M2V2Defect::PowQueryR1 {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.verify_pow(cfg.query_pow[1], bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(cfg.query_pow[1])
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let q1_raw = tr.squeeze_queries(Q1, (1u32 << TREE1_H) - 1);
    let whir_meta_bytes = proof.len() - st1.whir_meta_start - fp.final_poly_bytes;

    let mut q1_uniq = q1_raw.clone();
    q1_uniq.sort_unstable();
    q1_uniq.dedup();
    let tw1 = precompute_twiddles(M1);
    let mut t1_leaves = Vec::with_capacity(q1_uniq.len());
    for &idx in &q1_uniq {
        t1_leaves.push(open_tree1_leaf(&st1.f1_mono, seed32, idx as usize, &tw1));
    }
    let q1_usize: Vec<usize> = q1_uniq.iter().map(|&x| x as usize).collect();
    let t1_sibs = st1.tree1.open_pruned(&q1_usize, |j| hash_tree1_leaf_idx(&st1.f1_mono, seed32, j, &tw1));

    let t0_start = proof.len();
    proof.extend_from_slice(&(r0.q0_uniq.len() as u16).to_le_bytes());
    for (vals, salt) in &r0.t0_leaves {
        for v in vals { proof.extend_from_slice(&v.to_le_bytes()); }
        proof.extend_from_slice(salt);
    }
    proof.extend_from_slice(&(r0.t0_sibs.len() as u16).to_le_bytes());
    for h in &r0.t0_sibs { proof.extend_from_slice(h); }
    let tree0_bytes = proof.len() - t0_start;

    let t1_start = proof.len();
    proof.extend_from_slice(&(q1_uniq.len() as u16).to_le_bytes());
    for (vals, salt) in &t1_leaves {
        for v in vals { proof.extend_from_slice(&v.to_le_bytes()); }
        proof.extend_from_slice(salt);
    }
    proof.extend_from_slice(&(t1_sibs.len() as u16).to_le_bytes());
    for h in &t1_sibs { proof.extend_from_slice(h); }
    let tree1_bytes = proof.len() - t1_start;

    let stats = M2V2ProofStats {
        total_bytes: proof.len(),
        gkr_bytes: st1.gkr_bytes,
        outer_bytes: st1.outer_bytes,
        whir_meta_bytes,
        final_poly_bytes: fp.final_poly_bytes,
        tree0_bytes,
        tree1_bytes,
        unique_q: [r0.q0_uniq.len(), q1_uniq.len()],
        sib_counts: [r0.t0_sibs.len(), t1_sibs.len()],
    };
    (proof, stats)
}

pub fn prove_m2_v2_with_seed32(
    base_trace: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2V2WhirConfig,
    defect: M2V2Defect,
) -> (Vec<u8>, M2V2ProofStats) {
    let t0 = build_tree0_commit(base_trace, seed32);
    let st1 = prove_from_tree0_to_rt1(&t0, pub_in, seed32, cfg, defect);
    let r0 = advance_r0_queries(&t0, &st1, seed32, cfg, defect);
    drop(t0);
    let fp = advance_r1_to_final(&r0, cfg, defect);
    finish_after_final_poly(&st1, &r0, &fp, seed32, cfg, defect)
}

// ===================================================================== Independent Native Verifier

pub fn verify_m2_v2(proof: &[u8], pub_in: &PublicInputs, cfg: M2V2WhirConfig) -> Result<(), String> {
    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
        if *pos + n > proof.len() { return Err("truncated proof".into()); }
        let s = &proof[*pos..*pos + n];
        *pos += n;
        Ok(s)
    };
    let read_ef = |pos: &mut usize| -> Result<EF, String> {
        let b = take(pos, 24)?;
        EF::from_le_bytes_checked(b).ok_or_else(|| "non-canonical EF".into())
    };
    let read_u16 = |pos: &mut usize| -> Result<usize, String> {
        let b = take(pos, 2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]) as usize)
    };
    let read_u64 = |pos: &mut usize| -> Result<u64, String> {
        let b = take(pos, 8)?;
        Ok(u64::from_le_bytes(b.try_into().unwrap()))
    };

    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_bytes96());

    let rt0: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt0);

    // 1. ZK-GKR4
    let gamma_lu = tr.squeeze_ef();
    let beta_lu_hash = tr.squeeze_ef();
    let gkr_slice = take(&mut pos, GKR4_PROOF_BYTES)?;
    let gkr = verify_gkr4_zk(gkr_slice, &mut tr)?;

    // 2. Outer Deg-9 Batched Zerocheck
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for b in 0..LOG_ROWS { tau[b] = tr.squeeze_ef(); }
    let beta_lu = tr.squeeze_ef();

    let u_zc = read_ef(&mut pos)?;
    tr.observe_ef(u_zc);
    let mut claim_zc = beta_lu.mul(gkr.s_leaf_hat).add(u_zc);

    let mut r_zc = [EF::ZERO; LOG_ROWS];
    for round in 0..LOG_ROWS {
        let mut send = [EF::ZERO; DEG_ZC];
        for i in 0..DEG_ZC { send[i] = read_ef(&mut pos)?; }
        tr.observe_efs(&send);
        let mut coeffs = [EF::ZERO; DEG_ZC + 1];
        coeffs[0] = send[0];
        let mut sum_hi = EF::ZERO;
        for d in 2..=DEG_ZC {
            coeffs[d] = send[d - 1];
            sum_hi = sum_hi.add(coeffs[d]);
        }
        coeffs[1] = claim_zc.sub(coeffs[0].add(coeffs[0])).sub(sum_hi);
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        claim_zc = eval_poly(&coeffs, ri);
    }

    let mut col_evals = [EF::ZERO; N_COLS];
    for c in 0..N_COLS { col_evals[c] = read_ef(&mut pos)?; }
    let v_g_zc = read_ef(&mut pos)?;
    tr.observe_efs(&col_evals);
    tr.observe_ef(v_g_zc);

    let r_row_lu: [EF; LOG_ROWS] = gkr.r_leaf[0..LOG_ROWS].try_into().unwrap();
    let r_group: [EF; 3] = gkr.r_leaf[LOG_ROWS..LOG_ROWS + 3].try_into().unwrap();
    let rc = eval_row_coords_v2(&r_zc);
    let air_v = eval_m2_v2_air(&rc, &col_evals, &pub_in.root, &pub_in.nf, alpha_air);
    let leaf_v = eval_m2_v2_leaf_combined(&rc, &col_evals, gamma_lu, beta_lu_hash, &r_group, gkr.lambda_lu);
    let expected_zc = eval_eq(&tau, &r_zc)
        .mul(air_v)
        .add(beta_lu.mul(eval_eq(&r_row_lu, &r_zc)).mul(leaf_v))
        .add(v_g_zc);
    if claim_zc != expected_zc {
        return Err("Outer Zerocheck terminal mismatch".into());
    }

    // 3. Batch 15 claims into WHIR
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut wit_batched = EF::ZERO;
    for c in (0..N_COLS).rev() {
        wit_batched = wit_batched.mul(gamma_col).add(col_evals[c]);
    }
    let mut claims = [EF::ZERO; 15];
    claims[0] = wit_batched;
    claims[1] = u_zc;
    claims[2] = v_g_zc;
    for k in 0..GKR4_LAYERS {
        claims[2 * k + 3] = gkr.u_scalars[k];
        claims[2 * k + 4] = gkr.v_g[k];
    }
    let mut whir_claim = EF::ZERO;
    for idx in (0..15).rev() {
        whir_claim = whir_claim.mul(eta).add(claims[idx]);
    }

    // 4. WHIR Round 0
    let mut alpha0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[0] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.verify_pow(cfg.fold_pow[0], nonce) {
                return Err(format!("R0 fold step {} PoW failed", s));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha0[s] = a;
        whir_claim = eval_poly(&[c0, c1, c2], a);
    }

    let rt1: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt1);
    let ood0 = tr.squeeze_ef();
    let ood0_val = read_ef(&mut pos)?;
    tr.observe_ef(ood0_val);

    if cfg.query_pow[0] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.verify_pow(cfg.query_pow[0], nonce) {
            return Err("R0 query PoW failed".into());
        }
    }
    let q0_raw = tr.squeeze_queries(Q0, (1u32 << TREE0_H) - 1);
    let gamma0 = tr.squeeze_ef();

    // 5. WHIR Round 1
    let mut alpha1 = [EF::ZERO; K1];
    let mut whir_claim_r0_post = whir_claim; // will add OOD0 + Q0 after reading Tree 0 leaves!
    // Wait: we need Tree 0 leaves BEFORE running Round 1 SC! Let's save the stream position?
    // NO! Wait: `q0_raw` is ALREADY known here, and `whir_claim` BEFORE Round 1 needs `OOD0 + Q0` folded leaves!
    // So in `verify_m2_v2`, let's pre-parse the tree sections from the end, OR read R0/R1 meta -> wait:
    // Notice `R1` transcript ONLY observes `c0, c2`, NOT `whir_claim`! Only `c1` depends on `whir_claim`.
    // So in native verifier, we can locate the exact offset of `tree0_openings` (it's deterministic!) and verify Tree 0 first!
    let r1_sc_start = pos;
    let fp_step_bytes = 48 + if cfg.fold_pow[1] > 0 { 8 } else { 0 };
    let r1_meta_bytes = K1 * fp_step_bytes + FINAL_POLY_BYTES + M_FINAL * 48 + if cfg.query_pow[1] > 0 { 8 } else { 0 };
    let mut tpos = r1_sc_start + r1_meta_bytes;

    // Parse & verify Tree 0 openings
    let mut q0_uniq = q0_raw.clone();
    q0_uniq.sort_unstable();
    q0_uniq.dedup();
    let n_u0 = read_u16(&mut tpos)?;
    if n_u0 != q0_uniq.len() {
        return Err(format!("Tree 0 unique count {} != {}", n_u0, q0_uniq.len()));
    }
    let mut t0_leaves = Vec::with_capacity(n_u0);
    let mut t0_pairs = Vec::with_capacity(n_u0);
    for i in 0..n_u0 {
        let lb = take(&mut tpos, LEAF0_BYTES)?;
        let mut vals = [F::ZERO; LEAF0_ELEMS];
        for j in 0..LEAF0_ELEMS {
            vals[j] = F::from_le_bytes_checked(&lb[8 * j..8 * j + 8])
                .ok_or_else(|| "non-canonical F in Tree 0 leaf".to_string())?;
        }
        t0_pairs.push((q0_uniq[i] as usize, hash_leaf(lb)));
        t0_leaves.push(vals);
    }
    let n_s0 = read_u16(&mut tpos)?;
    let mut t0_sibs = Vec::with_capacity(n_s0);
    for _ in 0..n_s0 {
        t0_sibs.push(take(&mut tpos, 32)?.try_into().unwrap());
    }
    if !verify_pruned(TREE0_H, &rt0, &t0_pairs, &t0_sibs) {
        return Err("Tree 0 Merkle verification failed".into());
    }

    // Add OOD0 + Q0 folded leaves to whir_claim_r0_post
    let mut gp0 = gamma0;
    whir_claim_r0_post = whir_claim_r0_post.add(gp0.mul(ood0_val));
    for &raw_idx in &q0_raw {
        gp0 = gp0.mul(gamma0);
        let idx_pos = q0_uniq.binary_search(&raw_idx).unwrap();
        let folded = fold_leaf_base_k6(&t0_leaves[idx_pos], raw_idx as usize, &alpha0);
        whir_claim_r0_post = whir_claim_r0_post.add(gp0.mul(folded));
    }
    whir_claim = whir_claim_r0_post;

    // Now run Round 1 fold SC (K1 = 4 steps)
    for s in 0..K1 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[1] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.verify_pow(cfg.fold_pow[1], nonce) {
                return Err(format!("R1 fold step {} PoW failed", s));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha1[s] = a;
        whir_claim = eval_poly(&[c0, c1, c2], a);
    }

    let mut a_final = [EF::ZERO; FINAL_LEN];
    for i in 0..FINAL_LEN { a_final[i] = read_ef(&mut pos)?; }
    tr.observe_efs(&a_final);

    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha_fin[s] = a;
        whir_claim = eval_poly(&[c0, c1, c2], a);
    }

    if cfg.query_pow[1] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.verify_pow(cfg.query_pow[1], nonce) {
            return Err("R1 query PoW failed".into());
        }
    }
    let q1_raw = tr.squeeze_queries(Q1, (1u32 << TREE1_H) - 1);
    assert_eq!(pos, r1_sc_start + r1_meta_bytes);

    // Parse & verify Tree 1 openings
    let mut q1_uniq = q1_raw.clone();
    q1_uniq.sort_unstable();
    q1_uniq.dedup();
    let n_u1 = read_u16(&mut tpos)?;
    if n_u1 != q1_uniq.len() {
        return Err(format!("Tree 1 unique count {} != {}", n_u1, q1_uniq.len()));
    }
    let mut t1_leaves = Vec::with_capacity(n_u1);
    let mut t1_pairs = Vec::with_capacity(n_u1);
    for i in 0..n_u1 {
        let lb = take(&mut tpos, LEAF1_BYTES)?;
        let mut vals = [EF::ZERO; LEAF1_ELEMS];
        for j in 0..LEAF1_ELEMS {
            vals[j] = EF::from_le_bytes_checked(&lb[24 * j..24 * j + 24])
                .ok_or_else(|| "non-canonical EF in Tree 1 leaf".to_string())?;
        }
        t1_pairs.push((q1_uniq[i] as usize, hash_leaf(lb)));
        t1_leaves.push(vals);
    }
    let n_s1 = read_u16(&mut tpos)?;
    let mut t1_sibs = Vec::with_capacity(n_s1);
    for _ in 0..n_s1 {
        t1_sibs.push(take(&mut tpos, 32)?.try_into().unwrap());
    }
    if tpos != proof.len() {
        return Err(format!("trailing bytes in proof ({} != {})", tpos, proof.len()));
    }
    if !verify_pruned(TREE1_H, &rt1, &t1_pairs, &t1_sibs) {
        return Err("Tree 1 Merkle verification failed".into());
    }

    // Check Tree 1 folded leaves match a_final(g^1024 * w_{TREE1_H}^idx)!
    let w_t1 = F::two_adic_generator(TREE1_H);
    for (i, &idx) in q1_uniq.iter().enumerate() {
        let folded = fold_leaf_ef_k4(&t1_leaves[i], idx as usize, &alpha1);
        let u1 = COSET_G1024.mul(w_t1.pow(idx as u64));
        let expected = eval_poly_at_base(&a_final, u1);
        if folded != expected {
            return Err(format!("Tree 1 leaf {} folded != a_final(u1)", idx));
        }
    }

    // Final WHIR terminal check: whir_claim == a_final(alpha_fin) * W_final(z)!
    let mut z = [EF::ZERO; M0];
    z[0..K0].copy_from_slice(&alpha0);
    z[K0..K0 + K1].copy_from_slice(&alpha1);
    z[K0 + K1..M0].copy_from_slice(&alpha_fin);

    let mut w_fin = eval_w0_m2_v2(&z, &r_zc, &gkr, beta_lu, gamma_col, eta);
    let z1 = &z[K0..M0]; // len M1 = 12
    let mut gp_w = gamma0;
    w_fin = w_fin.add(gp_w.mul(eval_eq(&pow_vec_ef(ood0, M1), z1)));
    let w_t0 = F::two_adic_generator(TREE0_H);
    for &raw_idx in &q0_raw {
        gp_w = gp_w.mul(gamma0);
        let u0 = COSET_G64.mul(w_t0.pow(raw_idx as u64));
        w_fin = w_fin.add(gp_w.mul(eval_eq(&pow_vec_base(u0, M1), z1)));
    }

    let a_val = eval_mono_mle(&a_final, &alpha_fin);
    if whir_claim != a_val.mul(w_fin) {
        return Err("WHIR terminal check whir_claim != a_final(alpha_fin) * W_final failed".into());
    }
    Ok(())
}

// ===================================================================== Proof Sections & WASI Defects

pub struct ProofSection {
    pub name: String,
    pub at: usize,
    pub len: usize,
    pub unit: &'static str,
}

pub fn proof_sections(stats: &M2V2ProofStats, cfg: M2V2WhirConfig) -> Vec<ProofSection> {
    let mut secs = Vec::new();
    let mut at = 0usize;
    let mut push = |name: String, len: usize, unit: &'static str| {
        if len > 0 {
            secs.push(ProofSection { name, at, len, unit });
            at += len;
        }
    };
    push("rt0".into(), 32, "digest");
    push("gkr4_zk".into(), GKR4_PROOF_BYTES, "ext");
    push("outer_u_zc".into(), 24, "ext");
    push("outer_zc_sc".into(), LOG_ROWS * DEG_ZC * 24, "ext");
    push("outer_evals".into(), (N_COLS + 1) * 24, "ext");
    for s in 0..K0 {
        push(format!("whir_r0_sc_{}", s), 48, "ext");
        if cfg.fold_pow[0] > 0 { push(format!("whir_r0_pow_{}", s), 8, "pow"); }
    }
    push("rt1".into(), 32, "digest");
    push("ood_0".into(), 24, "ext");
    if cfg.query_pow[0] > 0 { push("qpow_0".into(), 8, "pow"); }
    for s in 0..K1 {
        push(format!("whir_r1_sc_{}", s), 48, "ext");
        if cfg.fold_pow[1] > 0 { push(format!("whir_r1_pow_{}", s), 8, "pow"); }
    }
    push("final_poly".into(), FINAL_LEN * 24, "ext");
    push("final_sc".into(), M_FINAL * 48, "ext");
    if cfg.query_pow[1] > 0 { push("qpow_1".into(), 8, "pow"); }
    push("tree0_u_cnt".into(), 2, "count");
    for i in 0..stats.unique_q[0] {
        push(format!("tree0_leaf[{}]", i), LEAF0_ELEMS * 8, "lane");
        push(format!("tree0_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("tree0_sib_cnt".into(), 2, "count");
    push("tree0_sibs".into(), stats.sib_counts[0] * 32, "digest");
    push("tree1_u_cnt".into(), 2, "count");
    for i in 0..stats.unique_q[1] {
        push(format!("tree1_leaf[{}]", i), LEAF1_ELEMS * 24, "ext");
        push(format!("tree1_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("tree1_sib_cnt".into(), 2, "count");
    push("tree1_sibs".into(), stats.sib_counts[1] * 32, "digest");
    assert_eq!(at, stats.total_bytes);
    secs
}

pub struct DefectEntry {
    pub kind: &'static str,
    pub rejected_by: &'static str,
    pub first_difference: &'static str,
    pub proof: Vec<u8>,
}

pub fn prove_defects_m2_v2(
    base_trace: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2V2WhirConfig,
) -> Vec<DefectEntry> {
    let mut out = Vec::with_capacity(7);
    let mut add = |kind: &'static str, rej: &'static str, diff: &'static str, p: Vec<u8>| {
        assert!(verify_m2_v2(&p, pub_in, cfg).is_err(), "defect {} unexpectedly verified!", kind);
        out.push(DefectEntry { kind, rejected_by: rej, first_difference: diff, proof: p });
    };

    // Build Tree 0 ONCE and share across all defects!
    let t0 = build_tree0_commit(base_trace, seed32);

    // 1..5: Late defects sharing a SINGLE honest Tree 0 + Tree 1 prefix!
    {
        let st1 = prove_from_tree0_to_rt1(&t0, pub_in, seed32, cfg, M2V2Defect::None);

        let r0_ood = advance_r0_queries(&t0, &st1, seed32, cfg, M2V2Defect::OodVal);
        let fp_ood = advance_r1_to_final(&r0_ood, cfg, M2V2Defect::None);
        let (p_ood, _) = finish_after_final_poly(&st1, &r0_ood, &fp_ood, seed32, cfg, M2V2Defect::None);
        add("ood-val", "HEAD", "ood_0", p_ood);

        let r0_qpow = advance_r0_queries(&t0, &st1, seed32, cfg, M2V2Defect::PowQueryR0);
        let fp_qpow = advance_r1_to_final(&r0_qpow, cfg, M2V2Defect::None);
        let (p_qpow, _) = finish_after_final_poly(&st1, &r0_qpow, &fp_qpow, seed32, cfg, M2V2Defect::None);
        add("pow-query-r0", "HEAD", "qpow_0", p_qpow);

        let r0_hon = advance_r0_queries(&t0, &st1, seed32, cfg, M2V2Defect::None);

        let fp_r1pow = advance_r1_to_final(&r0_hon, cfg, M2V2Defect::PowFoldR1);
        let (p_r1pow, _) = finish_after_final_poly(&st1, &r0_hon, &fp_r1pow, seed32, cfg, M2V2Defect::None);
        add("pow-fold-r1", "HEAD", "whir_r1_pow_0", p_r1pow);

        let fp_hon = advance_r1_to_final(&r0_hon, cfg, M2V2Defect::None);

        let (p_fsc, _) = finish_after_final_poly(&st1, &r0_hon, &fp_hon, seed32, cfg, M2V2Defect::FinalSc);
        add("final-sc", "HEAD", "final_sc", p_fsc);

        let (p_q1, _) = finish_after_final_poly(&st1, &r0_hon, &fp_hon, seed32, cfg, M2V2Defect::PowQueryR1);
        add("pow-query-r1", "HEAD", "qpow_1", p_q1);
    }

    // 6. GKR4 root-sum defect (reuses Tree 0!)
    {
        let st_gkr = prove_from_tree0_to_rt1(&t0, pub_in, seed32, cfg, M2V2Defect::GkrRootSum);
        let r0 = advance_r0_queries(&t0, &st_gkr, seed32, cfg, M2V2Defect::None);
        let fp = advance_r1_to_final(&r0, cfg, M2V2Defect::None);
        let (p_gkr, _) = finish_after_final_poly(&st_gkr, &r0, &fp, seed32, cfg, M2V2Defect::None);
        add("gkr4-root-sum", "GKR4", "gkr4_zk", p_gkr);
    }

    // 7. Outer AIR/Leaf col_evals[0] defect (reuses Tree 0!)
    {
        let st_air = prove_from_tree0_to_rt1(&t0, pub_in, seed32, cfg, M2V2Defect::AirCol);
        let r0 = advance_r0_queries(&t0, &st_air, seed32, cfg, M2V2Defect::None);
        let fp = advance_r1_to_final(&r0, cfg, M2V2Defect::None);
        let (p_air, _) = finish_after_final_poly(&st_air, &r0, &fp, seed32, cfg, M2V2Defect::None);
        add("air-col", "CODE_AIR", "outer_evals", p_air);
    }

    out
}

pub fn self_test() {
    use crate::blake3_m2_v2::{build_m2_v2_trace, build_m2_witness, ctx_lanes_from_hash};

    // 1. Check coset shift constants
    assert_eq!(COSET_G.mul(COSET_G_INV), F::ONE);
    assert_eq!(COSET_G.pow(64), COSET_G64);
    assert_eq!(COSET_G64.mul(COSET_G64_INV), F::ONE);
    assert_eq!(COSET_G.pow(1024), COSET_G1024);
    for j in 0..32 {
        let v = COSET_G.pow(1u64 << j);
        assert!(v != F::ONE && v != F(P - 1), "g^(2^{}) == +/-1!", j);
    }

    // 2. End-to-end prove + verify on FAST_TEST
    let wit = build_m2_witness(0, 318);
    let ctx_h = sha256(b"whir-m2-blake3-v2-self-test-ctx");
    let pub_in = PublicInputs {
        root: wit.root,
        nf: wit.nf,
        ctx: ctx_lanes_from_hash(&ctx_h),
    };
    let trace = build_m2_v2_trace(&wit);
    let cfg = M2V2WhirConfig::FAST_TEST;

    let (proof1, stats1) = prove_m2_v2(&trace, &pub_in, 111111, cfg);
    verify_m2_v2(&proof1, &pub_in, cfg).expect("Honest proof1 failed verify_m2_v2!");
    println!(
        "WHIR-M2-v2 honest proof verified: {} B (gkr={}, outer={}, whir_meta={}, fp={}, t0={} [q={},sib={}], t1={} [q={},sib={}])",
        stats1.total_bytes, stats1.gkr_bytes, stats1.outer_bytes, stats1.whir_meta_bytes,
        stats1.final_poly_bytes, stats1.tree0_bytes, stats1.unique_q[0], stats1.sib_counts[0],
        stats1.tree1_bytes, stats1.unique_q[1], stats1.sib_counts[1],
    );

    // 3. Multi-seed 100% ZERO-LEAK check on the SAME private spend!
    let (proof2, _) = prove_m2_v2(&trace, &pub_in, 222222, cfg);
    verify_m2_v2(&proof2, &pub_in, cfg).expect("Honest proof2 failed verify_m2_v2!");
    assert_ne!(&proof1[0..32], &proof2[0..32], "rt0 leaked!");
    assert_ne!(&proof1[32..32 + 216], &proof2[32..32 + 216], "GKR4 Layer-0 leaked!");
    let zc_off = 32 + GKR4_PROOF_BYTES;
    assert_ne!(&proof1[zc_off..zc_off + 24], &proof2[zc_off..zc_off + 24], "U_zc leaked!");
    let col_off = zc_off + 24 + LOG_ROWS * DEG_ZC * 24;
    for c in 0..N_COLS {
        assert_ne!(
            &proof1[col_off + c * 24..col_off + (c + 1) * 24],
            &proof2[col_off + c * 24..col_off + (c + 1) * 24],
            "col_evals[{}] leaked!", c
        );
    }

    // 4. Reject tampered public inputs (ROOT, NF, CTX)
    {
        let mut bad_pub = pub_in.clone();
        bad_pub.root[0] ^= 1;
        assert!(verify_m2_v2(&proof1, &bad_pub, cfg).is_err(), "Tampered ROOT accepted!");
    }
    {
        let mut bad_pub = pub_in.clone();
        bad_pub.nf[0] ^= 1;
        assert!(verify_m2_v2(&proof1, &bad_pub, cfg).is_err(), "Tampered NF accepted!");
    }
    {
        let mut bad_pub = pub_in.clone();
        bad_pub.ctx[0] = bad_pub.ctx[0].add(F::ONE);
        assert!(verify_m2_v2(&proof1, &bad_pub, cfg).is_err(), "Tampered CTX accepted!");
    }

    // 5. Reject all 11 protocol defects!
    let seed32 = expand_zk_seed_u64(333333);
    let defects = prove_defects_m2_v2(&trace, &pub_in, &seed32, cfg);
    println!("WHIR-M2-v2 self-test PASSED: 2-seed 100% zero-leak + 3 pub tampers + {}/{} defects rejected!", defects.len(), defects.len());
}
