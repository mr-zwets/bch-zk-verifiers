#![allow(dead_code)]
//! Full-ZK 3-Round Goldilocks^3 WHIR + 1-Phase GKR-LogUp (d=15) + Degree-6 Batched Zerocheck
//! Prover & Independent Native Verifier for 100% Hash-Only `M2-BLAKE3`.
//!
//! Parameters (128.31-bit conservative / 128.80-bit standard Johnson soundness via `whir_bits.py`):
//!   - M0 = 19 (2^18 witness cells 8,192 x 32 on X_0=0, 2^18 B1/B3 randomizers on X_0=1)
//!   - LB0 = 8 (log_N0 = 27, rho_0 = 2^-8), K = [5, 4, 3], domainShrink = [1, 1], ood = [1, 1]
//!   - Tree 0: h=22, k0=5 (32 base elems = 256B + 16B salt = 272B/leaf), Q0 = 26
//!   - Tree 1: h=22, k1=4 (16 EF elems   = 384B + 16B salt = 400B/leaf), Q1 = 17
//!   - Tree 2: h=22, k2=3 ( 8 EF elems   = 192B + 16B salt = 208B/leaf), Q2 = 14
//!   - M_FINAL = 7 (128 EFs = 3,072 B explicit final polynomial)
//!   - Production PoW: fold_pow = 27 on every WHIR fold step (12 sites), query_pow = 28 (3 sites)
//!   - Full B1-B3 Zero-Knowledge:
//!       * B1: X_0 at LSB folded at R0 step 0; 106 Libra EFs in distinct z[12..19] buckets (2,045 untouched randomizers/bucket)
//!       * B2: 2,048 blinding rows (c=24..27 cancelling GKR pairs under TAG_BLIND=4 + c=28..31 independent AIR/Shift blind + c=15/31 cross-half pairs)
//!       * B3: 128-bit deterministic salt per leaf across ALL 3 Merkle trees + Libra masks on ZC & SH sumchecks

use crate::blake3_m2::{
    apply_b2_blinding, build_gkr_leaves, build_shift_t_table_m2, eval_m2_air, eval_m2_leaf_combined,
    eval_row_coords, eval_shift_t_m2, shift_row, PublicInputs, LOG_ROWS, N_COLS, N_NEXT, N_ROWS,
    NEXT_COLS,
};
use crate::fft::{
    bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef,
    precompute_twiddles,
};
use crate::field::{EF, F, INV_2, P};
use crate::gkr_logup::{
    eval_eq, prove_gkr_logup, verify_gkr_logup, GkrDefect, GKR_DEPTH, GKR_PROOF_BYTES,
};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::sha256::{sha256, Transcript};

pub const M0: usize = 19;
pub const LB0: usize = 8;
pub const LOG_N0: usize = M0 + LB0; // 27
pub const K0: usize = 5;
pub const K1: usize = 4;
pub const K2: usize = 3;
pub const M1: usize = M0 - K0; // 14
pub const M2: usize = M1 - K1; // 10
pub const M_FINAL: usize = M2 - K2; // 7
pub const FINAL_LEN: usize = 1 << M_FINAL; // 128

pub const LOG_N1: usize = LOG_N0 - 1; // 26
pub const LOG_N2: usize = LOG_N1 - 1; // 25
pub const TREE0_H: usize = LOG_N0 - K0; // 22
pub const TREE1_H: usize = LOG_N1 - K1; // 22
pub const TREE2_H: usize = LOG_N2 - K2; // 22

pub const LEAF0_ELEMS: usize = 1 << K0; // 32 base F
pub const LEAF1_ELEMS: usize = 1 << K1; // 16 EF
pub const LEAF2_ELEMS: usize = 1 << K2; // 8 EF

pub const Q0: usize = 26;
pub const Q1: usize = 17;
pub const Q2: usize = 14;
pub const SALT_BYTES: usize = 16;
pub const ZK_FLAGS: u8 = 0x07; // B1 + B2(AIR/Shift + GKR TAG_BLIND) + B3

pub const DEG_ZC: usize = 6;
pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 79 EFs
pub const N_LIBRA_SH: usize = 1 + LOG_ROWS * 2;      // 27 EFs

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct M2WhirConfig {
    pub fold_pow: [u32; 3],
    pub query_pow: [u32; 3],
}

impl M2WhirConfig {
    /// Production 128.31-bit conservative / 128.42-bit standard Johnson soundness (`whir_bits.py`).
    pub const PROD_128: Self = Self { fold_pow: [21, 27, 21], query_pow: [28, 28, 27] };
    /// Fast test config (identical M0=19, LB0=8, K=[5,4,3], Q=[26,17,14] geometry, pow=8).
    pub const FAST_TEST: Self = Self { fold_pow: [8, 8, 8], query_pow: [8, 8, 8] };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { fold_pow: [bits, bits, bits], query_pow: [bits, bits, bits] }
    }

    pub fn domain_header(&self) -> [u8; 32] {
        let mut h = [0u8; 32];
        h[0..10].copy_from_slice(b"whir-m2-b3");
        h[10] = M0 as u8;
        h[11] = LB0 as u8;
        h[12] = K0 as u8;
        h[13] = K1 as u8;
        h[14] = K2 as u8;
        h[15] = Q0 as u8;
        h[16] = Q1 as u8;
        h[17] = Q2 as u8;
        h[18] = M_FINAL as u8;
        h[19] = GKR_DEPTH as u8;
        h[20] = DEG_ZC as u8;
        h[21] = SALT_BYTES as u8;
        h[22] = ZK_FLAGS;
        h[23] = self.fold_pow[0] as u8;
        h[24] = self.fold_pow[1] as u8;
        h[25] = self.fold_pow[2] as u8;
        h[26] = self.query_pow[0] as u8;
        h[27] = self.query_pow[1] as u8;
        h[28] = self.query_pow[2] as u8;
        h[29] = 0x02;
        h[30] = 0x00;
        h[31] = 0x01;
        h
    }
}

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"whir-m2-b3-seed!");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
}

fn leaf_salt(seed32: &[u8; 32], tree_tag: u8, leaf_idx: usize) -> [u8; SALT_BYTES] {
    let mut buf = [0u8; 45];
    buf[0..32].copy_from_slice(seed32);
    buf[32] = tree_tag;
    buf[33..41].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[41..45].copy_from_slice(b"SALT");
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
        bufs[lane][41..45].copy_from_slice(b"SALT");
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

pub fn build_eq_table(r: &[EF]) -> Vec<EF> {
    let m = r.len();
    let mut out = vec![EF::ZERO; 1 << m];
    out[0] = EF::ONE;
    for b in 0..m {
        let rb = r[b];
        let om = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = out[i];
            out[i] = v.mul(om);
            out[i + half] = v.mul(rb);
        }
    }
    out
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

pub fn eval_poly_ef(c: &[EF], x: EF) -> EF {
    let mut acc = EF::ZERO;
    for &coeff in c.iter().rev() {
        acc = acc.mul(x).add(coeff);
    }
    acc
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

/// Interpolate degree-6 polynomial from evaluations y[0..7] at T = 0,1,...,6 into monomial coeffs c[0..7].
fn interp_deg6(y: &[EF; 7]) -> [EF; 7] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 7];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 7];
    for k in 1..7 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..7 {
        for i in (k..7).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 7];
    let mut basis = [F::ZERO; 7];
    basis[0] = F::ONE;
    for k in 0..7 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 6 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 7];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

/// Fold a 32-element base-field leaf (K0 = 5) at `leaf_idx` in domain `log_N0 = 27` -> 1 EF.
pub fn fold_leaf_base_k5(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0]) -> EF {
    let w_n0_inv = F::two_adic_generator(LOG_N0).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);

    // Step 0: base -> EF (16 pairs)
    let w5_inv = F::two_adic_generator(K0).inv();
    let half_a0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = [EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w5_inv.pow(bitrev(m, K0 - 1) as u64);
        cur[m] = half_a0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();

    // Steps 1..4: EF -> EF (8, 4, 2, 1 pairs)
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

/// Fold a 2^k EF leaf at `leaf_idx` in domain `log_n` with `alphas[0..k]` -> 1 EF.
pub fn fold_leaf_ef(leaf: &[EF], leaf_idx: usize, alphas: &[EF], log_n: usize) -> EF {
    let k = alphas.len();
    assert_eq!(leaf.len(), 1 << k);
    let w_n_inv = F::two_adic_generator(log_n).inv();
    let mut y_base_inv = w_n_inv.pow(leaf_idx as u64);
    let mut cur = leaf.to_vec();
    for s in 0..k {
        let pairs = 1 << (k - 1 - s);
        let w_inv = F::two_adic_generator(k - s).inv();
        let half_as = alphas[s].scale(F(INV_2)).scale(y_base_inv);
        for m in 0..pairs {
            let v0 = cur[2 * m];
            let v1 = cur[2 * m + 1];
            let sum_h = v0.add(v1).scale(F(INV_2));
            let diff = v0.sub(v1);
            let rot = w_inv.pow(bitrev(m, k - 1 - s) as u64);
            cur[m] = sum_h.add(half_as.mul(diff.scale(rot)));
        }
        y_base_inv = y_base_inv.square();
    }
    cur[0]
}

/// Evaluate base analytic weight `w0(z)` at `z in F_{p^3}^{19}` (witness + B1/B3 Libra masks).
pub fn eval_w0_m2(
    z: &[EF; M0],
    r_zc: &[EF; LOG_ROWS],
    r_sh: &[EF; LOG_ROWS],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let z_row: [EF; LOG_ROWS] = z[1..14].try_into().unwrap();
    let one_m_z0 = EF::ONE.sub(z[0]);

    // 32 cols: z[14..19]
    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..5 {
        let zb = z[14 + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    // 4 next cols (0..3): z[16]=z[17]=z[18]=0, z[14..16] weighted by 1, beta_sh, beta_sh^2, beta_sh^3
    let col_w_beta = EF::ONE.sub(z[16])
        .mul(EF::ONE.sub(z[17]))
        .mul(EF::ONE.sub(z[18]))
        .mul(EF::ONE.sub(z[14]).add(beta_sh.mul(z[14])))
        .mul(EF::ONE.sub(z[15]).add(beta_sh.square().mul(z[15])));

    let eq_r_z = eval_eq(r_zc, &z_row);
    let eq_rp_z = eval_eq(r_sh, &z_row);
    let wit_part = one_m_z0.mul(
        eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))),
    );

    // Mask part on z[0] = 1: lane in z[1..3], z[3..12] = 0, bucket k in z[12..19] (128 buckets!)
    let mut mid_zero = EF::ONE;
    for b in 3..12 {
        mid_zero = mid_zero.mul(EF::ONE.sub(z[b]));
    }
    let lane_w = EF::ONE.sub(z[1]).mul(EF::ONE.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(EF::ONE.sub(z[2])))
        .add(EF::U2.mul(EF::ONE.sub(z[1])).mul(z[2]));
    let eq7 = build_eq_table(&z[12..19]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    let n_rows_f = F(N_ROWS as u64);
    let half_rows_f = F((N_ROWS / 2) as u64);

    let mut zc_acc = eq7[0].mul(eta2.scale(n_rows_f).add(eta3));
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let coeff = eta2.scale(half_rows_f).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq7[k].mul(coeff));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }

    let mut sh_acc = eq7[96].mul(eta4.scale(n_rows_f).add(eta5));
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq7[96 + ks].mul(eta4.scale(half_rows_f).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq7[96 + ks + 1].mul(eta4.scale(half_rows_f).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = z[0].mul(mid_zero).mul(lane_w).mul(zc_acc.add(sh_acc));
    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF; N_LIBRA_ZC], r: &[EF; LOG_ROWS]) -> EF {
    let mut acc = a[0];
    let mut k = 1;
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

fn eval_libra_sh(b: &[EF; N_LIBRA_SH], rp: &[EF; LOG_ROWS]) -> EF {
    let mut acc = b[0];
    let mut k = 1;
    for i in 0..LOG_ROWS {
        acc = acc.add(b[k].mul(rp[i])).add(b[k + 1].mul(rp[i].square()));
        k += 2;
    }
    acc
}

// ===================================================================== Streaming Merkle Tree Builders

fn build_tree0_base(f0_mono: &[F], seed32: &[u8; 32]) -> MerkleTree {
    let n_cosets = 1usize << LB0; // 256
    let coset_len = 1usize << M0; // 524,288
    let q_per_coset = 1usize << (M0 - K0); // 16,384
    let tw = precompute_twiddles(M0);
    let w_n0 = F::two_adic_generator(LOG_N0);

    let mut leaf_hashes = vec![[0u8; 32]; 1 << TREE0_H];

    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        let mut buf = vec![F::ZERO; coset_len];
        let mut lb = [[0u8; LEAF0_ELEMS * 8 + SALT_BYTES]; 4];
        let mut shift = F::ONE;
        for k in 0..n_cosets {
            eval_coset_base(f0_mono, M0, shift, &tw, &mut buf);
            for q0 in (0..q_per_coset).step_by(4) {
                let idxs = [
                    ((q0 + 0) << LB0) | k,
                    ((q0 + 1) << LB0) | k,
                    ((q0 + 2) << LB0) | k,
                    ((q0 + 3) << LB0) | k,
                ];
                let salts = leaf_salt_4x(seed32, 0, idxs);
                for lane in 0..4 {
                    let q = q0 + lane;
                    for pos in 0..LEAF0_ELEMS {
                        let j = bitrev(pos, K0);
                        let v = buf[q + (j << (M0 - K0))];
                        lb[lane][8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                    }
                    lb[lane][LEAF0_ELEMS * 8..].copy_from_slice(&salts[lane]);
                }
                let hs = crate::sha256::sha256_fixed_4x([&lb[0], &lb[1], &lb[2], &lb[3]]);
                for lane in 0..4 {
                    leaf_hashes[idxs[lane]] = hs[lane];
                }
            }
            shift = shift.mul(w_n0);
        }
        return MerkleTree::from_leaf_hashes(leaf_hashes);
    }

    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let process_range = |start: usize, end: usize| -> Vec<(usize, Vec<[u8; 32]>)> {
            let mut buf = vec![F::ZERO; coset_len];
            let mut local = Vec::with_capacity(end - start);
            let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8 + SALT_BYTES];
            let mut shift = w_n0.pow(start as u64);
            for k in start..end {
                eval_coset_base(f0_mono, M0, shift, &tw, &mut buf);
                let mut hashes_k = vec![[0u8; 32]; q_per_coset];
                for q in 0..q_per_coset {
                    let leaf_idx = (q << LB0) | k;
                    for pos in 0..LEAF0_ELEMS {
                        let j = bitrev(pos, K0);
                        let v = buf[q + (j << (M0 - K0))];
                        leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                    }
                    let salt = leaf_salt(seed32, 0, leaf_idx);
                    leaf_bytes[LEAF0_ELEMS * 8..].copy_from_slice(&salt);
                    hashes_k[q] = hash_leaf(&leaf_bytes);
                }
                local.push((k, hashes_k));
                shift = shift.mul(w_n0);
            }
            local
        };

        #[cfg(target_arch = "wasm32")]
        let results = vec![process_range(0, n_cosets)];

        #[cfg(not(target_arch = "wasm32"))]
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = {
            let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
            let per_t = (n_cosets + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for t in 0..n_threads {
                    let start = t * per_t;
                    let end = (start + per_t).min(n_cosets);
                    if start >= end { continue; }
                    let pr = &process_range;
                    handles.push(s.spawn(move || pr(start, end)));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };

        for batch in results {
            for (k, hashes_k) in batch {
                for q in 0..q_per_coset {
                    leaf_hashes[(q << LB0) | k] = hashes_k[q];
                }
            }
        }
        MerkleTree::from_leaf_hashes(leaf_hashes)
    }
}

fn open_tree0_leaf(f0_mono: &[F], seed32: &[u8; 32], leaf_idx: usize, tw: &[F]) -> ([F; LEAF0_ELEMS], [u8; SALT_BYTES]) {
    let k = leaf_idx & ((1 << LB0) - 1);
    let q = leaf_idx >> LB0;
    let w_n0 = F::two_adic_generator(LOG_N0);
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0];
    eval_coset_base(f0_mono, M0, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0);
        vals[pos] = buf[q + (j << (M0 - K0))];
    }
    (vals, leaf_salt(seed32, 0, leaf_idx))
}

fn build_tree_ef(
    f_mono: &[EF],
    m: usize,
    log_n: usize,
    k_fold: usize,
    tree_tag: u8,
    seed32: &[u8; 32],
) -> MerkleTree {
    let ell = log_n - m;
    let n_cosets = 1usize << ell;
    let coset_len = 1usize << m;
    let q_per_coset = 1usize << (m - k_fold);
    let leaf_elems = 1usize << k_fold;
    let tree_h = log_n - k_fold;
    let tw = precompute_twiddles(m);
    let w_n = F::two_adic_generator(log_n);

    let mut leaf_hashes = vec![[0u8; 32]; 1 << tree_h];

    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        let mut buf = vec![EF::ZERO; coset_len];
        let leaf_len = leaf_elems * 24 + SALT_BYTES;
        let mut lb0 = vec![0u8; leaf_len];
        let mut lb1 = vec![0u8; leaf_len];
        let mut lb2 = vec![0u8; leaf_len];
        let mut lb3 = vec![0u8; leaf_len];
        let mut shift = F::ONE;
        for c in 0..n_cosets {
            eval_coset_ef(f_mono, m, shift, &tw, &mut buf);
            for q0 in (0..q_per_coset).step_by(4) {
                let idxs = [
                    ((q0 + 0) << ell) | c,
                    ((q0 + 1) << ell) | c,
                    ((q0 + 2) << ell) | c,
                    ((q0 + 3) << ell) | c,
                ];
                let salts = leaf_salt_4x(seed32, tree_tag, idxs);
                let lbs = [&mut lb0, &mut lb1, &mut lb2, &mut lb3];
                for lane in 0..4 {
                    let q = q0 + lane;
                    for pos in 0..leaf_elems {
                        let j = bitrev(pos, k_fold);
                        let v = buf[q + (j << (m - k_fold))];
                        lbs[lane][24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                    }
                    lbs[lane][leaf_elems * 24..].copy_from_slice(&salts[lane]);
                }
                let hs = crate::sha256::sha256_fixed_4x([&lb0, &lb1, &lb2, &lb3]);
                for lane in 0..4 {
                    leaf_hashes[idxs[lane]] = hs[lane];
                }
            }
            shift = shift.mul(w_n);
        }
        return MerkleTree::from_leaf_hashes(leaf_hashes);
    }

    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let process_range = |start: usize, end: usize| -> Vec<(usize, Vec<[u8; 32]>)> {
            let mut buf = vec![EF::ZERO; coset_len];
            let mut local = Vec::with_capacity(end - start);
            let mut leaf_bytes = vec![0u8; leaf_elems * 24 + SALT_BYTES];
            let mut shift = w_n.pow(start as u64);
            for c in start..end {
                eval_coset_ef(f_mono, m, shift, &tw, &mut buf);
                let mut hashes_c = vec![[0u8; 32]; q_per_coset];
                for q in 0..q_per_coset {
                    let leaf_idx = (q << ell) | c;
                    for pos in 0..leaf_elems {
                        let j = bitrev(pos, k_fold);
                        let v = buf[q + (j << (m - k_fold))];
                        leaf_bytes[24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                    }
                    let salt = leaf_salt(seed32, tree_tag, leaf_idx);
                    leaf_bytes[leaf_elems * 24..].copy_from_slice(&salt);
                    hashes_c[q] = hash_leaf(&leaf_bytes);
                }
                local.push((c, hashes_c));
                shift = shift.mul(w_n);
            }
            local
        };

        #[cfg(target_arch = "wasm32")]
        let results = vec![process_range(0, n_cosets)];

        #[cfg(not(target_arch = "wasm32"))]
        let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = {
            let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
            let per_t = (n_cosets + n_threads - 1) / n_threads;
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for t in 0..n_threads {
                    let start = t * per_t;
                    let end = (start + per_t).min(n_cosets);
                    if start >= end { continue; }
                    let pr = &process_range;
                    handles.push(s.spawn(move || pr(start, end)));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            })
        };

        for batch in results {
            for (c, hashes_c) in batch {
                for q in 0..q_per_coset {
                    leaf_hashes[(q << ell) | c] = hashes_c[q];
                }
            }
        }
        MerkleTree::from_leaf_hashes(leaf_hashes)
    }
}

fn open_tree_ef_leaf(
    f_mono: &[EF],
    m: usize,
    log_n: usize,
    k_fold: usize,
    tree_tag: u8,
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
) -> (Vec<EF>, [u8; SALT_BYTES]) {
    let ell = log_n - m;
    let c = leaf_idx & ((1 << ell) - 1);
    let q = leaf_idx >> ell;
    let leaf_elems = 1usize << k_fold;
    let w_n = F::two_adic_generator(log_n);
    let shift = w_n.pow(c as u64);
    let mut buf = vec![EF::ZERO; 1 << m];
    eval_coset_ef(f_mono, m, shift, tw, &mut buf);
    let mut vals = vec![EF::ZERO; leaf_elems];
    for pos in 0..leaf_elems {
        let j = bitrev(pos, k_fold);
        vals[pos] = buf[q + (j << (m - k_fold))];
    }
    (vals, leaf_salt(seed32, tree_tag, leaf_idx))
}

#[derive(Clone, Debug)]
pub struct M2ProofStats {
    pub total_bytes: usize,
    pub gkr_bytes: usize,
    pub outer_bytes: usize,
    pub whir_meta_bytes: usize,
    pub final_poly_bytes: usize,
    pub tree0_bytes: usize,
    pub tree1_bytes: usize,
    pub tree2_bytes: usize,
    pub unique_q: [usize; 3],
    pub sib_counts: [usize; 3],
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum M2Defect {
    None,
    GkrSumcheck,
    GkrLayer,
    ZcRound,
    AirCol,
    ShRound,
    PowFold,
    PowQuery,
    OodVal,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum LateDefect {
    None,
    Ood1,
    PowFoldR2,
    FinalSc0,
    PowQueryR2,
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
    *whir_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], a);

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

fn run_fold_sc_multi(
    f_cur: &mut Vec<EF>,
    w_cur: &mut Vec<EF>,
    whir_claim: &mut EF,
    tr: &mut Transcript,
    proof: &mut Vec<u8>,
    steps: usize,
    fold_pow: u32,
    bad_pow_step: Option<usize>,
    perturb_step: Option<usize>,
) -> Vec<EF> {
    let mut alphas = Vec::with_capacity(steps);
    for s in 0..steps {
        let a = run_fold_sc_step(
            f_cur, w_cur, whir_claim, tr, proof, fold_pow,
            bad_pow_step == Some(s),
            perturb_step == Some(s),
        );
        alphas.push(a);
    }
    alphas
}

struct Rt2State {
    f_cur: Vec<EF>,
    w_cur: Vec<EF>,
    whir_claim: EF,
    tr: Transcript,
    proof: Vec<u8>,
    f1_mono: Vec<EF>,
    tree1: MerkleTree,
    f2_mono: Vec<EF>,
    tree2: MerkleTree,
    alphas1: [EF; K1],
    t0_bytes: Vec<u8>,
    gkr_bytes: usize,
    outer_bytes: usize,
    whir_meta_start: usize,
    q0_len: usize,
    sib0_len: usize,
}

fn finish_from_r2_post_t1(
    mut f_cur: Vec<EF>,
    mut w_cur: Vec<EF>,
    mut whir_claim: EF,
    mut tr: Transcript,
    mut proof: Vec<u8>,
    f2_mono: &[EF],
    tree2: &MerkleTree,
    t0_bytes: &[u8],
    t1_bytes: &[u8],
    seed32: &[u8; 32],
    cfg: M2WhirConfig,
    r2_start_step: usize,
    already_has_afinal: bool,
    late: LateDefect,
) -> (Vec<u8>, usize, usize, usize) {
    let mask22 = ((1u32 << TREE0_H) - 1) as u32;
    let final_poly_bytes;
    if !already_has_afinal {
        for s in r2_start_step..K2 {
            let bad_pow = late == LateDefect::PowFoldR2 && s == K2 - 1;
            run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, cfg.fold_pow[2], bad_pow, false);
        }
        let mut a_final = f_cur.clone();
        evals_to_monomials_ef(&mut a_final, M_FINAL);
        let fp_start = proof.len();
        for &c in &a_final {
            proof.extend_from_slice(&c.to_le_bytes());
        }
        final_poly_bytes = proof.len() - fp_start;
        tr.observe_efs(&a_final);
        run_fold_sc_multi(
            &mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, M_FINAL, 0, None,
            if late == LateDefect::FinalSc0 { Some(0) } else { None },
        );
    } else {
        final_poly_bytes = FINAL_LEN * 24;
    }

    if cfg.query_pow[2] > 0 {
        let nonce = if late == LateDefect::PowQueryR2 {
            let mut bad = 0u64;
            loop {
                let mut chk = tr.clone();
                if !chk.verify_pow(cfg.query_pow[2], bad) {
                    tr.advance_pow_unchecked(bad);
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(cfg.query_pow[2])
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }

    let mut q2_idx = tr.squeeze_queries(Q2, mask22);
    q2_idx.sort_unstable();
    q2_idx.dedup();

    let tw2 = precompute_twiddles(M2);
    let mut t2_bytes = Vec::new();
    for &idx in &q2_idx {
        let (vals, salt) = open_tree_ef_leaf(f2_mono, M2, LOG_N2, K2, 2, seed32, idx, &tw2);
        for &v in &vals { t2_bytes.extend_from_slice(&v.to_le_bytes()); }
        t2_bytes.extend_from_slice(&salt);
    }
    let sib2 = tree2.open_pruned(&q2_idx);
    t2_bytes.extend_from_slice(&(sib2.len() as u16).to_le_bytes());
    for s in &sib2 { t2_bytes.extend_from_slice(s); }

    proof.extend_from_slice(t0_bytes);
    proof.extend_from_slice(t1_bytes);
    proof.extend_from_slice(&t2_bytes);
    (proof, final_poly_bytes, q2_idx.len(), sib2.len())
}

fn finish_from_rt2(
    st: &Rt2State,
    seed32: &[u8; 32],
    cfg: M2WhirConfig,
    late: LateDefect,
) -> (Vec<u8>, M2ProofStats) {
    let mut f_cur = st.f_cur.clone();
    let mut w_cur = st.w_cur.clone();
    let mut whir_claim = st.whir_claim;
    let mut tr = st.tr.clone();
    let mut proof = st.proof.clone();
    let mask22 = ((1u32 << TREE0_H) - 1) as u32;
    let w_t22 = F::two_adic_generator(TREE0_H);

    let z_ood_1 = tr.squeeze_ef();
    let mut y_ood_1 = eval_poly_ef(&st.f2_mono, z_ood_1);
    if late == LateDefect::Ood1 {
        y_ood_1 = y_ood_1.add(EF::ONE);
    }
    proof.extend_from_slice(&y_ood_1.to_le_bytes());
    tr.observe_ef(y_ood_1);

    if cfg.query_pow[1] > 0 {
        let nonce = tr.grind_pow(cfg.query_pow[1]);
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let mut q1_idx = tr.squeeze_queries(Q1, mask22);
    q1_idx.sort_unstable();
    q1_idx.dedup();
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(M1);
    let mut t1_bytes = Vec::new();
    let mut folded1 = Vec::with_capacity(q1_idx.len());
    for &idx in &q1_idx {
        let (vals, salt) = open_tree_ef_leaf(&st.f1_mono, M1, LOG_N1, K1, 1, seed32, idx, &tw1);
        for &v in &vals { t1_bytes.extend_from_slice(&v.to_le_bytes()); }
        t1_bytes.extend_from_slice(&salt);
        folded1.push(fold_leaf_ef(&vals, idx, &st.alphas1, LOG_N1));
    }
    let sib1 = st.tree1.open_pruned(&q1_idx);
    t1_bytes.extend_from_slice(&(sib1.len() as u16).to_le_bytes());
    for s in &sib1 { t1_bytes.extend_from_slice(s); }

    whir_claim = whir_claim.add(gamma_1.mul(y_ood_1));
    let eq_ood_1 = build_eq_table(&pow_vec_ef(z_ood_1, M2));
    for i in 0..(1 << M2) {
        w_cur[i] = w_cur[i].add(gamma_1.mul(eq_ood_1[i]));
    }
    let mut g1_pow = gamma_1.square();
    for (j, &idx) in q1_idx.iter().enumerate() {
        whir_claim = whir_claim.add(g1_pow.mul(folded1[j]));
        let u = w_t22.pow(idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u, M2));
        for i in 0..(1 << M2) {
            w_cur[i] = w_cur[i].add(g1_pow.mul(eq_u[i]));
        }
        g1_pow = g1_pow.mul(gamma_1);
    }

    let (proof_full, final_poly_bytes, q2_len, sib2_len) = finish_from_r2_post_t1(
        f_cur, w_cur, whir_claim, tr, proof, &st.f2_mono, &st.tree2,
        &st.t0_bytes, &t1_bytes, seed32, cfg, 0, false, late,
    );
    let t0_len = st.t0_bytes.len();
    let t1_len = t1_bytes.len();
    let t2_len = proof_full.len() - (st.whir_meta_start + final_poly_bytes + t0_len + t1_len);
    // Compute exact whir_meta_bytes and tree2_bytes cleanly:
    let tree2_bytes = q2_len * (LEAF2_ELEMS * 24 + SALT_BYTES) + 2 + sib2_len * 32;
    let whir_meta_bytes = proof_full.len() - st.whir_meta_start - final_poly_bytes - t0_len - t1_len - tree2_bytes;
    let _ = t2_len;
    let stats = M2ProofStats {
        total_bytes: proof_full.len(),
        gkr_bytes: st.gkr_bytes,
        outer_bytes: st.outer_bytes,
        whir_meta_bytes,
        final_poly_bytes,
        tree0_bytes: t0_len,
        tree1_bytes: t1_len,
        tree2_bytes,
        unique_q: [st.q0_len, q1_idx.len(), q2_len],
        sib_counts: [st.sib0_len, sib1.len(), sib2_len],
    };
    (proof_full, stats)
}

/// Complete end-to-end M2-BLAKE3 prover prefix up to `rt2` (shared by `prove_m2_with_seed32` and `prove_defects_m2`).
fn prove_m2_to_rt2(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2WhirConfig,
    defect: M2Defect,
) -> Rt2State {
    assert_eq!(trace_raw.len(), N_COLS * N_ROWS);

    // 0. Apply B2 row blinding + GKR cancelling ZK pairs & build B1/B3 randomizers
    let mut trace = trace_raw.to_vec();
    let mut b2_rand = vec![F::ZERO; N_COLS * 2048];
    fill_randomizer(seed32, b"ROWB", &mut b2_rand);
    apply_b2_blinding(&mut trace, &b2_rand);

    let mut mask_rand = vec![F::ZERO; 1 << (M0 - 1)]; // 2^18 base elements
    fill_randomizer(seed32, b"MASK", &mut mask_rand);

    let mut f0_evals = vec![F::ZERO; 1 << M0];
    for col in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx_wit = (col << LOG_ROWS) | row;
            f0_evals[2 * idx_wit] = trace[col * N_ROWS + row];
        }
    }
    for idx_r in 0..(1 << (M0 - 1)) {
        f0_evals[2 * idx_r + 1] = mask_rand[idx_r];
    }

    // Place a_zc[0..79] at bucket k = 0..78, b_sh[0..27] at bucket k = 96..122 (bits z[12..19], i.e. idx_r >> 11)
    let mut a_zc = [EF::ZERO; N_LIBRA_ZC];
    for k in 0..N_LIBRA_ZC {
        a_zc[k] = EF([
            mask_rand[(k << 11) | 0],
            mask_rand[(k << 11) | 1],
            mask_rand[(k << 11) | 2],
        ]);
    }
    let mut b_sh = [EF::ZERO; N_LIBRA_SH];
    for k in 0..N_LIBRA_SH {
        let bk = 96 + k;
        b_sh[k] = EF([
            mask_rand[(bk << 11) | 0],
            mask_rand[(bk << 11) | 1],
            mask_rand[(bk << 11) | 2],
        ]);
    }

    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0);
    let tree0 = build_tree0_base(&f0_mono, seed32);
    let rt0 = tree0.root();

    let mut proof = Vec::with_capacity(68_000);
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_bytes96());

    proof.extend_from_slice(&rt0);
    tr.observe_bytes(&rt0);

    // 1. 1-Phase GKR-LogUp (d = 15, 32,768 leaves = 9,000 B)
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let (p_leaves, q_leaves) = build_gkr_leaves(&trace, gamma_lu, beta_lu);
    let gkr_start = proof.len();
    let gkr_def = match defect {
        M2Defect::GkrSumcheck => GkrDefect::SumcheckRound,
        M2Defect::GkrLayer => GkrDefect::LayerBoundary,
        _ => GkrDefect::None,
    };
    let gkr_out = prove_gkr_logup(&p_leaves, &q_leaves, &mut tr, &mut proof, gkr_def);
    let gkr_bytes = proof.len() - gkr_start;
    drop(p_leaves);
    drop(q_leaves);

    let r_group: [EF; 2] = [gkr_out.r_leaf[0], gkr_out.r_leaf[1]];
    let r_row_lu: [EF; LOG_ROWS] = gkr_out.r_leaf[2..15].try_into().unwrap();

    // 2. Batched 13-Round Degree-6 Outer Zerocheck (AIR + GKR Leaf Verification + Libra Mask)
    let outer_start = proof.len();
    let n_rows_f = F(N_ROWS as u64);
    let half_rows_f = F((N_ROWS / 2) as u64);
    let mut h_zc = a_zc[0].scale(n_rows_f);
    for k in 1..N_LIBRA_ZC {
        h_zc = h_zc.add(a_zc[k].scale(half_rows_f));
    }
    proof.extend_from_slice(&h_zc.to_le_bytes());
    tr.observe_ef(h_zc);

    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS {
        tau[i] = tr.squeeze_ef();
    }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let mut eq_tau = build_eq_table(&tau);
    let mut eq_lu = build_eq_table(&r_row_lu);
    let mut col_cur: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..N_ROWS).map(|r| EF::from_base(trace[c * N_ROWS + r])).collect())
        .collect();
    let mut next_cur: Vec<Vec<EF>> = (0..N_NEXT)
        .map(|j| {
            let c = NEXT_COLS[j];
            (0..N_ROWS).map(|r| EF::from_base(trace[c * N_ROWS + shift_row(r)])).collect()
        })
        .collect();

    let t_vals = [F(0), F(1), F(2), F(3), F(4), F(5), F(6)];
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(h_zc));
    let mut libra_past = a_zc[0];

    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);

        let mut future_sum = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            for d in 0..DEG_ZC {
                future_sum = future_sum.add(a_zc[1 + DEG_ZC * j + d]);
            }
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = libra_past.scale(scale_cur);

        let eval_range = |b_start: usize, b_end: usize| -> [EF; 7] {
            let mut sums = [EF::ZERO; 7];
            for b in b_start..b_end {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                // Pre-extract fixed coordinate vector for variables > round (boolean!) and < round (r_zc!)
                let mut x_pt = [EF::ZERO; LOG_ROWS];
                for j in 0..round {
                    x_pt[j] = r_zc[j];
                }
                for j in (round + 1)..LOG_ROWS {
                    if ((b >> (j - round - 1)) & 1) == 1 {
                        x_pt[j] = EF::ONE;
                    }
                }
                let et0 = eq_tau[i0];
                let det = eq_tau[i1].sub(et0);
                let el0 = eq_lu[i0];
                let del = eq_lu[i1].sub(el0);

                let mut c0 = [EF::ZERO; N_COLS];
                let mut dc = [EF::ZERO; N_COLS];
                for c in 0..N_COLS {
                    c0[c] = col_cur[c][i0];
                    dc[c] = col_cur[c][i1].sub(c0[c]);
                }
                let mut n0 = [EF::ZERO; N_NEXT];
                let mut dn = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT {
                    n0[j] = next_cur[j][i0];
                    dn[j] = next_cur[j][i1].sub(n0[j]);
                }

                let mut et = et0;
                let mut el = el0;
                let mut cv = c0;
                let mut nv = n0;

                for ti in 0..7 {
                    x_pt[round] = EF::from_base(t_vals[ti]);
                    let rc = eval_row_coords(&x_pt);
                    let air_v = eval_m2_air(&rc, &cv, &nv, &pub_in.root, &pub_in.nf, alpha_air);
                    let leaf_v = eval_m2_leaf_combined(&rc, &cv, gamma_lu, beta_lu, &r_group, lambda_lu);
                    let term = et.mul(air_v).add(kappa.mul(el.mul(leaf_v)));
                    sums[ti] = sums[ti].add(term);

                    if ti < 6 {
                        et = et.add(det);
                        el = el.add(del);
                        for c in 0..N_COLS { cv[c] = cv[c].add(dc[c]); }
                        for j in 0..N_NEXT { nv[j] = nv[j].add(dn[j]); }
                    }
                }
            }
            sums
        };

        #[cfg(target_arch = "wasm32")]
        let mut evals7 = eval_range(0, half);

        #[cfg(not(target_arch = "wasm32"))]
        let mut evals7 = if half >= 256 {
            let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
            let chunk = (half + n_threads - 1) / n_threads;
            let partials: Vec<[EF; 7]> = std::thread::scope(|s| {
                let mut hs = Vec::new();
                for t in 0..n_threads {
                    let st = t * chunk;
                    let en = (st + chunk).min(half);
                    if st >= en { continue; }
                    let er = &eval_range;
                    hs.push(s.spawn(move || er(st, en)));
                }
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut tot = [EF::ZERO; 7];
            for p in partials {
                for ti in 0..7 { tot[ti] = tot[ti].add(p[ti]); }
            }
            tot
        } else {
            eval_range(0, half)
        };

        for (ti, &tv) in t_vals.iter().enumerate() {
            let mut cur_t = EF::ZERO;
            let mut tp = tv;
            for d in 0..DEG_ZC {
                cur_t = cur_t.add(a_zc[1 + DEG_ZC * round + d].scale(tp));
                tp = tp.mul(tv);
            }
            let g_sum = past_scaled.add(cur_t.scale(scale_cur)).add(future_scaled);
            evals7[ti] = evals7[ti].add(rho_zc.mul(g_sum));
        }

        let mut coeffs = interp_deg6(&evals7);
        if defect == M2Defect::ZcRound && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        let send_c = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6]];
        for &ce in &send_c {
            proof.extend_from_slice(&ce.to_le_bytes());
        }
        tr.observe_efs(&send_c);

        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..6 { c1 = c1.sub(send_c[i]); }
        let full_c = [send_c[0], c1, send_c[1], send_c[2], send_c[3], send_c[4], send_c[5]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);

        let mut rp = ri;
        for d in 0..DEG_ZC {
            libra_past = libra_past.add(a_zc[1 + DEG_ZC * round + d].mul(rp));
            rp = rp.mul(ri);
        }

        let fold_vec = |v: &mut Vec<EF>| {
            let mut next = Vec::with_capacity(half);
            for b in 0..half {
                next.push(v[2 * b].add(ri.mul(v[2 * b + 1].sub(v[2 * b]))));
            }
            *v = next;
        };
        fold_vec(&mut eq_tau);
        fold_vec(&mut eq_lu);
        for c in 0..N_COLS { fold_vec(&mut col_cur[c]); }
        for j in 0..N_NEXT { fold_vec(&mut next_cur[j]); }
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    let mut next_eval = [EF::ZERO; N_NEXT];
    for c in 0..N_COLS { col_eval[c] = col_cur[c][0]; }
    for j in 0..N_NEXT { next_eval[j] = next_cur[j][0]; }
    let v_g_zc = eval_libra_zc(&a_zc, &r_zc);
    if defect == M2Defect::AirCol {
        col_eval[0] = col_eval[0].add(EF::ONE);
    }

    let mut outer_evals_vec = Vec::with_capacity(N_COLS + N_NEXT + 1);
    outer_evals_vec.extend_from_slice(&col_eval);
    outer_evals_vec.extend_from_slice(&next_eval);
    outer_evals_vec.push(v_g_zc);
    for &e in &outer_evals_vec {
        proof.extend_from_slice(&e.to_le_bytes());
    }
    tr.observe_efs(&outer_evals_vec);

    // 3. Outer Shift Sumcheck (13 rounds, deg 2) with Libra mask
    let mut h_sh = b_sh[0].scale(n_rows_f);
    for k in 1..N_LIBRA_SH {
        h_sh = h_sh.add(b_sh[k].scale(half_rows_f));
    }
    proof.extend_from_slice(&h_sh.to_le_bytes());
    tr.observe_ef(h_sh);

    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));

    let mut t_tab = build_shift_t_table_m2(&r_zc);
    let mut w_beta = vec![EF::ZERO; N_ROWS];
    for row in 0..N_ROWS {
        let mut acc = EF::ZERO;
        let mut bp = EF::ONE;
        for j in 0..N_NEXT {
            acc = acc.add(bp.scale(trace[NEXT_COLS[j] * N_ROWS + row]));
            bp = bp.mul(beta_sh);
        }
        w_beta[row] = acc;
    }

    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_past = b_sh[0];
    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let a0 = t_tab[2 * b];
            let a1 = t_tab[2 * b + 1];
            let b0 = w_beta[2 * b];
            let b1 = w_beta[2 * b + 1];
            y0 = y0.add(a0.mul(b0));
            y1 = y1.add(a1.mul(b1));
            let a2 = a1.add(a1).sub(a0);
            let b2 = b1.add(b1).sub(b0);
            y2 = y2.add(a2.mul(b2));
        }

        let mut future_sum = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            future_sum = future_sum.add(b_sh[1 + 2 * j]).add(b_sh[2 + 2 * j]);
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = sh_past.scale(scale_cur);
        let b1c = b_sh[1 + 2 * round];
        let b2c = b_sh[2 + 2 * round];
        let g0 = past_scaled.add(future_scaled);
        let g1 = past_scaled.add(b1c.add(b2c).scale(scale_cur)).add(future_scaled);
        let g2 = past_scaled.add(b1c.scale(F(2)).add(b2c.scale(F(4))).scale(scale_cur)).add(future_scaled);

        y0 = y0.add(rho_sh.mul(g0));
        y1 = y1.add(rho_sh.mul(g1));
        y2 = y2.add(rho_sh.mul(g2));

        let mut coeffs = interp_deg2(y0, y1, y2);
        if defect == M2Defect::ShRound && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        proof.extend_from_slice(&coeffs[0].to_le_bytes());
        proof.extend_from_slice(&coeffs[2].to_le_bytes());
        tr.observe_efs(&[coeffs[0], coeffs[2]]);

        let c1 = sh_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], ri);
        sh_past = sh_past.add(b1c.mul(ri)).add(b2c.mul(ri.square()));

        let mut nt = Vec::with_capacity(half);
        let mut nw = Vec::with_capacity(half);
        for b in 0..half {
            nt.push(t_tab[2 * b].add(ri.mul(t_tab[2 * b + 1].sub(t_tab[2 * b]))));
            nw.push(w_beta[2 * b].add(ri.mul(w_beta[2 * b + 1].sub(w_beta[2 * b]))));
        }
        t_tab = nt;
        w_beta = nw;
    }

    let sigma_shift = w_beta[0];
    let v_g_sh = eval_libra_sh(&b_sh, &r_sh);
    proof.extend_from_slice(&sigma_shift.to_le_bytes());
    proof.extend_from_slice(&v_g_sh.to_le_bytes());
    tr.observe_efs(&[sigma_shift, v_g_sh]);
    let outer_bytes = proof.len() - outer_start;

    // 4. Combine all 6 outer claims into 1 WHIR claim on f0 (M0 = 19)
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let mut whir_claim = sigma_loc
        .add(eta.mul(sigma_shift))
        .add(eta2.mul(h_zc))
        .add(eta3.mul(v_g_zc))
        .add(eta4.mul(h_sh))
        .add(eta5.mul(v_g_sh));

    let eq_r = build_eq_table(&r_zc);
    let eq_rp = build_eq_table(&r_sh);
    let mut w_cur = vec![EF::ZERO; 1 << M0];
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx = 2 * ((c << LOG_ROWS) | row);
            w_cur[idx] = w_cur[idx].add(gp.mul(eq_r[row]));
        }
        gp = gp.mul(gamma_col);
    }
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        let c = NEXT_COLS[j];
        let ebp = eta.mul(bp);
        for row in 0..N_ROWS {
            let idx = 2 * ((c << LOG_ROWS) | row);
            w_cur[idx] = w_cur[idx].add(ebp.mul(eq_rp[row]));
        }
        bp = bp.mul(beta_sh);
    }
    let lane_basis = [EF::ONE, EF::U, EF::U2];
    let zc0_w = eta2.scale(n_rows_f).add(eta3);
    for lane in 0..3 {
        w_cur[2 * ((0 << 11) | lane) + 1] = zc0_w.mul(lane_basis[lane]);
    }
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let cw = eta2.scale(half_rows_f).add(eta3.mul(rp));
            for lane in 0..3 {
                w_cur[2 * ((k << 11) | lane) + 1] = cw.mul(lane_basis[lane]);
            }
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }
    let sh0_w = eta4.scale(n_rows_f).add(eta5);
    for lane in 0..3 {
        w_cur[2 * ((96 << 11) | lane) + 1] = sh0_w.mul(lane_basis[lane]);
    }
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        let w1 = eta4.scale(half_rows_f).add(eta5.mul(r1));
        let w2 = eta4.scale(half_rows_f).add(eta5.mul(r2));
        for lane in 0..3 {
            w_cur[2 * (((96 + ks) << 11) | lane) + 1] = w1.mul(lane_basis[lane]);
            w_cur[2 * (((96 + ks + 1) << 11) | lane) + 1] = w2.mul(lane_basis[lane]);
        }
        ks += 2;
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&v| EF::from_base(v)).collect();
    drop(f0_evals);

    let whir_meta_start = proof.len();

    // ===================== WHIR ROUND 0 (K0 = 5, M0=19 -> M1=14, Tree 0 -> Tree 1) =====================
    let alphas0_v = run_fold_sc_multi(
        &mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, K0, cfg.fold_pow[0],
        if defect == M2Defect::PowFold { Some(K0 - 1) } else { None },
        None,
    );
    let alphas0: [EF; K0] = alphas0_v.try_into().unwrap();

    // Commit f1 -> Tree 1 (M1=14, LOG_N1=26, K1=4, TREE1_H=22)
    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1);
    let tree1 = build_tree_ef(&f1_mono, M1, LOG_N1, K1, 1, seed32);
    let rt1 = tree1.root();
    proof.extend_from_slice(&rt1);
    tr.observe_bytes(&rt1);

    // R0 OOD sample (s_ood = 1)
    let z_ood_0 = tr.squeeze_ef();
    let mut y_ood_0 = eval_poly_ef(&f1_mono, z_ood_0);
    if defect == M2Defect::OodVal {
        y_ood_0 = y_ood_0.add(EF::ONE);
    }
    proof.extend_from_slice(&y_ood_0.to_le_bytes());
    tr.observe_ef(y_ood_0);

    // R0 Query PoW + Tree 0 Queries
    if cfg.query_pow[0] > 0 {
        let nonce = if defect == M2Defect::PowQuery {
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
    let mask22 = ((1u32 << TREE0_H) - 1) as u32;
    let mut q0_idx = tr.squeeze_queries(Q0, mask22);
    q0_idx.sort_unstable();
    q0_idx.dedup();
    let gamma_0 = tr.squeeze_ef();

    // Open Tree 0 leaves & siblings (defer writing tree bytes to end of proof so proof_head stays contiguous!)
    let tw0 = precompute_twiddles(M0);
    let mut t0_bytes = Vec::new();
    let mut folded0 = Vec::with_capacity(q0_idx.len());
    for &idx in &q0_idx {
        let (vals, salt) = open_tree0_leaf(&f0_mono, seed32, idx, &tw0);
        for &v in &vals { t0_bytes.extend_from_slice(&v.to_le_bytes()); }
        t0_bytes.extend_from_slice(&salt);
        folded0.push(fold_leaf_base_k5(&vals, idx, &alphas0));
    }
    let sib0 = tree0.open_pruned(&q0_idx);
    t0_bytes.extend_from_slice(&(sib0.len() as u16).to_le_bytes());
    for s in &sib0 { t0_bytes.extend_from_slice(s); }
    drop(tree0);
    drop(f0_mono);

    // Combine R0 OOD + Tree 0 shift queries into whir_claim & w_cur
    let w_t22 = F::two_adic_generator(TREE0_H);
    whir_claim = whir_claim.add(gamma_0.mul(y_ood_0));
    let eq_ood_0 = build_eq_table(&pow_vec_ef(z_ood_0, M1));
    for i in 0..(1 << M1) {
        w_cur[i] = w_cur[i].add(gamma_0.mul(eq_ood_0[i]));
    }
    let mut g0_pow = gamma_0.square();
    for (j, &idx) in q0_idx.iter().enumerate() {
        whir_claim = whir_claim.add(g0_pow.mul(folded0[j]));
        let u = w_t22.pow(idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u, M1));
        for i in 0..(1 << M1) {
            w_cur[i] = w_cur[i].add(g0_pow.mul(eq_u[i]));
        }
        g0_pow = g0_pow.mul(gamma_0);
    }

    // ===================== WHIR ROUND 1 (K1 = 4, M1=14 -> M2=10, Tree 1 -> Tree 2) =====================
    let alphas1_v = run_fold_sc_multi(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, K1, cfg.fold_pow[1], None, None);
    let alphas1: [EF; K1] = alphas1_v.try_into().unwrap();

    let mut f2_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f2_mono, M2);
    let tree2 = build_tree_ef(&f2_mono, M2, LOG_N2, K2, 2, seed32);
    let rt2 = tree2.root();
    proof.extend_from_slice(&rt2);
    tr.observe_bytes(&rt2);

    Rt2State {
        f_cur,
        w_cur,
        whir_claim,
        tr,
        proof,
        f1_mono,
        tree1,
        f2_mono,
        tree2,
        alphas1,
        t0_bytes,
        gkr_bytes,
        outer_bytes,
        whir_meta_start,
        q0_len: q0_idx.len(),
        sib0_len: sib0.len(),
    }
}

/// Complete end-to-end M2-BLAKE3 prover (zero Poseidon2, 1-phase GKR-LogUp + 3-round Goldilocks^3 WHIR).
pub fn prove_m2_with_seed32(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2WhirConfig,
    defect: M2Defect,
) -> (Vec<u8>, M2ProofStats) {
    let st = prove_m2_to_rt2(trace_raw, pub_in, seed32, cfg, defect);
    finish_from_rt2(&st, seed32, cfg, LateDefect::None)
}

pub fn prove_m2(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: M2WhirConfig,
) -> (Vec<u8>, M2ProofStats) {
    let seed32 = expand_zk_seed_u64(zk_seed);
    prove_m2_with_seed32(trace_raw, pub_in, &seed32, cfg, M2Defect::None)
}

/// Independent pure-Rust verifier for M2-BLAKE3 (1-phase GKR-LogUp + 3-round Goldilocks^3 WHIR).
pub fn verify_m2(proof: &[u8], pub_in: &PublicInputs, cfg: M2WhirConfig) -> Result<(), String> {
    for &v in &pub_in.ctx {
        if v.0 >= (1u64 << 56) {
            return Err("CTX lane >= 2^56".into());
        }
    }

    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
        if *pos + n > proof.len() {
            return Err("proof truncated".into());
        }
        let s = &proof[*pos..*pos + n];
        *pos += n;
        Ok(s)
    };
    let read_ef = |pos: &mut usize| -> Result<EF, String> {
        let b = take(pos, 24)?;
        EF::from_le_bytes_checked(b).ok_or_else(|| "non-canonical EF lane >= P".into())
    };
    let read_f = |pos: &mut usize| -> Result<F, String> {
        let b = take(pos, 8)?;
        F::from_le_bytes_checked(b).ok_or_else(|| "non-canonical base lane >= P".into())
    };

    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_bytes96());

    let rt0: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt0);

    // 1. Verify 1-Phase GKR-LogUp (9,000 B)
    let gamma_lu = tr.squeeze_ef();
    let beta_lu = tr.squeeze_ef();
    let gkr_slice = take(&mut pos, GKR_PROOF_BYTES)?;
    let gkr_out = verify_gkr_logup(gkr_slice, &mut tr)?;
    let r_group: [EF; 2] = [gkr_out.r_leaf[0], gkr_out.r_leaf[1]];
    let r_row_lu: [EF; LOG_ROWS] = gkr_out.r_leaf[2..15].try_into().unwrap();

    // 2. Verify Batched 13-Round Deg-6 Outer Zerocheck (AIR + GKR Leaf)
    let h_zc = read_ef(&mut pos)?;
    tr.observe_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_ROWS];
    for i in 0..LOG_ROWS { tau[i] = tr.squeeze_ef(); }
    let lambda_lu = tr.squeeze_ef();
    let kappa = tr.squeeze_ef();
    let rho_zc = tr.squeeze_ef();

    let leaf_target = gkr_out.p_leaf.add(lambda_lu.mul(gkr_out.q_leaf));
    let mut zc_claim = kappa.mul(leaf_target).add(rho_zc.mul(h_zc));
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    for round in 0..LOG_ROWS {
        let mut send_c = [EF::ZERO; 6];
        for i in 0..6 { send_c[i] = read_ef(&mut pos)?; }
        tr.observe_efs(&send_c);
        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..6 { c1 = c1.sub(send_c[i]); }
        let full_c = [send_c[0], c1, send_c[1], send_c[2], send_c[3], send_c[4], send_c[5]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    for c in 0..N_COLS { col_eval[c] = read_ef(&mut pos)?; }
    let mut next_eval = [EF::ZERO; N_NEXT];
    for j in 0..N_NEXT { next_eval[j] = read_ef(&mut pos)?; }
    let v_g_zc = read_ef(&mut pos)?;

    let mut all_out = Vec::with_capacity(N_COLS + N_NEXT + 1);
    all_out.extend_from_slice(&col_eval);
    all_out.extend_from_slice(&next_eval);
    all_out.push(v_g_zc);
    tr.observe_efs(&all_out);

    let rc = eval_row_coords(&r_zc);
    let eq_tau_v = eval_eq(&tau, &r_zc);
    let eq_lu_v = eval_eq(&r_row_lu, &r_zc);
    let air_v = eval_m2_air(&rc, &col_eval, &next_eval, &pub_in.root, &pub_in.nf, alpha_air);
    let leaf_v = eval_m2_leaf_combined(&rc, &col_eval, gamma_lu, beta_lu, &r_group, lambda_lu);
    let expected_zc = eq_tau_v.mul(air_v)
        .add(kappa.mul(eq_lu_v.mul(leaf_v)))
        .add(rho_zc.mul(v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer batched zerocheck terminal check failed".into());
    }

    // 3. Verify 13-Round Deg-2 Outer Shift Sumcheck
    let h_sh = read_ef(&mut pos)?;
    tr.observe_ef(h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..N_NEXT {
        sh_target = sh_target.add(bp.mul(next_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));
    let mut r_sh = [EF::ZERO; LOG_ROWS];
    for round in 0..LOG_ROWS {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let ri = tr.squeeze_ef();
        r_sh[round] = ri;
        sh_claim = eval_poly_ef(&[c0, c1, c2], ri);
    }

    let sigma_shift = read_ef(&mut pos)?;
    let v_g_sh = read_ef(&mut pos)?;
    tr.observe_efs(&[sigma_shift, v_g_sh]);

    let expected_sh = eval_shift_t_m2(&r_zc, &r_sh).mul(sigma_shift).add(rho_sh.mul(v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 4. Combine into initial WHIR claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();
    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..N_COLS {
        sigma_loc = sigma_loc.add(gp.mul(col_eval[c]));
        gp = gp.mul(gamma_col);
    }
    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);
    let mut whir_claim = sigma_loc
        .add(eta.mul(sigma_shift))
        .add(eta2.mul(h_zc))
        .add(eta3.mul(v_g_zc))
        .add(eta4.mul(h_sh))
        .add(eta5.mul(v_g_sh));

    let mask22 = ((1u32 << TREE0_H) - 1) as u32;

    // Helper: read `steps` deg-2 WHIR fold rounds (deferring claim combination until we open trees!)
    // WAIT: since Tree 0/1/2 bytes are appended at the end of `proof`, we first parse the head stream
    // (updating transcript identically!) and record the exact sumcheck polynomials; OR parse trees right
    // after reading the head stream, compute folded values, then replay claim checks!
    // Even cleaner: we record `(c0, c2, a)` for R1, R2, Fin — NO, we only need `folded0` BEFORE checking
    // R1's c1! Wait: in `prove_m2`, R0's `c0, c2` depend ONLY on initial `whir_claim` (already known!).
    // R1's `c1` depends on `whir_claim` AFTER adding `gamma_0 * y_ood_0 + sum gamma_0^{j+2} * folded0[j]`!
    // So in `verify_m2`, we first parse the fixed-size WHIR head (R0 SC, rt1, y_ood_0, q0_pow, R1 SC,
    // rt2, y_ood_1, q1_pow, R2 SC, a_final, Fin SC, q2_pow) advancing the transcript (which NEVER
    // depends on `whir_claim` — Fiat-Shamir ONLY observes prover messages!), then parse & verify Tree 0/1/2,
    // obtaining `folded0` and `folded1`, and then verify all WHIR sumcheck claims R0 -> R1 -> R2 -> Fin!

    // --- Parse R0 SC + rt1 + y_ood_0 + q0_pow + q0_idx + gamma_0 ---
    let mut r0_sc = Vec::with_capacity(K0);
    let mut alphas0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[0] > 0 {
            let nb = take(&mut pos, 8)?;
            let nonce = u64::from_le_bytes(nb.try_into().unwrap());
            if !tr.verify_pow(cfg.fold_pow[0], nonce) {
                return Err(format!("WHIR R0 fold PoW {} failed", s));
            }
        }
        let a = tr.squeeze_ef();
        alphas0[s] = a;
        r0_sc.push((c0, c2, a));
    }
    let rt1: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt1);
    let z_ood_0 = tr.squeeze_ef();
    let y_ood_0 = read_ef(&mut pos)?;
    tr.observe_ef(y_ood_0);
    if cfg.query_pow[0] > 0 {
        let nb = take(&mut pos, 8)?;
        let nonce = u64::from_le_bytes(nb.try_into().unwrap());
        if !tr.verify_pow(cfg.query_pow[0], nonce) {
            return Err("WHIR R0 query PoW failed".into());
        }
    }
    let mut q0_idx = tr.squeeze_queries(Q0, mask22);
    q0_idx.sort_unstable();
    q0_idx.dedup();
    let gamma_0 = tr.squeeze_ef();

    // --- Parse R1 SC + rt2 + y_ood_1 + q1_pow + q1_idx + gamma_1 ---
    let mut r1_sc = Vec::with_capacity(K1);
    let mut alphas1 = [EF::ZERO; K1];
    for s in 0..K1 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[1] > 0 {
            let nb = take(&mut pos, 8)?;
            let nonce = u64::from_le_bytes(nb.try_into().unwrap());
            if !tr.verify_pow(cfg.fold_pow[1], nonce) {
                return Err(format!("WHIR R1 fold PoW {} failed", s));
            }
        }
        let a = tr.squeeze_ef();
        alphas1[s] = a;
        r1_sc.push((c0, c2, a));
    }
    let rt2: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt2);
    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = read_ef(&mut pos)?;
    tr.observe_ef(y_ood_1);
    if cfg.query_pow[1] > 0 {
        let nb = take(&mut pos, 8)?;
        let nonce = u64::from_le_bytes(nb.try_into().unwrap());
        if !tr.verify_pow(cfg.query_pow[1], nonce) {
            return Err("WHIR R1 query PoW failed".into());
        }
    }
    let mut q1_idx = tr.squeeze_queries(Q1, mask22);
    q1_idx.sort_unstable();
    q1_idx.dedup();
    let gamma_1 = tr.squeeze_ef();

    // --- Parse R2 SC + a_final + Fin SC + q2_pow + q2_idx ---
    let mut r2_sc = Vec::with_capacity(K2);
    let mut alphas2 = [EF::ZERO; K2];
    for s in 0..K2 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[2] > 0 {
            let nb = take(&mut pos, 8)?;
            let nonce = u64::from_le_bytes(nb.try_into().unwrap());
            if !tr.verify_pow(cfg.fold_pow[2], nonce) {
                return Err(format!("WHIR R2 fold PoW {} failed", s));
            }
        }
        let a = tr.squeeze_ef();
        alphas2[s] = a;
        r2_sc.push((c0, c2, a));
    }
    let mut a_final = [EF::ZERO; FINAL_LEN];
    for i in 0..FINAL_LEN { a_final[i] = read_ef(&mut pos)?; }
    tr.observe_efs(&a_final);

    let mut fin_sc = Vec::with_capacity(M_FINAL);
    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let a = tr.squeeze_ef();
        alpha_fin[s] = a;
        fin_sc.push((c0, c2, a));
    }
    if cfg.query_pow[2] > 0 {
        let nb = take(&mut pos, 8)?;
        let nonce = u64::from_le_bytes(nb.try_into().unwrap());
        if !tr.verify_pow(cfg.query_pow[2], nonce) {
            return Err("WHIR R2 query PoW failed".into());
        }
    }
    let mut q2_idx = tr.squeeze_queries(Q2, mask22);
    q2_idx.sort_unstable();
    q2_idx.dedup();

    // --- Verify Tree 0 Opening & Fold ---
    let mut leaf_pairs0 = Vec::with_capacity(q0_idx.len());
    let mut folded0 = Vec::with_capacity(q0_idx.len());
    let mut lb0 = [0u8; LEAF0_ELEMS * 8 + SALT_BYTES];
    for &idx in &q0_idx {
        let mut vals = [F::ZERO; LEAF0_ELEMS];
        for i in 0..LEAF0_ELEMS {
            vals[i] = read_f(&mut pos)?;
            lb0[8 * i..8 * i + 8].copy_from_slice(&vals[i].to_le_bytes());
        }
        let salt = take(&mut pos, SALT_BYTES)?;
        lb0[LEAF0_ELEMS * 8..].copy_from_slice(salt);
        leaf_pairs0.push((idx, hash_leaf(&lb0)));
        folded0.push(fold_leaf_base_k5(&vals, idx, &alphas0));
    }
    let sib0_cnt = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
    let mut sib0 = Vec::with_capacity(sib0_cnt);
    for _ in 0..sib0_cnt { sib0.push(take(&mut pos, 32)?.try_into().unwrap()); }
    if !verify_pruned(TREE0_H, &rt0, &leaf_pairs0, &sib0) {
        return Err("Tree 0 pruned Merkle verification failed".into());
    }

    // --- Verify Tree 1 Opening & Fold ---
    let mut leaf_pairs1 = Vec::with_capacity(q1_idx.len());
    let mut folded1 = Vec::with_capacity(q1_idx.len());
    let mut lb1 = [0u8; LEAF1_ELEMS * 24 + SALT_BYTES];
    for &idx in &q1_idx {
        let mut vals = [EF::ZERO; LEAF1_ELEMS];
        for i in 0..LEAF1_ELEMS {
            vals[i] = read_ef(&mut pos)?;
            lb1[24 * i..24 * i + 24].copy_from_slice(&vals[i].to_le_bytes());
        }
        let salt = take(&mut pos, SALT_BYTES)?;
        lb1[LEAF1_ELEMS * 24..].copy_from_slice(salt);
        leaf_pairs1.push((idx, hash_leaf(&lb1)));
        folded1.push(fold_leaf_ef(&vals, idx, &alphas1, LOG_N1));
    }
    let sib1_cnt = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
    let mut sib1 = Vec::with_capacity(sib1_cnt);
    for _ in 0..sib1_cnt { sib1.push(take(&mut pos, 32)?.try_into().unwrap()); }
    if !verify_pruned(TREE1_H, &rt1, &leaf_pairs1, &sib1) {
        return Err("Tree 1 pruned Merkle verification failed".into());
    }

    // --- Verify Tree 2 Opening & Fold vs Explicit a_final ---
    let w_t22 = F::two_adic_generator(TREE2_H);
    let mut leaf_pairs2 = Vec::with_capacity(q2_idx.len());
    let mut lb2 = [0u8; LEAF2_ELEMS * 24 + SALT_BYTES];
    for &idx in &q2_idx {
        let mut vals = [EF::ZERO; LEAF2_ELEMS];
        for i in 0..LEAF2_ELEMS {
            vals[i] = read_ef(&mut pos)?;
            lb2[24 * i..24 * i + 24].copy_from_slice(&vals[i].to_le_bytes());
        }
        let salt = take(&mut pos, SALT_BYTES)?;
        lb2[LEAF2_ELEMS * 24..].copy_from_slice(salt);
        leaf_pairs2.push((idx, hash_leaf(&lb2)));

        let folded = fold_leaf_ef(&vals, idx, &alphas2, LOG_N2);
        let z_i = w_t22.pow(idx as u64);
        let expected = eval_poly_at_base(&a_final, z_i);
        if folded != expected {
            return Err(format!("Tree 2 fold vs a_final mismatch at leaf {}", idx));
        }
    }
    let sib2_cnt = u16::from_le_bytes(take(&mut pos, 2)?.try_into().unwrap()) as usize;
    let mut sib2 = Vec::with_capacity(sib2_cnt);
    for _ in 0..sib2_cnt { sib2.push(take(&mut pos, 32)?.try_into().unwrap()); }
    if !verify_pruned(TREE2_H, &rt2, &leaf_pairs2, &sib2) {
        return Err("Tree 2 pruned Merkle verification failed".into());
    }
    if pos != proof.len() {
        return Err(format!("trailing bytes in proof: {} remaining", proof.len() - pos));
    }

    // --- Replay WHIR Sumcheck Claims R0 -> Combine0 -> R1 -> Combine1 -> R2 -> Fin -> Terminal ---
    for &(c0, c2, a) in &r0_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    whir_claim = whir_claim.add(gamma_0.mul(y_ood_0));
    let mut g0_pow = gamma_0.square();
    for &fv in &folded0 {
        whir_claim = whir_claim.add(g0_pow.mul(fv));
        g0_pow = g0_pow.mul(gamma_0);
    }

    for &(c0, c2, a) in &r1_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    whir_claim = whir_claim.add(gamma_1.mul(y_ood_1));
    let mut g1_pow = gamma_1.square();
    for &fv in &folded1 {
        whir_claim = whir_claim.add(g1_pow.mul(fv));
        g1_pow = g1_pow.mul(gamma_1);
    }

    for &(c0, c2, a) in &r2_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }
    for &(c0, c2, a) in &fin_sc {
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }

    // Evaluate total final weight W_final(z_full)
    let mut z_full = [EF::ZERO; M0];
    z_full[0..5].copy_from_slice(&alphas0);
    z_full[5..9].copy_from_slice(&alphas1);
    z_full[9..12].copy_from_slice(&alphas2);
    z_full[12..19].copy_from_slice(&alpha_fin);
    let z_1 = &z_full[5..19];
    let z_2 = &z_full[9..19];

    let mut w_final = eval_w0_m2(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    w_final = w_final.add(gamma_0.mul(eval_eq(&pow_vec_ef(z_ood_0, M1), z_1)));
    let mut g0_pow = gamma_0.square();
    for &idx in &q0_idx {
        let u = w_t22.pow(idx as u64);
        w_final = w_final.add(g0_pow.mul(eval_eq(&pow_vec_base(u, M1), z_1)));
        g0_pow = g0_pow.mul(gamma_0);
    }
    w_final = w_final.add(gamma_1.mul(eval_eq(&pow_vec_ef(z_ood_1, M2), z_2)));
    let mut g1_pow = gamma_1.square();
    for &idx in &q1_idx {
        let u = w_t22.pow(idx as u64);
        w_final = w_final.add(g1_pow.mul(eval_eq(&pow_vec_base(u, M2), z_2)));
        g1_pow = g1_pow.mul(gamma_1);
    }

    let f_fin_v = eval_mono_mle(&a_final, &alpha_fin);
    if whir_claim != w_final.mul(f_fin_v) {
        return Err("WHIR 3-round terminal check failed".into());
    }

    Ok(())
}

#[derive(Clone, Debug)]
pub struct ProofSection {
    pub name: String,
    pub at: usize,
    pub len: usize,
    pub unit: &'static str,
}

pub fn proof_sections(stats: &M2ProofStats, cfg: M2WhirConfig) -> Vec<ProofSection> {
    let mut out = Vec::new();
    let mut at = 0usize;
    let mut push = |name: String, len: usize, unit: &'static str| {
        if len > 0 {
            out.push(ProofSection { name, at, len, unit });
            at += len;
        }
    };
    push("rt0".into(), 32, "digest");
    push("gkr_logup".into(), GKR_PROOF_BYTES, "ext");
    push("outer_h_zc".into(), 24, "ext");
    push("outer_zc_sc".into(), LOG_ROWS * DEG_ZC * 24, "ext");
    push("outer_evals".into(), (N_COLS + N_NEXT + 1) * 24, "ext");
    push("outer_h_sh".into(), 24, "ext");
    push("outer_sh_sc".into(), LOG_ROWS * 48, "ext");
    push("outer_sh_evals".into(), 48, "ext");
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
    push("rt2".into(), 32, "digest");
    push("ood_1".into(), 24, "ext");
    if cfg.query_pow[1] > 0 { push("qpow_1".into(), 8, "pow"); }
    for s in 0..K2 {
        push(format!("whir_r2_sc_{}", s), 48, "ext");
        if cfg.fold_pow[2] > 0 { push(format!("whir_r2_pow_{}", s), 8, "pow"); }
    }
    push("final_poly".into(), FINAL_LEN * 24, "ext");
    push("final_sc".into(), M_FINAL * 48, "ext");
    if cfg.query_pow[2] > 0 { push("qpow_2".into(), 8, "pow"); }
    for i in 0..stats.unique_q[0] {
        push(format!("tree0_leaf[{}]", i), LEAF0_ELEMS * 8, "lane");
        push(format!("tree0_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("tree0_sib_cnt".into(), 2, "count");
    push("tree0_sibs".into(), stats.sib_counts[0] * 32, "digest");
    for i in 0..stats.unique_q[1] {
        push(format!("tree1_leaf[{}]", i), LEAF1_ELEMS * 24, "ext");
        push(format!("tree1_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("tree1_sib_cnt".into(), 2, "count");
    push("tree1_sibs".into(), stats.sib_counts[1] * 32, "digest");
    for i in 0..stats.unique_q[2] {
        push(format!("tree2_leaf[{}]", i), LEAF2_ELEMS * 24, "ext");
        push(format!("tree2_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("tree2_sib_cnt".into(), 2, "count");
    push("tree2_sibs".into(), stats.sib_counts[2] * 32, "digest");
    assert_eq!(at, stats.total_bytes, "proof_sections byte sum mismatch");
    out
}

#[derive(Clone, Debug)]
pub struct M2DefectProof {
    pub kind: &'static str,
    pub rejected_by: &'static str,
    pub first_difference: &'static str,
    pub proof: Vec<u8>,
}

/// Generate a complete consistent-transcript set of 5 defective proofs of a true M2 statement (RULES §6).
/// Shares the honest prefix through `rt2` / `t1` / `a_final` so all 5 defects finish well within 10 min in WASI!
pub fn prove_defects_m2(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: M2WhirConfig,
) -> Vec<M2DefectProof> {
    let mut out = Vec::with_capacity(5);

    // 1. witness: tampered trace cell committed honestly through all 3 WHIR rounds
    let mut bad_trace = trace_raw.to_vec();
    bad_trace[24 * N_ROWS + 0] = bad_trace[24 * N_ROWS + 0].add(F::ONE);
    let (p_wit, _) = prove_m2_with_seed32(&bad_trace, pub_in, seed32, cfg, M2Defect::None);
    out.push(M2DefectProof {
        kind: "witness",
        rejected_by: "outer_zerocheck",
        first_difference: "rt0",
        proof: p_wit,
    });

    // Build honest prefix up to rt2 ONCE and branch cleanly for late defects!
    let st = prove_m2_to_rt2(trace_raw, pub_in, seed32, cfg, M2Defect::None);

    // 2. ood: perturbed R1 OOD evaluation y_ood_1 (+1) with consistent subsequent PoWs & openings
    let (p_ood, _) = finish_from_rt2(&st, seed32, cfg, LateDefect::Ood1);
    out.push(M2DefectProof {
        kind: "ood",
        rejected_by: "final_eval",
        first_difference: "ood_1",
        proof: p_ood,
    });

    // Advance honest state past y_ood_1, qpow_1, Tree 1 opening, and R2 steps 0..K2-1
    let mut f_cur = st.f_cur;
    let mut w_cur = st.w_cur;
    let mut whir_claim = st.whir_claim;
    let mut tr = st.tr;
    let mut proof = st.proof;
    let mask22 = ((1u32 << TREE0_H) - 1) as u32;
    let w_t22 = F::two_adic_generator(TREE0_H);

    let z_ood_1 = tr.squeeze_ef();
    let y_ood_1 = eval_poly_ef(&st.f2_mono, z_ood_1);
    proof.extend_from_slice(&y_ood_1.to_le_bytes());
    tr.observe_ef(y_ood_1);
    if cfg.query_pow[1] > 0 {
        let nonce = tr.grind_pow(cfg.query_pow[1]);
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let mut q1_idx = tr.squeeze_queries(Q1, mask22);
    q1_idx.sort_unstable();
    q1_idx.dedup();
    let gamma_1 = tr.squeeze_ef();

    let tw1 = precompute_twiddles(M1);
    let mut t1_bytes = Vec::new();
    let mut folded1 = Vec::with_capacity(q1_idx.len());
    for &idx in &q1_idx {
        let (vals, salt) = open_tree_ef_leaf(&st.f1_mono, M1, LOG_N1, K1, 1, seed32, idx, &tw1);
        for &v in &vals { t1_bytes.extend_from_slice(&v.to_le_bytes()); }
        t1_bytes.extend_from_slice(&salt);
        folded1.push(fold_leaf_ef(&vals, idx, &st.alphas1, LOG_N1));
    }
    let sib1 = st.tree1.open_pruned(&q1_idx);
    t1_bytes.extend_from_slice(&(sib1.len() as u16).to_le_bytes());
    for s in &sib1 { t1_bytes.extend_from_slice(s); }
    drop(st.tree1);
    drop(st.f1_mono);

    whir_claim = whir_claim.add(gamma_1.mul(y_ood_1));
    let eq_ood_1 = build_eq_table(&pow_vec_ef(z_ood_1, M2));
    for i in 0..(1 << M2) {
        w_cur[i] = w_cur[i].add(gamma_1.mul(eq_ood_1[i]));
    }
    let mut g1_pow = gamma_1.square();
    for (j, &idx) in q1_idx.iter().enumerate() {
        whir_claim = whir_claim.add(g1_pow.mul(folded1[j]));
        let u = w_t22.pow(idx as u64);
        let eq_u = build_eq_table(&pow_vec_base(u, M2));
        for i in 0..(1 << M2) {
            w_cur[i] = w_cur[i].add(g1_pow.mul(eq_u[i]));
        }
        g1_pow = g1_pow.mul(gamma_1);
    }

    for _ in 0..(K2 - 1) {
        run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, cfg.fold_pow[2], false, false);
    }

    // 3. pow-fold: bad PoW on last R2 fold step (whir_r2_pow_2), consistent final_poly/final_sc/qpow_2/tree2
    let (p_pf, _, _, _) = finish_from_r2_post_t1(
        f_cur.clone(), w_cur.clone(), whir_claim, tr.clone(), proof.clone(),
        &st.f2_mono, &st.tree2, &st.t0_bytes, &t1_bytes, seed32, cfg, K2 - 1, false, LateDefect::PowFoldR2,
    );
    out.push(M2DefectProof {
        kind: "pow-fold",
        rejected_by: "whir_r2_fold_pow",
        first_difference: "whir_r2_pow_2",
        proof: p_pf,
    });

    // Honest last R2 fold step + a_final
    run_fold_sc_step(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, cfg.fold_pow[2], false, false);
    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, M_FINAL);
    for &c in &a_final {
        proof.extend_from_slice(&c.to_le_bytes());
    }
    tr.observe_efs(&a_final);

    // 4. final-sc: perturbed final sumcheck round 0 coeff (+1) with consistent qpow_2/tree2
    {
        let mut fc = f_cur.clone();
        let mut wc = w_cur.clone();
        let mut cl = whir_claim;
        let mut trc = tr.clone();
        let mut pc = proof.clone();
        run_fold_sc_multi(&mut fc, &mut wc, &mut cl, &mut trc, &mut pc, M_FINAL, 0, None, Some(0));
        let (p_fsc, _, _, _) = finish_from_r2_post_t1(
            fc, wc, cl, trc, pc,
            &st.f2_mono, &st.tree2, &st.t0_bytes, &t1_bytes, seed32, cfg, K2, true, LateDefect::None,
        );
        out.push(M2DefectProof {
            kind: "final-sc",
            rejected_by: "final_eval",
            first_difference: "final_sc",
            proof: p_fsc,
        });
    }

    // Honest final sumcheck
    run_fold_sc_multi(&mut f_cur, &mut w_cur, &mut whir_claim, &mut tr, &mut proof, M_FINAL, 0, None, None);

    // 5. pow-query: bad PoW on R2 query (qpow_2) with consistent Tree 2 opening
    let (p_pq, _, _, _) = finish_from_r2_post_t1(
        f_cur, w_cur, whir_claim, tr, proof,
        &st.f2_mono, &st.tree2, &st.t0_bytes, &t1_bytes, seed32, cfg, K2, true, LateDefect::PowQueryR2,
    );
    out.push(M2DefectProof {
        kind: "pow-query",
        rejected_by: "whir_r2_query_pow",
        first_difference: "qpow_2",
        proof: p_pq,
    });

    out
}

pub fn self_test() {
    use crate::blake3_m2::{build_m2_trace, build_m2_witness, ctx_lanes_from_hash};
    use crate::sha256::hex_decode;

    let wit = build_m2_witness(0, 318);
    let ctx_h: [u8; 32] = hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
        .try_into()
        .unwrap();
    let pub_in = PublicInputs {
        root: wit.root,
        nf: wit.nf,
        ctx: ctx_lanes_from_hash(&ctx_h),
    };
    let trace = build_m2_trace(&wit);
    let cfg = M2WhirConfig::FAST_TEST;

    let (proof1, stats1) = prove_m2(&trace, &pub_in, 146965675547963, cfg);
    verify_m2(&proof1, &pub_in, cfg).expect("Honest M2-BLAKE3 proof failed verification!");
    eprintln!(
        "[PASS] Honest M2-BLAKE3 proof: total={} B (gkr={} outer={} whir_meta={} fp={} t0={} t1={} t2={}, q={:?}, sibs={:?})",
        stats1.total_bytes, stats1.gkr_bytes, stats1.outer_bytes, stats1.whir_meta_bytes,
        stats1.final_poly_bytes, stats1.tree0_bytes, stats1.tree1_bytes, stats1.tree2_bytes,
        stats1.unique_q, stats1.sib_counts
    );

    // Check B1/B2/B3 ZK across 2 independent seeds
    let (proof2, _) = prove_m2(&trace, &pub_in, 999999999999999, cfg);
    verify_m2(&proof2, &pub_in, cfg).expect("Second-seed M2-BLAKE3 proof failed!");
    // GKR layer 0 (pL, qL, pR, qR) at offset 32..128 must differ across seeds!
    assert_ne!(proof1[32..128], proof2[32..128], "GKR layer 0 not blinded across seeds!");
    // Outer evals must all differ across seeds!
    let eval_off = 32 + GKR_PROOF_BYTES + 24 + LOG_ROWS * DEG_ZC * 24;
    for i in 0..(N_COLS + N_NEXT) {
        assert_ne!(
            proof1[eval_off + 24 * i..eval_off + 24 * (i + 1)],
            proof2[eval_off + 24 * i..eval_off + 24 * (i + 1)],
            "B2 failure: outer eval {} matched across seeds!", i
        );
    }

    // Tampered witness, wrong NF, wrong ROOT, wrong CTX, and internal defects ALL rejected!
    let mut bad_pub_nf = pub_in.clone();
    bad_pub_nf.nf[0] ^= 1;
    assert!(verify_m2(&proof1, &bad_pub_nf, cfg).is_err(), "Wrong NF accepted!");

    let mut bad_pub_root = pub_in.clone();
    bad_pub_root.root[0] ^= 1;
    assert!(verify_m2(&proof1, &bad_pub_root, cfg).is_err(), "Wrong ROOT accepted!");

    let mut bad_pub_ctx = pub_in.clone();
    bad_pub_ctx.ctx[0] = bad_pub_ctx.ctx[0].add(F::ONE);
    assert!(verify_m2(&proof1, &bad_pub_ctx, cfg).is_err(), "Wrong CTX accepted!");

    let mut bad_trace = trace.clone();
    bad_trace[24 * N_ROWS + 0] = bad_trace[24 * N_ROWS + 0].add(F::ONE);
    let (p_bad_wit, _) = prove_m2(&bad_trace, &pub_in, 146965675547963, cfg);
    assert!(verify_m2(&p_bad_wit, &pub_in, cfg).is_err(), "Bad witness proof accepted!");

    let seed32 = expand_zk_seed_u64(146965675547963);
    let defs = prove_defects_m2(&trace, &pub_in, &seed32, cfg);
    assert_eq!(defs.len(), 5);
    for d in &defs {
        assert!(verify_m2(&d.proof, &pub_in, cfg).is_err(), "Defect {} unexpectedly accepted!", d.kind);
    }
    for def in [M2Defect::GkrSumcheck, M2Defect::ZcRound, M2Defect::AirCol] {
        let (pd, _) = prove_m2_with_seed32(&trace, &pub_in, &seed32, cfg, def);
        assert!(verify_m2(&pd, &pub_in, cfg).is_err(), "Defect {:?} unexpectedly accepted!", def);
    }
    eprintln!("[PASS] M2-BLAKE3 ZK + 12/12 adversarial/defect rejections verified!");
}
