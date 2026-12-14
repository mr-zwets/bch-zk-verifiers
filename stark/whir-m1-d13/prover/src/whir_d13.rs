#![allow(dead_code)]
//! Full-ZK 1-Round Stacked-MLE WHIR + Degree-8 Multilinear Zerocheck Prover & Independent Verifier
//! for Compressed M1 (`whir-m1-d13`: `D13-d7-3ph`, M0 = 13, LB0 = 12, K0 = 6, Q0 = 18, M_FINAL = 7).
//!
//! Zero-Knowledge & Soundness properties:
//! - B1: Witness/randomizer selector X_0 is at bit 0 (LSB), folded at WHIR R0 step 0.
//!   All 72 Libra EFs (57 ZC + 15 SH) occupy 3 base positions in 72 of the 128 R0 fold blocks,
//!   leaving >= 29 untouched uniform random base elements per a_final[0..128] coefficient.
//! - B2: Phase 3 ((x_5, x_6) = (1, 1), rows 96..127) holds 32 uniform random Goldilocks rows across
//!   all 32 columns, gated out by phase selectors sel0/sel1/sel2 in Zerocheck, and mapped by
//!   (k, 3) -> ((k+1)%32, 3) in Shift Sumcheck so col_eval and next_eval are independently blinded.
//! - B3: 4,096 - 216 = 3,880 untouched base randomizers on X_0 = 1 mask WHIR R0 & Final sumchecks;
//!   every Tree 0 leaf carries a 128-bit (16 B) deterministic salt; hiding_budget_ok passes cleanly.
//! - M1/M3/m3: Exact bias-free rejection sampling, domain-separated SHA-256 transcript binding all
//!   parameters, canonical < P checks on every lane, and CTX_k < 2^56 enforcement.

use crate::fft::{bitrev, eval_coset_base, evals_to_monomials_base, precompute_twiddles};
use crate::field::{EF, F, INV_2, P};
use crate::m1_compact::{
    build_shift_t_table, ef_pow, eval_air_compact, eval_shift_t, rc_phase_table, sbox7_ef, shift_row,
    PublicInputs, LOG_ROWS, N_COLS, N_NEXT, N_ROWS, NEXT_COLS,
};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::poseidon2::{me_entry, IV_NF, MATRIX_DIAG_8, RC_INIT};
use crate::sha256::{sha256, Transcript};

pub const M0: usize = 13;
pub const LB0: usize = 12;
pub const LOG_N0: usize = M0 + LB0; // 25
pub const K0: usize = 6;
pub const LEAF0_ELEMS: usize = 1 << K0; // 64
pub const TREE0_H: usize = LOG_N0 - K0; // 19
pub const M_FINAL: usize = M0 - K0;     // 7
pub const FINAL_LEN: usize = 1 << M_FINAL; // 128
pub const Q0: usize = 18;
pub const SALT_BYTES: usize = 16;
pub const ZK_FLAGS: u8 = 0x03; // bit0=phase3_row_blind, bit1=r0_folded_selector_and_spread_libra

pub const DEG_ZC: usize = 8;
pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 57 EFs
pub const N_LIBRA_SH: usize = 1 + LOG_ROWS * 2;      // 15 EFs

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WhirConfig {
    pub lb0: usize,
    pub q0: usize,
    pub fold_pow: u32,
    pub query_pow: u32,
}

impl WhirConfig {
    /// Production 131.21-bit std / 129.94-bit conservative (union sum > 129 bits in both!):
    /// LB0 = 12, Q0 = 18, fold_pow = 25 (x6), query_pow = 25 (x1).
    pub const PROD_128: Self = Self { lb0: LB0, q0: Q0, fold_pow: 25, query_pow: 25 };
    /// Fast self-test config (same LB0=12, Q0=18 geometry, low PoW for instant tests).
    pub const FAST_TEST: Self = Self { lb0: LB0, q0: Q0, fold_pow: 8, query_pow: 8 };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { lb0: LB0, q0: Q0, fold_pow: bits, query_pow: bits }
    }

    pub fn log_n0(&self) -> usize { M0 + self.lb0 }
    pub fn tree0_h(&self) -> usize { self.log_n0() - K0 }

    pub fn domain_header(&self) -> [u8; 24] {
        let mut h = [0u8; 24];
        h[0..14].copy_from_slice(b"whir-m1-d13-v1");
        h[14] = M0 as u8;
        h[15] = self.lb0 as u8;
        h[16] = K0 as u8;
        h[17] = self.q0 as u8;
        h[18] = M_FINAL as u8;
        h[19] = SALT_BYTES as u8;
        h[20] = ZK_FLAGS;
        h[21] = self.fold_pow as u8;
        h[22] = self.query_pow as u8;
        h[23] = DEG_ZC as u8;
        h
    }
}

pub fn expand_zk_seed_u64(zk_seed: u64) -> [u8; 32] {
    let mut buf = [0u8; 24];
    buf[0..16].copy_from_slice(b"whir-m1-d13-seed");
    buf[16..24].copy_from_slice(&zk_seed.to_le_bytes());
    sha256(&buf)
}

fn leaf_salt(seed32: &[u8; 32], leaf_idx: usize) -> [u8; SALT_BYTES] {
    let mut buf = [0u8; 45];
    buf[0..32].copy_from_slice(seed32);
    buf[32] = 0;
    buf[33..41].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[41..45].copy_from_slice(b"SALT");
    let h = sha256(&buf);
    let mut salt = [0u8; SALT_BYTES];
    salt.copy_from_slice(&h[0..SALT_BYTES]);
    salt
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
        let one_m = EF::ONE.sub(rb);
        let half = 1 << b;
        for i in (0..half).rev() {
            let v = out[i];
            out[i] = v.mul(one_m);
            out[i + half] = v.mul(rb);
        }
    }
    out
}

pub fn eval_eq(a: &[EF], b: &[EF]) -> EF {
    assert_eq!(a.len(), b.len());
    let mut acc = EF::ONE;
    for i in 0..a.len() {
        let term = a[i].mul(b[i]).add(EF::ONE.sub(a[i]).mul(EF::ONE.sub(b[i])));
        acc = acc.mul(term);
    }
    acc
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

/// Interpolate degree-8 polynomial from evaluations y[0..9] at T = 0,1,...,8 into monomial coeffs c[0..9].
fn interp_deg8(y: &[EF; 9]) -> [EF; 9] {
    let mut diff = *y;
    let mut newton = [EF::ZERO; 9];
    newton[0] = diff[0];
    let mut fact = 1u64;
    let mut inv_fact = [F::ONE; 9];
    for k in 1..9 {
        fact *= k as u64;
        inv_fact[k] = F(fact).inv();
    }
    for k in 1..9 {
        for i in (k..9).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    let mut c = [EF::ZERO; 9];
    let mut basis = [F::ZERO; 9];
    basis[0] = F::ONE;
    for k in 0..9 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 8 {
            let fk = F(k as u64);
            let mut next = [F::ZERO; 9];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

#[inline(always)]
fn interp_deg2(y0: EF, y1: EF, y2: EF) -> [EF; 3] {
    let c0 = y0;
    let c2 = y0.sub(y1.add(y1)).add(y2).scale(F(INV_2));
    let c1 = y1.sub(c0).sub(c2);
    [c0, c1, c2]
}

/// Fold a 64-element base-field leaf (K0 = 6) at `leaf_idx` with `alphas[0..6]` -> 1 EF.
pub fn fold_leaf_base_k6(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0], log_n0: usize) -> EF {
    let w_n0_inv = F::two_adic_generator(log_n0).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);

    // Step 0: base -> EF (32 pairs)
    let w6_inv = F::two_adic_generator(K0).inv();
    let half_alpha0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = [EF::ZERO; LEAF0_ELEMS / 2];
    for m in 0..(LEAF0_ELEMS / 2) {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w6_inv.pow(bitrev(m, K0 - 1) as u64);
        cur[m] = half_alpha0.scale(diff.mul(rot)).add_base(sum_h);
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

/// Evaluate analytic weight `w0(z)` at `z in F_{p^3}^{13}`.
pub fn eval_w0_compact(
    z: &[EF; M0],
    r_zc: &[EF; LOG_ROWS],
    r_sh: &[EF; LOG_ROWS],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let z_row: [EF; LOG_ROWS] = z[1..8].try_into().unwrap();
    let one_m_z0 = EF::ONE.sub(z[0]);

    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..5 {
        let zb = z[8 + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    let b1 = beta_sh;
    let b2 = b1.square();
    let b4 = b2.square();
    let b8 = b4.square();
    let p01 = EF::ONE.sub(z[8]).add(b1.mul(z[8]))
        .mul(EF::ONE.sub(z[9]).add(b2.mul(z[9])));
    let p2 = EF::ONE.sub(z[10]).add(b4.mul(z[10]));
    let lo8 = EF::ONE.sub(z[11]).mul(EF::ONE.sub(z[12])).mul(p01).mul(p2);
    let hi4 = b8.mul(EF::ONE.sub(z[10])).mul(z[11]).mul(z[12]).mul(p01);
    let col_w_beta = lo8.add(hi4);

    let eq_r_z = eval_eq(r_zc, &z_row);
    let eq_rp_z = eval_eq(r_sh, &z_row);
    let wit_part = one_m_z0.mul(
        eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))),
    );

    let mid_zero = EF::ONE.sub(z[3]).mul(EF::ONE.sub(z[4])).mul(EF::ONE.sub(z[5]));
    let lane_w = EF::ONE.sub(z[1]).mul(EF::ONE.sub(z[2]))
        .add(EF::U.mul(z[1]).mul(EF::ONE.sub(z[2])))
        .add(EF::U2.mul(EF::ONE.sub(z[1])).mul(z[2]));
    let eq6 = build_eq_table(&z[6..12]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    let mut zc_acc = eq6[0].mul(eta2.scale(F(128)).add(eta3));
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let coeff = eta2.scale(F(64)).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq6[k].mul(coeff));
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }

    let mut sh_acc = eq6[0].mul(eta4.scale(F(128)).add(eta5));
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq6[ks].mul(eta4.scale(F(64)).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq6[ks + 1].mul(eta4.scale(F(64)).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = z[0]
        .mul(mid_zero)
        .mul(lane_w)
        .mul(EF::ONE.sub(z[12]).mul(zc_acc).add(z[12].mul(sh_acc)));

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

fn build_tree0(f0_mono: &[F], seed32: &[u8; 32], cfg: WhirConfig) -> MerkleTree {
    let n_cosets = 1usize << cfg.lb0;
    let coset_len = 1usize << M0;
    let q_per_coset = 1usize << (M0 - K0); // 128
    let tw = precompute_twiddles(M0);
    let w_n0 = F::two_adic_generator(cfg.log_n0());
    let tree0_h = cfg.tree0_h();

    let mut leaf_hashes = vec![[0u8; 32]; 1 << tree0_h];

    let process_range = |start: usize, end: usize| -> Vec<(usize, Vec<[u8; 32]>)> {
        let mut buf = vec![F::ZERO; coset_len];
        let mut local = Vec::with_capacity(end - start);
        let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8 + SALT_BYTES];
        let mut shift = w_n0.pow(start as u64);
        for k in start..end {
            eval_coset_base(f0_mono, M0, shift, &tw, &mut buf);
            let mut hashes_k = vec![[0u8; 32]; q_per_coset];
            for q in 0..q_per_coset {
                let leaf_idx = (q << cfg.lb0) | k;
                for pos in 0..LEAF0_ELEMS {
                    let j = bitrev(pos, K0);
                    let v = buf[q + (j << (M0 - K0))];
                    leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                }
                let salt = leaf_salt(seed32, leaf_idx);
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
        let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
        let cosets_per_thread = (n_cosets + n_threads - 1) / n_threads;
        std::thread::scope(|s| {
            let mut handles = Vec::new();
            for t in 0..n_threads {
                let start = t * cosets_per_thread;
                let end = (start + cosets_per_thread).min(n_cosets);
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
                leaf_hashes[(q << cfg.lb0) | k] = hashes_k[q];
            }
        }
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree0_leaf(
    f0_mono: &[F],
    seed32: &[u8; 32],
    leaf_idx: usize,
    tw: &[F],
    cfg: WhirConfig,
) -> ([F; LEAF0_ELEMS], [u8; SALT_BYTES]) {
    let k = leaf_idx & ((1 << cfg.lb0) - 1);
    let q = leaf_idx >> cfg.lb0;
    let w_n0 = F::two_adic_generator(cfg.log_n0());
    let shift = w_n0.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0];
    eval_coset_base(f0_mono, M0, shift, tw, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0);
        vals[pos] = buf[q + (j << (M0 - K0))];
    }
    (vals, leaf_salt(seed32, leaf_idx))
}

#[derive(Clone, Debug)]
pub struct ProofStats {
    pub total_bytes: usize,
    pub unique_q0: usize,
    pub sib0_count: usize,
    pub outer_bytes: usize,
    pub whir_meta_bytes: usize,
    pub final_poly_bytes: usize,
    pub tree0_bytes: usize,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum DefectKind {
    None,
    PowFold,
    PowQuery,
    Air,
    Zc,
    Sh,
}

pub struct Tree0Data {
    trace: Vec<F>,
    f0_evals: Vec<F>,
    f0_mono: Vec<F>,
    a_zc: [EF; N_LIBRA_ZC],
    b_sh: [EF; N_LIBRA_SH],
    tree0: MerkleTree,
}

impl Tree0Data {
    pub fn build(trace_raw: &[F], seed32: &[u8; 32], cfg: WhirConfig) -> Self {
        assert_eq!(trace_raw.len(), N_COLS * N_ROWS);

        let mut trace = trace_raw.to_vec();
        let mut p3_rand = vec![F::ZERO; N_COLS * 32];
        fill_randomizer(seed32, b"ROW3", &mut p3_rand);
        for col in 0..N_COLS {
            for s in 0..32 {
                trace[col * N_ROWS + 96 + s] = p3_rand[col * 32 + s];
            }
        }

        let mut mask_rand = vec![F::ZERO; 1 << (M0 - 1)];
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

        let mut a_zc = [EF::ZERO; N_LIBRA_ZC];
        for k in 0..N_LIBRA_ZC {
            a_zc[k] = EF([
                mask_rand[(k << 5) | 0],
                mask_rand[(k << 5) | 1],
                mask_rand[(k << 5) | 2],
            ]);
        }
        let mut b_sh = [EF::ZERO; N_LIBRA_SH];
        for k in 0..N_LIBRA_SH {
            b_sh[k] = EF([
                mask_rand[((64 + k) << 5) | 0],
                mask_rand[((64 + k) << 5) | 1],
                mask_rand[((64 + k) << 5) | 2],
            ]);
        }

        let mut f0_mono = f0_evals.clone();
        evals_to_monomials_base(&mut f0_mono, M0);
        let tree0 = build_tree0(&f0_mono, seed32, cfg);

        Self { trace, f0_evals, f0_mono, a_zc, b_sh, tree0 }
    }
}

fn prove_d13_from_tree0(
    t0: &Tree0Data,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
    defect: DefectKind,
    cached_r0_nonces: Option<&[u64; K0]>,
) -> (Vec<u8>, ProofStats, [u64; K0]) {
    let rt0 = t0.tree0.root();
    let mut proof = Vec::with_capacity(26_000);
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_base_slice(&pub_in.to_lanes());

    proof.extend_from_slice(&rt0);
    tr.observe_bytes(&rt0);

    // 1. Outer Zerocheck (7 rounds, degree 8) with Libra mask
    let mut h_zc = t0.a_zc[0].scale(F(128));
    for k in 1..N_LIBRA_ZC {
        h_zc = h_zc.add(t0.a_zc[k].scale(F(64)));
    }
    proof.extend_from_slice(&h_zc.to_le_bytes());
    tr.observe_ef(h_zc);

    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; 5];
    for i in 0..5 {
        tau[i] = tr.squeeze_ef();
    }
    let rho_zc = tr.squeeze_ef();

    let eq_tau5 = build_eq_table(&tau);
    let mut eq_tau: Vec<EF> = (0..N_ROWS).map(|row| eq_tau5[row & 31]).collect();
    let mut sel0_cur: Vec<EF> = (0..N_ROWS).map(|r| if (r >> 5) == 0 { EF::ONE } else { EF::ZERO }).collect();
    let mut sel1_cur: Vec<EF> = (0..N_ROWS).map(|r| if (r >> 5) == 1 { EF::ONE } else { EF::ZERO }).collect();
    let mut sel2_cur: Vec<EF> = (0..N_ROWS).map(|r| if (r >> 5) == 2 { EF::ONE } else { EF::ZERO }).collect();
    let mut slot0_cur: Vec<EF> = (0..N_ROWS).map(|r| if (r & 31) == 0 { EF::ONE } else { EF::ZERO }).collect();
    let mut slot1_cur: Vec<EF> = (0..N_ROWS).map(|r| if (r & 31) == 1 { EF::ONE } else { EF::ZERO }).collect();
    let mut col_cur: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..N_ROWS).map(|r| EF::from_base(t0.trace[c * N_ROWS + r])).collect())
        .collect();
    let mut next_cur: Vec<Vec<EF>> = (0..N_NEXT)
        .map(|j| {
            let c = NEXT_COLS[j];
            (0..N_ROWS).map(|r| EF::from_base(t0.trace[c * N_ROWS + shift_row(r)])).collect()
        })
        .collect();

    let rct = rc_phase_table();
    let a32 = ef_pow(alpha_air, 32);
    let a28 = ef_pow(alpha_air, 28);
    let t_vals = [F(0), F(1), F(2), F(3), F(4), F(5), F(6), F(7), F(8)];

    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_claim = rho_zc.mul(h_zc);
    let mut libra_past = t0.a_zc[0];

    for round in 0..LOG_ROWS {
        let half = 1usize << (LOG_ROWS - 1 - round);
        let mut evals9 = [EF::ZERO; 9];

        let mut future_sum = EF::ZERO;
        for j in (round + 1)..LOG_ROWS {
            for d in 0..DEG_ZC {
                future_sum = future_sum.add(t0.a_zc[1 + DEG_ZC * j + d]);
            }
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = libra_past.scale(scale_cur);

        for (ti, &tv) in t_vals.iter().enumerate() {
            let mut sum = EF::ZERO;
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let lerp = |arr: &[EF]| -> EF { arr[i0].add(arr[i1].sub(arr[i0]).scale(tv)) };

                let eq_v = lerp(&eq_tau);
                let s0 = lerp(&sel0_cur);
                let s1 = lerp(&sel1_cur);
                let s2 = lerp(&sel2_cur);
                let is0 = lerp(&slot0_cur);
                let is1 = lerp(&slot1_cur);
                let not0 = EF::ONE.sub(is0);

                let mut cv = [EF::ZERO; N_COLS];
                for c in 0..N_COLS {
                    cv[c] = lerp(&col_cur[c]);
                }
                let mut nv = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT {
                    nv[j] = lerp(&next_cur[j]);
                }

                let mut y = [EF::ZERO; N_COLS];
                for c in 0..N_COLS {
                    let rc = s0.scale(rct[0][c]).add(s1.scale(rct[1][c])).add(s2.scale(rct[2][c]));
                    y[c] = sbox7_ef(cv[c].add(rc));
                }
                let mut y_p0 = [EF::ZERO; 8];
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 {
                        m = m.add(cv[i].scale(me_entry(j, i)));
                    }
                    y_p0[j] = sbox7_ef(m.add_base(F(RC_INIT[0][j])));
                }

                // Phase 0 (49 constraints)
                let mut p0_acc = EF::ZERO;
                let mut p0 = |v: EF| { p0_acc = p0_acc.mul(alpha_air).add(v); };
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y_p0[i].scale(me_entry(j, i))); }
                    p0(cv[8 + j].sub(m));
                }
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[8 + i].scale(me_entry(j, i))); }
                    p0(cv[16 + j].sub(m));
                }
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[16 + i].scale(me_entry(j, i))); }
                    p0(nv[j].sub(m));
                }
                let bit = cv[28];
                let g0 = not0.mul(EF::ONE.sub(bit));
                let g1 = not0.mul(bit);
                for j in 0..4 { p0(g0.mul(cv[j].sub(cv[24 + j]))); }
                for j in 0..4 { p0(g1.mul(cv[4 + j].sub(cv[24 + j]))); }
                p0(bit.mul(bit.sub(EF::ONE)));
                p0(is0.add(is1).mul(bit));
                for k in 0..4 { p0(is0.mul(cv[4 + k].sub(EF::from_base(IV_NF[k])))); }
                for j in 0..4 { p0(is0.mul(cv[24 + j].sub(EF::from_base(pub_in.root[j])))); }
                for j in 0..4 { p0(is1.mul(cv[24 + j].sub(EF::from_base(pub_in.nf[j])))); }
                p0(cv[29]);
                p0(cv[30]);
                p0(cv[31]);

                // Phase 1 (32 constraints)
                let mut p1_acc = EF::ZERO;
                let mut p1 = |v: EF| { p1_acc = p1_acc.mul(alpha_air).add(v); };
                let mut st = [EF::ZERO; 8];
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[i].scale(me_entry(j, i))); }
                    st[j] = m;
                }
                for r_idx in 0..22 {
                    p1(cv[8 + r_idx].sub(st[0]));
                    st[0] = y[8 + r_idx];
                    let mut st_sum = EF::ZERO;
                    for i in 0..8 { st_sum = st_sum.add(st[i]); }
                    for j in 0..8 {
                        st[j] = st[j].scale(F(MATRIX_DIAG_8[j])).add(st_sum);
                    }
                }
                for j in 0..8 { p1(nv[j].sub(st[j])); }
                p1(cv[30]);
                p1(cv[31]);

                // Phase 2 (28 constraints)
                let mut p2_acc = EF::ZERO;
                let mut p2 = |v: EF| { p2_acc = p2_acc.mul(alpha_air).add(v); };
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[i].scale(me_entry(j, i))); }
                    p2(cv[8 + j].sub(m));
                }
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[8 + i].scale(me_entry(j, i))); }
                    p2(cv[16 + j].sub(m));
                }
                for j in 0..8 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[16 + i].scale(me_entry(j, i))); }
                    p2(cv[24 + j].sub(m));
                }
                for j in 0..4 {
                    let mut m = EF::ZERO;
                    for i in 0..8 { m = m.add(y[24 + i].scale(me_entry(j, i))); }
                    p2(nv[8 + j].sub(m));
                }

                let air_v = s0.mul(p0_acc).mul(a32).add(s1.mul(p1_acc)).mul(a28).add(s2.mul(p2_acc));
                sum = sum.add(eq_v.mul(air_v));
            }

            let mut cur_t = EF::ZERO;
            let mut tp = tv;
            for d in 0..DEG_ZC {
                cur_t = cur_t.add(t0.a_zc[1 + DEG_ZC * round + d].scale(tp));
                tp = tp.mul(tv);
            }
            let g_sum = past_scaled.add(cur_t.scale(scale_cur)).add(future_scaled);
            evals9[ti] = sum.add(rho_zc.mul(g_sum));
        }

        let mut coeffs = interp_deg8(&evals9);
        if defect == DefectKind::Zc && round == 0 {
            coeffs[0] = coeffs[0].add(EF::ONE);
        }
        let send_c = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8]];
        for &ce in &send_c {
            proof.extend_from_slice(&ce.to_le_bytes());
        }
        tr.observe_efs(&send_c);

        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..8 { c1 = c1.sub(send_c[i]); }
        let full_c = [send_c[0], c1, send_c[1], send_c[2], send_c[3], send_c[4], send_c[5], send_c[6], send_c[7]];
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&full_c, ri);

        let mut rp = ri;
        for d in 0..DEG_ZC {
            libra_past = libra_past.add(t0.a_zc[1 + DEG_ZC * round + d].mul(rp));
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
        fold_vec(&mut sel0_cur);
        fold_vec(&mut sel1_cur);
        fold_vec(&mut sel2_cur);
        fold_vec(&mut slot0_cur);
        fold_vec(&mut slot1_cur);
        for c in 0..N_COLS { fold_vec(&mut col_cur[c]); }
        for j in 0..N_NEXT { fold_vec(&mut next_cur[j]); }
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    let mut next_eval = [EF::ZERO; N_NEXT];
    for c in 0..N_COLS { col_eval[c] = col_cur[c][0]; }
    for j in 0..N_NEXT { next_eval[j] = next_cur[j][0]; }
    let v_g_zc = eval_libra_zc(&t0.a_zc, &r_zc);

    if defect == DefectKind::Air {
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

    // 2. Outer Shift Sumcheck (7 rounds, degree 2) with Libra mask
    let mut h_sh = t0.b_sh[0].scale(F(128));
    for k in 1..N_LIBRA_SH {
        h_sh = h_sh.add(t0.b_sh[k].scale(F(64)));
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

    let mut t_tab = build_shift_t_table(&r_zc);
    let mut w_beta = vec![EF::ZERO; N_ROWS];
    for row in 0..N_ROWS {
        let mut acc = EF::ZERO;
        let mut bp = EF::ONE;
        for j in 0..N_NEXT {
            acc = acc.add(bp.scale(t0.trace[NEXT_COLS[j] * N_ROWS + row]));
            bp = bp.mul(beta_sh);
        }
        w_beta[row] = acc;
    }

    let mut r_sh = [EF::ZERO; LOG_ROWS];
    let mut sh_past = t0.b_sh[0];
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
            future_sum = future_sum.add(t0.b_sh[1 + 2 * j]).add(t0.b_sh[2 + 2 * j]);
        }
        let scale_cur = F(1u64 << (LOG_ROWS - 1 - round));
        let future_scaled = if round + 1 < LOG_ROWS {
            future_sum.scale(F(1u64 << (LOG_ROWS - 2 - round)))
        } else {
            EF::ZERO
        };
        let past_scaled = sh_past.scale(scale_cur);
        let b1c = t0.b_sh[1 + 2 * round];
        let b2c = t0.b_sh[2 + 2 * round];
        let g0 = past_scaled.add(future_scaled);
        let g1 = past_scaled.add(b1c.add(b2c).scale(scale_cur)).add(future_scaled);
        let g2 = past_scaled.add(b1c.scale(F(2)).add(b2c.scale(F(4))).scale(scale_cur)).add(future_scaled);

        y0 = y0.add(rho_sh.mul(g0));
        y1 = y1.add(rho_sh.mul(g1));
        y2 = y2.add(rho_sh.mul(g2));

        let mut coeffs = interp_deg2(y0, y1, y2);
        if defect == DefectKind::Sh && round == 0 {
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
    let v_g_sh = eval_libra_sh(&t0.b_sh, &r_sh);
    proof.extend_from_slice(&sigma_shift.to_le_bytes());
    proof.extend_from_slice(&v_g_sh.to_le_bytes());
    tr.observe_efs(&[sigma_shift, v_g_sh]);

    let outer_bytes = proof.len();

    // 3. Combine all 6 outer claims into 1 WHIR claim on f0 (M0 = 13)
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
    let zc0_w = eta2.scale(F(128)).add(eta3);
    for lane in 0..3 {
        w_cur[2 * ((0 << 5) | lane) + 1] = zc0_w.mul(lane_basis[lane]);
    }
    let mut k = 1usize;
    for i in 0..LOG_ROWS {
        let mut rp = r_zc[i];
        for _d in 1..=DEG_ZC {
            let cw = eta2.scale(F(64)).add(eta3.mul(rp));
            for lane in 0..3 {
                w_cur[2 * ((k << 5) | lane) + 1] = cw.mul(lane_basis[lane]);
            }
            rp = rp.mul(r_zc[i]);
            k += 1;
        }
    }
    let sh0_w = eta4.scale(F(128)).add(eta5);
    for lane in 0..3 {
        w_cur[2 * ((64 << 5) | lane) + 1] = sh0_w.mul(lane_basis[lane]);
    }
    let mut ks = 1usize;
    for i in 0..LOG_ROWS {
        let r1 = r_sh[i];
        let r2 = r1.square();
        let w1 = eta4.scale(F(64)).add(eta5.mul(r1));
        let w2 = eta4.scale(F(64)).add(eta5.mul(r2));
        for lane in 0..3 {
            w_cur[2 * (((64 + ks) << 5) | lane) + 1] = w1.mul(lane_basis[lane]);
            w_cur[2 * (((64 + ks + 1) << 5) | lane) + 1] = w2.mul(lane_basis[lane]);
        }
        ks += 2;
    }

    let mut f_cur: Vec<EF> = t0.f0_evals.iter().map(|&v| EF::from_base(v)).collect();

    let whir_meta_start = proof.len();

    // 4. WHIR R0 Sumcheck (K0 = 6 rounds, deg 2 + fold_pow PoW each) -> directly to a_final[0..128]
    let mut alphas0 = [EF::ZERO; K0];
    let mut r0_nonces = [0u64; K0];
    let mut cur_vars = M0;
    for s in 0..K0 {
        let half = 1usize << (cur_vars - 1);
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
        let coeffs = interp_deg2(y0, y1, y2);
        proof.extend_from_slice(&coeffs[0].to_le_bytes());
        proof.extend_from_slice(&coeffs[2].to_le_bytes());
        tr.observe_efs(&[coeffs[0], coeffs[2]]);

        if cfg.fold_pow > 0 {
            let nonce = if defect == DefectKind::PowFold && s == K0 - 1 {
                // Pick guaranteed-invalid PoW nonce on last fold round and advance transcript with it
                let mut bad = 0u64;
                loop {
                    let mut tr_chk = tr.clone();
                    if !tr_chk.verify_pow(cfg.fold_pow, bad) {
                        tr.st = tr_chk.st;
                        break bad;
                    }
                    bad += 1;
                }
            } else if let Some(cached) = cached_r0_nonces {
                let ok = tr.verify_pow(cfg.fold_pow, cached[s]);
                debug_assert!(ok, "cached r0_nonce[{}] invalid", s);
                cached[s]
            } else {
                tr.grind_pow(cfg.fold_pow)
            };
            r0_nonces[s] = nonce;
            proof.extend_from_slice(&nonce.to_le_bytes());
        }
        let c1 = whir_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let a = tr.squeeze_ef();
        alphas0[s] = a;
        whir_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], a);

        let mut nf = Vec::with_capacity(half);
        let mut nw = Vec::with_capacity(half);
        for i in 0..half {
            nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
            nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
        }
        f_cur = nf;
        w_cur = nw;
        cur_vars -= 1;
    }

    // Multilinear Mobius transform (evaluations on {0,1}^7 -> monomial coeffs)
    let mut a_final = f_cur.clone();
    for b in 0..M_FINAL {
        let stride = 1 << b;
        let mut i = 0;
        while i < FINAL_LEN {
            for j in 0..stride {
                a_final[i + j + stride] = a_final[i + j + stride].sub(a_final[i + j]);
            }
            i += 2 * stride;
        }
    }

    let fp_start = proof.len();
    for &c in &a_final {
        proof.extend_from_slice(&c.to_le_bytes());
    }
    let final_poly_bytes = proof.len() - fp_start;
    tr.observe_efs(&a_final);

    // 5. Final 7-round degree-2 sumcheck on f_cur * w_cur
    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let half = 1usize << (cur_vars - 1);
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
        let coeffs = interp_deg2(y0, y1, y2);
        proof.extend_from_slice(&coeffs[0].to_le_bytes());
        proof.extend_from_slice(&coeffs[2].to_le_bytes());
        tr.observe_efs(&[coeffs[0], coeffs[2]]);

        let c1 = whir_claim.sub(coeffs[0].add(coeffs[0])).sub(coeffs[2]);
        let a = tr.squeeze_ef();
        alpha_fin[s] = a;
        whir_claim = eval_poly_ef(&[coeffs[0], c1, coeffs[2]], a);

        let mut nf = Vec::with_capacity(half);
        let mut nw = Vec::with_capacity(half);
        for i in 0..half {
            nf.push(f_cur[2 * i].add(a.mul(f_cur[2 * i + 1].sub(f_cur[2 * i]))));
            nw.push(w_cur[2 * i].add(a.mul(w_cur[2 * i + 1].sub(w_cur[2 * i]))));
        }
        f_cur = nf;
        w_cur = nw;
        cur_vars -= 1;
    }

    // 6. Query PoW + Tree 0 Pruned Multiproof Opening
    if cfg.query_pow > 0 {
        let nonce = if defect == DefectKind::PowQuery {
            let mut bad = 0u64;
            loop {
                let mut tr_chk = tr.clone();
                if !tr_chk.verify_pow(cfg.query_pow, bad) {
                    tr.st = tr_chk.st;
                    break bad;
                }
                bad += 1;
            }
        } else {
            tr.grind_pow(cfg.query_pow)
        };
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let whir_meta_bytes = (proof.len() - whir_meta_start) - final_poly_bytes;

    let tree0_h = cfg.tree0_h();
    let mask = ((1u32 << tree0_h) - 1) as u32;
    let mut q_idx = tr.squeeze_queries(cfg.q0, mask);
    q_idx.sort_unstable();
    q_idx.dedup();

    let tree0_start = proof.len();
    let tw0 = precompute_twiddles(M0);
    for &idx in &q_idx {
        let (vals, salt) = open_tree0_leaf(&t0.f0_mono, seed32, idx, &tw0, cfg);
        for &v in &vals {
            proof.extend_from_slice(&v.to_le_bytes());
        }
        proof.extend_from_slice(&salt);
    }
    let sibs = t0.tree0.open_pruned(&q_idx);
    proof.extend_from_slice(&(sibs.len() as u16).to_le_bytes());
    for s in &sibs {
        proof.extend_from_slice(s);
    }
    let tree0_bytes = proof.len() - tree0_start;

    let stats = ProofStats {
        total_bytes: proof.len(),
        unique_q0: q_idx.len(),
        sib0_count: sibs.len(),
        outer_bytes,
        whir_meta_bytes,
        final_poly_bytes,
        tree0_bytes,
    };
    (proof, stats, r0_nonces)
}

pub fn prove_d13_with_seed32(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
) -> (Vec<u8>, ProofStats) {
    let t0 = Tree0Data::build(trace_raw, seed32, cfg);
    let (proof, stats, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::None, None);
    (proof, stats)
}

pub fn prove_d13(
    trace_raw: &[F],
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: WhirConfig,
) -> (Vec<u8>, ProofStats) {
    let seed32 = expand_zk_seed_u64(zk_seed);
    prove_d13_with_seed32(trace_raw, pub_in, &seed32, cfg)
}

/// Independent pure-Rust verifier for `whir-m1-d13` 1-round WHIR proofs.
pub fn verify_d13(
    proof: &[u8],
    pub_in: &PublicInputs,
    cfg: WhirConfig,
) -> Result<(), String> {
    for &v in &pub_in.root {
        if v.0 >= P { return Err("non-canonical ROOT lane".into()); }
    }
    for &v in &pub_in.nf {
        if v.0 >= P { return Err("non-canonical NF lane".into()); }
    }
    for &v in &pub_in.ctx {
        if v.0 >= (1u64 << 56) { return Err("CTX lane >= 2^56".into()); }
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
        let a0 = u64::from_le_bytes(b[0..8].try_into().unwrap());
        let a1 = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let a2 = u64::from_le_bytes(b[16..24].try_into().unwrap());
        if a0 >= P || a1 >= P || a2 >= P {
            return Err("non-canonical EF lane >= P".into());
        }
        Ok(EF([F(a0), F(a1), F(a2)]))
    };
    let read_f = |pos: &mut usize| -> Result<F, String> {
        let b = take(pos, 8)?;
        let v = u64::from_le_bytes(b.try_into().unwrap());
        if v >= P {
            return Err("non-canonical base lane >= P".into());
        }
        Ok(F(v))
    };

    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_base_slice(&pub_in.to_lanes());

    let rt0: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt0);

    // 1. Outer Zerocheck (7 rounds, deg 8)
    let h_zc = read_ef(&mut pos)?;
    tr.observe_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; 5];
    for i in 0..5 { tau[i] = tr.squeeze_ef(); }
    let rho_zc = tr.squeeze_ef();

    let mut zc_claim = rho_zc.mul(h_zc);
    let mut r_zc = [EF::ZERO; LOG_ROWS];
    for round in 0..LOG_ROWS {
        let mut send_c = [EF::ZERO; 8];
        for i in 0..8 { send_c[i] = read_ef(&mut pos)?; }
        tr.observe_efs(&send_c);
        let mut c1 = zc_claim.sub(send_c[0].add(send_c[0]));
        for i in 1..8 { c1 = c1.sub(send_c[i]); }
        let full_c = [send_c[0], c1, send_c[1], send_c[2], send_c[3], send_c[4], send_c[5], send_c[6], send_c[7]];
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

    let eq_tau_v = eval_eq(&tau, &r_zc[0..5]);
    let air_v = eval_air_compact(&r_zc, &col_eval, &next_eval, &pub_in.root, &pub_in.nf, alpha_air);
    let expected_zc = eq_tau_v.mul(air_v).add(rho_zc.mul(v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer zerocheck terminal check failed".into());
    }

    // 2. Outer Shift Sumcheck (7 rounds, deg 2)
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

    let expected_sh = eval_shift_t(&r_zc, &r_sh).mul(sigma_shift).add(rho_sh.mul(v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 3. Combine into 1 WHIR claim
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

    // 4. WHIR R0 Sumcheck (K0 = 6 rounds + PoW)
    let mut alphas0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow > 0 {
            let nb = take(&mut pos, 8)?;
            let nonce = u64::from_le_bytes(nb.try_into().unwrap());
            if !tr.verify_pow(cfg.fold_pow, nonce) {
                return Err(format!("WHIR R0 fold PoW {} failed", s));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas0[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }

    // 5. Explicit a_final[0..128]
    let mut a_final = [EF::ZERO; FINAL_LEN];
    for i in 0..FINAL_LEN {
        a_final[i] = read_ef(&mut pos)?;
    }
    tr.observe_efs(&a_final);

    // 6. Final 7-round sumcheck
    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for s in 0..M_FINAL {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha_fin[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }

    let mut z_full = [EF::ZERO; M0];
    z_full[0..K0].copy_from_slice(&alphas0);
    z_full[K0..M0].copy_from_slice(&alpha_fin);
    let w0_v = eval_w0_compact(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    let f_fin_v = eval_mono_mle(&a_final, &alpha_fin);
    if whir_claim != w0_v.mul(f_fin_v) {
        return Err("WHIR terminal check failed".into());
    }

    // 7. Query PoW + Tree 0 Pruned Multiproof + Fold vs a_final
    if cfg.query_pow > 0 {
        let nb = take(&mut pos, 8)?;
        let nonce = u64::from_le_bytes(nb.try_into().unwrap());
        if !tr.verify_pow(cfg.query_pow, nonce) {
            return Err("WHIR query PoW failed".into());
        }
    }

    let tree0_h = cfg.tree0_h();
    let mask = ((1u32 << tree0_h) - 1) as u32;
    let mut q_idx = tr.squeeze_queries(cfg.q0, mask);
    q_idx.sort_unstable();
    q_idx.dedup();

    let w_t0 = F::two_adic_generator(tree0_h);
    let mut leaf_pairs = Vec::with_capacity(q_idx.len());
    let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8 + SALT_BYTES];
    for &idx in &q_idx {
        let mut vals = [F::ZERO; LEAF0_ELEMS];
        for i in 0..LEAF0_ELEMS {
            vals[i] = read_f(&mut pos)?;
            leaf_bytes[8 * i..8 * i + 8].copy_from_slice(&vals[i].to_le_bytes());
        }
        let salt = take(&mut pos, SALT_BYTES)?;
        leaf_bytes[LEAF0_ELEMS * 8..].copy_from_slice(salt);
        let h = hash_leaf(&leaf_bytes);
        leaf_pairs.push((idx, h));

        let folded = fold_leaf_base_k6(&vals, idx, &alphas0, cfg.log_n0());
        let z_i = w_t0.pow(idx as u64);
        let expected = eval_poly_at_base(&a_final, z_i);
        if folded != expected {
            return Err(format!("Tree 0 fold vs a_final mismatch at leaf {}", idx));
        }
    }

    let sib_cnt_b = take(&mut pos, 2)?;
    let sib_cnt = u16::from_le_bytes(sib_cnt_b.try_into().unwrap()) as usize;
    let mut sibs = Vec::with_capacity(sib_cnt);
    for _ in 0..sib_cnt {
        let s: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
        sibs.push(s);
    }
    if !verify_pruned(tree0_h, &rt0, &leaf_pairs, &sibs) {
        return Err("Tree 0 pruned Merkle verification failed".into());
    }
    if pos != proof.len() {
        return Err(format!("trailing bytes in proof: {} remaining", proof.len() - pos));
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

/// Exact contiguous byte-section map of a `whir-m1-d13` proof (for zk-verifier-bench `sections`).
pub fn proof_sections(stats: &ProofStats, cfg: WhirConfig) -> Vec<ProofSection> {
    let mut out = Vec::new();
    let mut at = 0usize;
    let mut push = |name: String, len: usize, unit: &'static str| {
        if len > 0 {
            out.push(ProofSection { name, at, len, unit });
            at += len;
        }
    };

    push("rt0".into(), 32, "digest");
    push("h_zc".into(), 24, "ext");
    push("zc_sc".into(), LOG_ROWS * DEG_ZC * 24, "ext");
    push("outer_evals".into(), (N_COLS + N_NEXT + 1) * 24, "ext");
    push("h_sh".into(), 24, "ext");
    push("sh_sc".into(), LOG_ROWS * 48, "ext");
    push("sh_evals".into(), 48, "ext");
    for j in 0..K0 {
        push(format!("r0_sc[{}]", j), 48, "ext");
        if cfg.fold_pow > 0 {
            push(format!("r0_pow[{}]", j), 8, "pow");
        }
    }
    push("final_poly".into(), FINAL_LEN * 24, "ext");
    push("fin_sc".into(), M_FINAL * 48, "ext");
    if cfg.query_pow > 0 {
        push("q0_pow".into(), 8, "pow");
    }
    for i in 0..stats.unique_q0 {
        push(format!("t0_leaf[{}]", i), LEAF0_ELEMS * 8, "lane");
        push(format!("t0_salt[{}]", i), SALT_BYTES, "bytes");
    }
    push("sib0_count".into(), 2, "count");
    push("sib0".into(), stats.sib0_count * 32, "digest");
    assert_eq!(at, stats.total_bytes, "proof_sections length mismatch");
    out
}

#[derive(Clone, Debug)]
pub struct DefectProofOut {
    pub kind: &'static str,
    pub rejected_by: &'static str,
    pub first_difference: &'static str,
    pub proof: Vec<u8>,
}

/// Generate 6 genuine consistent-transcript defective proofs of a true M1 statement (RULES §6):
///   1. `witness`   (mutated M1 trace cell -> rejected by outer zerocheck terminal check)
///   2. `pow-fold`  (unground R0 fold 5 PoW nonce -> rejected by WHIR R0 fold PoW 5)
///   3. `pow-query` (unground query PoW nonce -> rejected by WHIR query PoW)
///   4. `air`       (perturbed col_eval[0] -> rejected by outer zerocheck terminal check)
///   5. `zc`        (perturbed ZC round 0 c0 -> rejected by outer zerocheck terminal check)
///   6. `sh`        (perturbed SH round 0 c0 -> rejected by outer shift sumcheck terminal check)
pub fn prove_defects_d13(
    trace: &[F],
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
) -> Vec<DefectProofOut> {
    let mut out = Vec::with_capacity(6);

    // 1. witness: mutate one witness trace cell (col 0, phase 0, slot 10) and run honest prover
    let mut bad_trace = trace.to_vec();
    bad_trace[10] = bad_trace[10].add(F::ONE);
    let (p_wit, _) = prove_d13_with_seed32(&bad_trace, pub_in, seed32, cfg);
    out.push(DefectProofOut {
        kind: "witness",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "rt0",
        proof: p_wit,
    });

    // Build honest Tree 0 once and run honest R0 PoW nonces once for fast reuse on pow-fold / pow-query!
    let t0 = Tree0Data::build(trace, seed32, cfg);
    let (_, _, honest_r0_nonces) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::None, None);

    // 2. pow-fold: unground R0 fold 5 PoW nonce (reuses honest r0_pow[0..5], grinds only query_pow!)
    let (p_pf, _, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::PowFold, Some(&honest_r0_nonces));
    out.push(DefectProofOut {
        kind: "pow-fold",
        rejected_by: "WHIR R0 fold PoW 5",
        first_difference: "r0_pow[5]",
        proof: p_pf,
    });

    // 3. pow-query: unground query PoW nonce (reuses ALL honest r0_pow[0..6] -> 0 PoW grinding!)
    let (p_pq, _, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::PowQuery, Some(&honest_r0_nonces));
    out.push(DefectProofOut {
        kind: "pow-query",
        rejected_by: "WHIR query PoW",
        first_difference: "q0_pow",
        proof: p_pq,
    });

    // 4. air: perturb col_eval[0] before observing outer_evals
    let (p_air, _, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::Air, None);
    out.push(DefectProofOut {
        kind: "air",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "outer_evals",
        proof: p_air,
    });

    // 5. zc: perturb ZC round 0 c0 before observing
    let (p_zc, _, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::Zc, None);
    out.push(DefectProofOut {
        kind: "zc",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "zc_sc",
        proof: p_zc,
    });

    // 6. sh: perturb SH round 0 c0 before observing
    let (p_sh, _, _) = prove_d13_from_tree0(&t0, pub_in, seed32, cfg, DefectKind::Sh, None);
    out.push(DefectProofOut {
        kind: "sh",
        rejected_by: "outer shift sumcheck terminal check",
        first_difference: "sh_sc",
        proof: p_sh,
    });

    out
}

pub fn self_test() {
    use crate::m1_compact::{build_trace_compact, build_tree_witness, ctx_lanes_from_hash};
    use crate::sha256::hex_decode;

    let w = build_tree_witness(0, 318);
    let ctx_h: [u8; 32] = hex_decode("4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a")
        .try_into()
        .unwrap();
    let pub_in = PublicInputs {
        root: w.root,
        nf: w.nf,
        ctx: ctx_lanes_from_hash(&ctx_h),
    };
    let trace = build_trace_compact(&w);
    let cfg = WhirConfig::FAST_TEST;

    let (proof1, stats1) = prove_d13(&trace, &pub_in, 146965675547963, cfg);
    verify_d13(&proof1, &pub_in, cfg).expect("Honest d13 proof failed verification!");
    let secs = proof_sections(&stats1, cfg);
    assert_eq!(secs.iter().map(|s| s.len).sum::<usize>(), proof1.len());

    // B1/B2/B3 ZK check across independent seeds
    let (proof2, _) = prove_d13(&trace, &pub_in, 999999999999999, cfg);
    verify_d13(&proof2, &pub_in, cfg).expect("Second seed d13 proof failed verification!");

    let eval_off = 32 + 24 + LOG_ROWS * DEG_ZC * 24;
    let mut eval_same = 0usize;
    for i in 0..(N_COLS + N_NEXT) {
        if proof1[eval_off + 24 * i..eval_off + 24 * (i + 1)]
            == proof2[eval_off + 24 * i..eval_off + 24 * (i + 1)]
        {
            eval_same += 1;
        }
    }
    assert_eq!(eval_same, 0, "B2 failure: outer eval matched across seeds!");

    let fp_off = stats1.outer_bytes + K0 * (48 + 8);
    let mut fp_same = 0usize;
    for i in 0..FINAL_LEN {
        if proof1[fp_off + 24 * i..fp_off + 24 * (i + 1)]
            == proof2[fp_off + 24 * i..fp_off + 24 * (i + 1)]
        {
            fp_same += 1;
        }
    }
    assert_eq!(fp_same, 0, "B1 failure: a_final coeff matched across seeds!");

    // All 6 defective proofs must be rejected by verify_d13 and distinct from honest
    let seed32 = expand_zk_seed_u64(146965675547963);
    let defects = prove_defects_d13(&trace, &pub_in, &seed32, cfg);
    assert_eq!(defects.len(), 6);
    for d in &defects {
        assert_ne!(d.proof, proof1, "defect {} identical to honest", d.kind);
        let res = verify_d13(&d.proof, &pub_in, cfg);
        assert!(res.is_err(), "defect {} unexpectedly accepted!", d.kind);
    }

    // Tamper tests
    let tamper_offsets = [
        ("rt0", 0usize),
        ("h_zc", 32),
        ("zc_sc", 56),
        ("outer_evals", eval_off),
        ("h_sh", eval_off + (N_COLS + N_NEXT + 1) * 24),
        ("r0_sc", stats1.outer_bytes),
        ("r0_pow", stats1.outer_bytes + 48),
        ("a_final", fp_off),
        ("fin_sc", fp_off + FINAL_LEN * 24),
        ("q0_pow", fp_off + FINAL_LEN * 24 + M_FINAL * 48),
        ("leaf0", proof1.len() - stats1.tree0_bytes),
        ("salt0", proof1.len() - stats1.tree0_bytes + LEAF0_ELEMS * 8),
        ("sib0", proof1.len() - 32),
    ];
    for (name, off) in tamper_offsets {
        let mut bad = proof1.clone();
        bad[off] ^= 1;
        assert!(verify_d13(&bad, &pub_in, cfg).is_err(), "Tamper {} accepted!", name);
    }
    let mut bad_pub = pub_in.clone();
    bad_pub.nf[0] = bad_pub.nf[0].add(F::ONE);
    assert!(verify_d13(&proof1, &bad_pub, cfg).is_err(), "Tampered NF accepted!");
    let mut bad_ctx = pub_in.clone();
    bad_ctx.ctx[0] = F(1u64 << 56);
    assert!(verify_d13(&proof1, &bad_ctx, cfg).is_err(), "CTX >= 2^56 accepted!");
    let mut bad_nc = proof1.clone();
    bad_nc[32..40].copy_from_slice(&P.to_le_bytes());
    assert!(verify_d13(&bad_nc, &pub_in, cfg).is_err(), "Non-canonical lane >= P accepted!");

    println!(
        "  [OK] whir_d13: honest verify PASS ({} B, u0={}, sib0={}, {} sections), B1/B2/B3 ZK PASS, 6/6 defects & 16/16 tampers REJECTED!",
        stats1.total_bytes, stats1.unique_q0, stats1.sib0_count, secs.len()
    );
}
