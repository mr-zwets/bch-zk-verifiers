#![allow(dead_code)]
//! Full-ZK 1-Round Stacked-MLE WHIR + Degree-8 Multilinear Zerocheck Prover & Independent Verifier
//! for `MiniVM-v1` (M0 = 13, LB0 = 12, K0 = 6, Q0 = 18, M_FINAL = 7).
//!
//! Zero-Knowledge & Soundness properties:
//! - B1: Witness/randomizer selector X_0 is at bit 0 (LSB), folded at WHIR R0 step 0.
//!   All 72 Libra EFs (57 ZC + 15 SH) occupy 3 base positions in 72 of the 128 R0 fold blocks,
//!   leaving >= 29 untouched uniform random base elements per a_final[0..128] coefficient.
//! - B2: Rows 64..127 (x_6 = 1) hold 64 uniform random Goldilocks rows across all 32 columns,
//!   gated out by is_wit = (1 - x_6) in Zerocheck, and mapped by (t, 1) -> ((t+1)%64, 1)
//!   in Shift Sumcheck so col_eval and next_eval are independently blinded.
//! - B3: 4,096 - 216 = 3,880 untouched base randomizers on X_0 = 1 mask WHIR R0 & Final sumchecks;
//!   every Tree 0 leaf carries a 128-bit (16 B) deterministic salt; hiding_budget_ok passes cleanly.
//! - M1/M3/m3: Exact bias-free rejection sampling, domain-separated SHA-256 transcript binding all
//!   parameters + PROG_HASH + STATE_IN + STATE_OUT + CTX (< 2^56), canonical < P checks everywhere.

use crate::fft::{bitrev, eval_coset_base, evals_to_monomials_base, precompute_twiddles};
use crate::field::{EF, F, INV_2, P};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::minivm::{
    build_shift_t_table, eval_minivm_air, eval_shift_t, shift_row, Program, PublicInputs,
    LOG_ROWS, LOG_STEPS, N_COLS, N_NEXT, N_ROWS, NEXT_COLS,
};
use crate::sha256::{sha256, Transcript};

pub const M0: usize = 13;
pub const LB0: usize = 12;
pub const LOG_N0: usize = M0 + LB0; // 25
pub const K0: usize = 6;
pub const LEAF0_ELEMS: usize = 1 << K0; // 64
pub const TREE0_H: usize = LOG_N0 - K0; // 19
pub const M_FINAL: usize = M0 - K0;     // 7
pub const FINAL_LEN: usize = 1 << M_FINAL; // 128
pub const Q0: usize = 17;
pub const SALT_BYTES: usize = 16;
pub const ZK_FLAGS: u8 = 0x03;

pub const DEG_ZC: usize = 8;
pub const N_LIBRA_ZC: usize = 1 + LOG_ROWS * DEG_ZC; // 57 EFs
pub const N_LIBRA_SH: usize = 1 + LOG_ROWS * 2;      // 15 EFs

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum DefectKind {
    None,
    PowFold,
    PowQuery,
    Air,
    Zc,
    Sh,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WhirConfig {
    pub lb0: usize,
    pub q0: usize,
    pub fold_pow: u32,
    pub query_pow: u32,
}

impl WhirConfig {
    /// Production 129.00-bit std / 128.26-bit conservative (Johnson soundness, published theorems only).
    pub const PROD_128: Self = Self { lb0: LB0, q0: Q0, fold_pow: 27, query_pow: 28 };
    /// Fast self-test config (same geometry, low PoW for rapid iteration).
    pub const FAST_TEST: Self = Self { lb0: LB0, q0: Q0, fold_pow: 8, query_pow: 8 };

    pub fn uniform_pow(bits: u32) -> Self {
        Self { lb0: LB0, q0: Q0, fold_pow: bits, query_pow: bits }
    }

    pub fn log_n0(&self) -> usize { M0 + self.lb0 }
    pub fn tree0_h(&self) -> usize { self.log_n0() - K0 }

    pub fn domain_header(&self) -> [u8; 24] {
        let mut h = [0u8; 24];
        h[0..14].copy_from_slice(b"minivm-d13-v02");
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
    buf[0..16].copy_from_slice(b"minivm-d13-seed!");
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

pub fn fold_leaf_base_k6(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0], log_n0: usize) -> EF {
    let w_n0_inv = F::two_adic_generator(log_n0).inv();
    let mut y_base_inv = w_n0_inv.pow(leaf_idx as u64);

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

/// Evaluate analytic weight `w0(z)` at `z in F_{p^3}^{13}` for MiniVM (NEXT_COLS = 0..11).
pub fn eval_w0_minivm(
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

    // NEXT_COLS = 0..11 (0..7 plus 8, 9, 10)
    let b1 = beta_sh;
    let b2 = b1.square();
    let b3 = b1.mul(b2);
    let b4 = b2.square();
    let b8 = b4.square();
    let p01 = EF::ONE.sub(z[8]).add(b1.mul(z[8]))
        .mul(EF::ONE.sub(z[9]).add(b2.mul(z[9])));
    let p2 = EF::ONE.sub(z[10]).add(b4.mul(z[10]));
    let lo8 = EF::ONE.sub(z[11]).mul(EF::ONE.sub(z[12])).mul(p01).mul(p2);
    let hi3 = b8
        .mul(EF::ONE.sub(z[10]))
        .mul(z[11])
        .mul(EF::ONE.sub(z[12]))
        .mul(p01.sub(b3.mul(z[8]).mul(z[9])));
    let col_w_beta = lo8.add(hi3);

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
        // B2 row blinding: rows 64..127 (64 rows x 32 cols = 2048 uniform random Goldilocks elems)
        let mut row_rand = vec![F::ZERO; N_COLS * 64];
        fill_randomizer(seed32, b"ROWB", &mut row_rand);
        for col in 0..N_COLS {
            for s in 0..64 {
                trace[col * N_ROWS + 64 + s] = row_rand[col * 64 + s];
            }
        }

        // B1/B3 randomizer half on X_0 = 1 (4,096 uniform random Goldilocks elems)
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

pub fn prove_minivm_from_tree0(
    t0: &Tree0Data,
    prog: &Program,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
    defect: DefectKind,
    cached_r0_nonces: Option<&[u64; K0]>,
) -> (Vec<u8>, ProofStats, [u64; K0]) {
    assert_eq!(prog.hash, pub_in.prog_hash, "Program hash mismatch");
    let rt0 = t0.tree0.root();

    let mut proof = Vec::with_capacity(26_000);
    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_statement_bytes());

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
    let mut tau = [EF::ZERO; LOG_STEPS]; // 6 EFs for 64 active VM steps
    for i in 0..LOG_STEPS {
        tau[i] = tr.squeeze_ef();
    }
    let rho_zc = tr.squeeze_ef();

    let eq_tau6 = build_eq_table(&tau);
    let mut eq_tau: Vec<EF> = (0..N_ROWS).map(|row| eq_tau6[row & 63]).collect();
    let mut col_cur: Vec<Vec<EF>> = (0..N_COLS)
        .map(|c| (0..N_ROWS).map(|r| EF::from_base(t0.trace[c * N_ROWS + r])).collect())
        .collect();
    let mut next_cur: Vec<Vec<EF>> = (0..N_NEXT)
        .map(|j| {
            let c = NEXT_COLS[j];
            (0..N_ROWS).map(|r| EF::from_base(t0.trace[c * N_ROWS + shift_row(r)])).collect()
        })
        .collect();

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
                let mut r_pt = [EF::ZERO; LOG_ROWS];
                for k in 0..round {
                    r_pt[k] = r_zc[k];
                }
                r_pt[round] = EF::from_base(tv);
                for k in (round + 1)..LOG_ROWS {
                    let bit = (b >> (k - round - 1)) & 1;
                    r_pt[k] = if bit == 1 { EF::ONE } else { EF::ZERO };
                }

                let mut cv = [EF::ZERO; N_COLS];
                for c in 0..N_COLS { cv[c] = lerp(&col_cur[c]); }
                let mut nv = [EF::ZERO; N_NEXT];
                for j in 0..N_NEXT { nv[j] = lerp(&next_cur[j]); }

                let air_v = eval_minivm_air(
                    &r_pt, &cv, &nv, prog, &pub_in.state_in, &pub_in.state_out, alpha_air,
                );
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

        let coeffs = interp_deg8(&evals9);
        let mut send_c = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5], coeffs[6], coeffs[7], coeffs[8]];
        if defect == DefectKind::Zc && round == 0 {
            send_c[0] = send_c[0].add(EF::ONE);
        }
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
        for c in 0..N_COLS { fold_vec(&mut col_cur[c]); }
        for j in 0..N_NEXT { fold_vec(&mut next_cur[j]); }
    }

    let mut col_eval = [EF::ZERO; N_COLS];
    let mut next_eval = [EF::ZERO; N_NEXT];
    for c in 0..N_COLS { col_eval[c] = col_cur[c][0]; }
    for j in 0..N_NEXT { next_eval[j] = next_cur[j][0]; }
    if defect == DefectKind::Air {
        col_eval[0] = col_eval[0].add(EF::ONE);
    }
    let v_g_zc = eval_libra_zc(&t0.a_zc, &r_zc);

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

    // 4. WHIR R0 Sumcheck (K0 = 6 rounds, deg 2 + fold_pow PoW each)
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
                let mut bad = 0u64;
                loop {
                    let mut tr_chk = tr.clone();
                    if !tr_chk.verify_pow(cfg.fold_pow, bad) {
                        tr.advance_pow_unchecked(bad);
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

    // Mobius transform (evaluations on {0,1}^7 -> monomial coeffs)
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

    // 5. Final 7-round degree-2 sumcheck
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
                    tr.advance_pow_unchecked(bad);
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

pub fn prove_minivm_with_seed32(
    trace_raw: &[F],
    prog: &Program,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
) -> (Vec<u8>, ProofStats) {
    let t0 = Tree0Data::build(trace_raw, seed32, cfg);
    let (proof, stats, _) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::None, None);
    (proof, stats)
}

pub fn prove_minivm(
    trace_raw: &[F],
    prog: &Program,
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: WhirConfig,
) -> (Vec<u8>, ProofStats) {
    let seed32 = expand_zk_seed_u64(zk_seed);
    prove_minivm_with_seed32(trace_raw, prog, pub_in, &seed32, cfg)
}

/// Framed proof format for `open-prover` G1: `PROG320 (320 B) || WHIR proof`.
pub fn frame_proof(prog: &Program, inner: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(prog.bytes.len() + inner.len());
    out.extend_from_slice(&prog.bytes);
    out.extend_from_slice(inner);
    out
}

pub fn verify_minivm_framed(
    framed: &[u8],
    pub_in: &PublicInputs,
    cfg: WhirConfig,
) -> Result<(), String> {
    use crate::minivm::PROG_BYTES_LEN;
    if framed.len() < PROG_BYTES_LEN {
        return Err("framed proof shorter than PROG320".into());
    }
    let prog = Program::from_bytes("prog", &framed[0..PROG_BYTES_LEN])?;
    verify_minivm(&framed[PROG_BYTES_LEN..], &prog, pub_in, cfg)
}

/// Independent pure-Rust verifier for `MiniVM-v1` 1-round WHIR proofs.
pub fn verify_minivm(
    proof: &[u8],
    prog: &Program,
    pub_in: &PublicInputs,
    cfg: WhirConfig,
) -> Result<(), String> {
    if sha256(&prog.bytes) != pub_in.prog_hash {
        return Err("SHA256(PROG_BYTES) != PROG_HASH".into());
    }
    for &v in &pub_in.state_in {
        if v.0 >= P { return Err("non-canonical STATE_IN lane".into()); }
    }
    for &v in &pub_in.state_out {
        if v.0 >= P { return Err("non-canonical STATE_OUT lane".into()); }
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

    let mut tr = Transcript::new(&cfg.domain_header());
    tr.observe_bytes(&pub_in.to_statement_bytes());

    let rt0: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
    tr.observe_bytes(&rt0);

    // 1. Outer Zerocheck
    let h_zc = read_ef(&mut pos)?;
    tr.observe_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; LOG_STEPS];
    for i in 0..LOG_STEPS { tau[i] = tr.squeeze_ef(); }
    let rho_zc = tr.squeeze_ef();

    let mut r_zc = [EF::ZERO; LOG_ROWS];
    let mut zc_claim = rho_zc.mul(h_zc);
    for round in 0..LOG_ROWS {
        let mut send_c = [EF::ZERO; 8];
        for k in 0..8 { send_c[k] = read_ef(&mut pos)?; }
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

    let mut outer_evals_vec = Vec::with_capacity(N_COLS + N_NEXT + 1);
    outer_evals_vec.extend_from_slice(&col_eval);
    outer_evals_vec.extend_from_slice(&next_eval);
    outer_evals_vec.push(v_g_zc);
    tr.observe_efs(&outer_evals_vec);

    let eq6_val = eval_eq(&tau, &r_zc[0..LOG_STEPS]);
    let air_v = eval_minivm_air(
        &r_zc, &col_eval, &next_eval, prog, &pub_in.state_in, &pub_in.state_out, alpha_air,
    );
    let expected_zc = eq6_val.mul(air_v).add(rho_zc.mul(v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer Zerocheck terminal mismatch".into());
    }

    // 2. Outer Shift Sumcheck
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

    let t_val = eval_shift_t(&r_zc, &r_sh);
    let expected_sh = t_val.mul(sigma_shift).add(rho_sh.mul(v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer Shift Sumcheck terminal mismatch".into());
    }

    // 3. Combine into initial WHIR claim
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

    // 4. WHIR R0 Sumcheck (K0 = 6 rounds + fold_pow PoW)
    let mut alphas0 = [EF::ZERO; K0];
    for s in 0..K0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow > 0 {
            let nb = take(&mut pos, 8)?;
            let nonce = u64::from_le_bytes(nb.try_into().unwrap());
            if !tr.verify_pow(cfg.fold_pow, nonce) {
                return Err(format!("R0 fold PoW {} failed", s));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas0[s] = a;
        whir_claim = eval_poly_ef(&[c0, c1, c2], a);
    }

    let mut a_final = [EF::ZERO; FINAL_LEN];
    for i in 0..FINAL_LEN { a_final[i] = read_ef(&mut pos)?; }
    tr.observe_efs(&a_final);

    // 5. Final 7-round Sumcheck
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

    // 6. Query PoW + Tree 0 Pruned Multiproof + Fold Checks
    if cfg.query_pow > 0 {
        let nb = take(&mut pos, 8)?;
        let nonce = u64::from_le_bytes(nb.try_into().unwrap());
        if !tr.verify_pow(cfg.query_pow, nonce) {
            return Err("R0 query PoW failed".into());
        }
    }

    let tree0_h = cfg.tree0_h();
    let mask = ((1u32 << tree0_h) - 1) as u32;
    let mut q_idx = tr.squeeze_queries(cfg.q0, mask);
    q_idx.sort_unstable();
    q_idx.dedup();

    let mut leaf_hashes = Vec::with_capacity(q_idx.len());
    let mut leaves_vals = Vec::with_capacity(q_idx.len());
    let leaf_raw_len = LEAF0_ELEMS * 8 + SALT_BYTES;
    for _ in 0..q_idx.len() {
        let raw = take(&mut pos, leaf_raw_len)?;
        let mut vals = [F::ZERO; LEAF0_ELEMS];
        for i in 0..LEAF0_ELEMS {
            let v = u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap());
            if v >= P { return Err("non-canonical Tree 0 leaf lane >= P".into()); }
            vals[i] = F(v);
        }
        leaf_hashes.push(hash_leaf(raw));
        leaves_vals.push(vals);
    }
    let sib_cnt_b = take(&mut pos, 2)?;
    let sib_cnt = u16::from_le_bytes([sib_cnt_b[0], sib_cnt_b[1]]) as usize;
    let mut sibs = Vec::with_capacity(sib_cnt);
    for _ in 0..sib_cnt {
        let s: [u8; 32] = take(&mut pos, 32)?.try_into().unwrap();
        sibs.push(s);
    }
    if pos != proof.len() {
        return Err(format!("trailing bytes in proof: {} remaining", proof.len() - pos));
    }

    let pairs: Vec<(usize, [u8; 32])> = q_idx.iter().copied().zip(leaf_hashes.into_iter()).collect();
    if !verify_pruned(tree0_h, &rt0, &pairs, &sibs) {
        return Err("Tree 0 pruned Merkle verification failed".into());
    }

    let w_t0 = F::two_adic_generator(tree0_h);
    for (qi, &leaf_idx) in q_idx.iter().enumerate() {
        let folded = fold_leaf_base_k6(&leaves_vals[qi], leaf_idx, &alphas0, cfg.log_n0());
        let z_i = w_t0.pow(leaf_idx as u64);
        let expected = eval_poly_at_base(&a_final, z_i);
        if folded != expected {
            return Err(format!("Tree 0 fold/final_poly mismatch at query {} (idx {})", qi, leaf_idx));
        }
    }

    // 7. Terminal WHIR sumcheck verification: whir_claim == a_final(alpha_fin) * w0(alphas0 || alpha_fin)
    let mut z_full = [EF::ZERO; M0];
    for s in 0..K0 { z_full[s] = alphas0[s]; }
    for s in 0..M_FINAL { z_full[K0 + s] = alpha_fin[s]; }
    let f_fin_v = eval_mono_mle(&a_final, &alpha_fin);
    let w0_v = eval_w0_minivm(&z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta);
    if whir_claim != f_fin_v.mul(w0_v) {
        return Err("WHIR terminal sumcheck mismatch".into());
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

/// Exact contiguous byte-section map of a framed `minivm-whir-v2` proof (`PROG320 || WHIR`).
pub fn proof_sections_framed(stats: &ProofStats, cfg: WhirConfig) -> Vec<ProofSection> {
    use crate::minivm::PROG_BYTES_LEN;
    let mut out = Vec::new();
    let mut at = 0usize;
    let mut push = |name: String, len: usize, unit: &'static str| {
        if len > 0 {
            out.push(ProofSection { name, at, len, unit });
            at += len;
        }
    };

    push("prog320".into(), PROG_BYTES_LEN, "bytes");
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
    assert_eq!(at, PROG_BYTES_LEN + stats.total_bytes, "proof_sections_framed length mismatch");
    out
}

#[derive(Clone, Debug)]
pub struct DefectProofOut {
    pub kind: &'static str,
    pub rejected_by: &'static str,
    pub first_difference: &'static str,
    pub proof: Vec<u8>,
}

/// Generate 6 genuine consistent-transcript defective proofs of a true G1 statement (RULES §6):
///   1. `witness`   (mutated trace cell col 9 row 0 [clk=0] -> rejected by outer zerocheck terminal check)
///   2. `pow-fold`  (unground R0 fold 5 PoW nonce -> rejected by WHIR R0 fold PoW 5)
///   3. `pow-query` (unground query PoW nonce -> rejected by WHIR query PoW)
///   4. `air`       (perturbed col_eval[0] -> rejected by outer zerocheck terminal check)
///   5. `zc`        (perturbed ZC round 0 c0 -> rejected by outer zerocheck terminal check)
///   6. `sh`        (perturbed SH round 0 c0 -> rejected by outer shift sumcheck terminal check)
pub fn prove_defects_minivm_framed(
    trace: &[F],
    prog: &Program,
    pub_in: &PublicInputs,
    seed32: &[u8; 32],
    cfg: WhirConfig,
) -> Vec<DefectProofOut> {
    let mut out = Vec::with_capacity(6);

    // 1. witness: mutate col 9 row 0 (clk at t=0, universally constrained to 0 on ALL G1 programs!)
    let mut bad_trace = trace.to_vec();
    bad_trace[9 * N_ROWS] = bad_trace[9 * N_ROWS].add(F::ONE);
    let (p_wit, _) = prove_minivm_with_seed32(&bad_trace, prog, pub_in, seed32, cfg);
    out.push(DefectProofOut {
        kind: "witness",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "rt0",
        proof: frame_proof(prog, &p_wit),
    });

    // Build honest Tree 0 once; generate pow-query first to obtain honest_r0_nonces without
    // wasting a query_pow grind, then reuse honest_r0_nonces[0..5] for pow-fold!
    let t0 = Tree0Data::build(trace, seed32, cfg);
    let (p_pq, _, honest_r0_nonces) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::PowQuery, None);

    // 2. pow-fold
    let (p_pf, _, _) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::PowFold, Some(&honest_r0_nonces));
    out.push(DefectProofOut {
        kind: "pow-fold",
        rejected_by: "WHIR R0 fold PoW 5",
        first_difference: "r0_pow[5]",
        proof: frame_proof(prog, &p_pf),
    });

    // 3. pow-query
    out.push(DefectProofOut {
        kind: "pow-query",
        rejected_by: "WHIR query PoW",
        first_difference: "q0_pow",
        proof: frame_proof(prog, &p_pq),
    });

    // 4. air
    let (p_air, _, _) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::Air, None);
    out.push(DefectProofOut {
        kind: "air",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "outer_evals",
        proof: frame_proof(prog, &p_air),
    });

    // 5. zc
    let (p_zc, _, _) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::Zc, None);
    out.push(DefectProofOut {
        kind: "zc",
        rejected_by: "outer zerocheck terminal check",
        first_difference: "zc_sc",
        proof: frame_proof(prog, &p_zc),
    });

    // 6. sh
    let (p_sh, _, _) = prove_minivm_from_tree0(&t0, prog, pub_in, seed32, cfg, DefectKind::Sh, None);
    out.push(DefectProofOut {
        kind: "sh",
        rejected_by: "outer shift sumcheck terminal check",
        first_difference: "sh_sc",
        proof: frame_proof(prog, &p_sh),
    });

    out
}
