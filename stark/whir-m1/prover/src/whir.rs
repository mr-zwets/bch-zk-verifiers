//! Stacked-MLE WHIR + Multilinear Zerocheck Prover and Independent Verifier for M1 (Goldilocks^3, SHA-256).

use crate::fft::{bitrev, eval_coset_base, eval_coset_ef, evals_to_monomials_base, evals_to_monomials_ef, precompute_twiddles};
use crate::field::{EF, F, INV_2, P};
use crate::m1::{eval_m1_air_folded, eval_next_mle, periodic_table, PublicInputs, N_COLS, N_ROWS};
use crate::merkle::{hash_leaf, verify_pruned, MerkleTree};
use crate::sha256::{sha256, Transcript};

pub const M0: usize = 15;
pub const LB0: usize = 9;
pub const LOG_N0: usize = M0 + LB0; // 24
pub const K0: usize = 5;
pub const TREE0_H: usize = LOG_N0 - K0; // 19
pub const LEAF0_ELEMS: usize = 1 << K0; // 32

pub const M1: usize = 10;
pub const LB1: usize = 13;
pub const LOG_N1: usize = M1 + LB1; // 23
pub const K1: usize = 3;
pub const TREE1_H: usize = LOG_N1 - K1; // 20
pub const LEAF1_ELEMS: usize = 1 << K1; // 8

pub const M_FINAL: usize = 7;
pub const FINAL_LEN: usize = 1 << M_FINAL; // 128

pub const Q0: usize = 23;
pub const Q1: usize = 16;
pub const SALT_BYTES: usize = 16;
pub const G1_SHIFT: u64 = 7;

#[derive(Copy, Clone, Debug)]
pub struct WhirConfig {
    pub fold_pow: [u32; 2],
    pub query_pow: [u32; 2],
}

impl WhirConfig {
    /// Production 130.64-bit Johnson-regime soundness configuration (whir_bits.py).
    pub const PROD_128: Self = Self {
        fold_pow: [27, 28],
        query_pow: [28, 28],
    };

    /// Fast test configuration (same geometry/queries, low PoW for <1s tests).
    pub const FAST_TEST: Self = Self {
        fold_pow: [8, 8],
        query_pow: [8, 8],
    };

    pub fn uniform_pow(bits: u32) -> Self {
        Self {
            fold_pow: [bits, bits],
            query_pow: [bits, bits],
        }
    }
}

/// Deterministic 16-byte leaf salt from (zk_seed, tree_id, leaf_idx).
fn leaf_salt(zk_seed: u64, tree_id: u8, leaf_idx: usize) -> [u8; SALT_BYTES] {
    let mut buf = [0u8; 21];
    buf[0..8].copy_from_slice(&zk_seed.to_le_bytes());
    buf[8] = tree_id;
    buf[9..17].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    buf[17..21].copy_from_slice(b"SALT");
    let h = sha256(&buf);
    let mut salt = [0u8; SALT_BYTES];
    salt.copy_from_slice(&h[0..SALT_BYTES]);
    salt
}

/// Deterministic randomizer field elements for half=1 of f0 (16,384 base elements).
fn fill_randomizer(zk_seed: u64, out: &mut [F]) {
    let mut ctr = 0u64;
    let mut i = 0usize;
    while i < out.len() {
        let mut buf = [0u8; 20];
        buf[0..8].copy_from_slice(&zk_seed.to_le_bytes());
        buf[8..16].copy_from_slice(&ctr.to_le_bytes());
        buf[16..20].copy_from_slice(b"MASK");
        let h = sha256(&buf);
        for lane in 0..4 {
            if i < out.len() {
                let v = u64::from_le_bytes(h[8*lane..8*lane+8].try_into().unwrap());
                out[i] = F(v % P);
                i += 1;
            }
        }
        ctr += 1;
    }
}

/// Precompute eq_m(r)[0..2^m] where bit b of index corresponds to r[b].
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

pub fn pow_vec_ef(z: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = z;
    for _ in 0..m {
        out.push(cur);
        cur = cur.square();
    }
    out
}

pub fn pow_vec_base(z: F, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut cur = z;
    for _ in 0..m {
        out.push(EF::from_base(cur));
        cur = cur.square();
    }
    out
}

/// Evaluate eq(pow_m(z), alpha) directly in m steps for base-field z.
pub fn eval_eq_pow_base(z: F, alpha: &[EF]) -> EF {
    let mut acc = EF::ONE;
    let mut cur = z;
    for &a in alpha {
        let c = EF::from_base(cur);
        // c * a + (1 - c) * (1 - a) = 1 - a + c * (2a - 1)
        let term = EF::ONE.sub(a).add(c.mul(a.add(a).sub(EF::ONE)));
        acc = acc.mul(term);
        cur = cur.square();
    }
    acc
}

pub fn eval_eq_pow_ef(z: EF, alpha: &[EF]) -> EF {
    let mut acc = EF::ONE;
    let mut cur = z;
    for &a in alpha {
        let term = cur.mul(a).add(EF::ONE.sub(cur).mul(EF::ONE.sub(a)));
        acc = acc.mul(term);
        cur = cur.square();
    }
    acc
}

/// Evaluate univariate polynomial in monomial basis `c[0..]` at `x` via Horner.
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

/// Evaluate multilinear polynomial given by monomial coefficients `a[0..2^m]` at `pt[0..m]`.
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

/// Interpolate degree-5 polynomial from evaluations y[0..6] at T = 0,1,2,3,4,5 into monomial coeffs c[0..6].
fn interp_deg5(y: &[EF; 6]) -> [EF; 6] {
    // Compute forward differences (Newton form) then expand to monomial basis.
    // Exact denominators: 1!, 2!, 3!, 4!, 5! = 1, 2, 6, 24, 120
    let mut diff = *y;
    let mut newton = [EF::ZERO; 6];
    newton[0] = diff[0];
    let inv_fact = [
        F::ONE,
        F::ONE,
        F(2).inv(),
        F(6).inv(),
        F(24).inv(),
        F(120).inv(),
    ];
    for k in 1..6 {
        for i in (k..6).rev() {
            diff[i] = diff[i].sub(diff[i - 1]);
        }
        newton[k] = diff[k].scale(inv_fact[k]);
    }
    // Expand sum_{k=0}^5 newton[k] * prod_{j=0}^{k-1} (T - j)
    let mut c = [EF::ZERO; 6];
    let mut basis = [F::ZERO; 6];
    basis[0] = F::ONE;
    for k in 0..6 {
        for d in 0..=k {
            c[d] = c[d].add(newton[k].scale(basis[d]));
        }
        if k < 5 {
            // basis *= (T - k)
            let fk = F(k as u64);
            let mut next = [F::ZERO; 6];
            for d in 0..=k {
                next[d + 1] = next[d + 1].add(basis[d]);
                next[d] = next[d].sub(basis[d].mul(fk));
            }
            basis = next;
        }
    }
    c
}

/// Interpolate degree-2 polynomial from evaluations at T = 0, 1, 2 into monomial coeffs [c0, c1, c2].
#[inline(always)]
fn interp_deg2(y0: EF, y1: EF, y2: EF) -> [EF; 3] {
    let c0 = y0;
    let c2 = y0.sub(y1.add(y1)).add(y2).scale(F(INV_2));
    let c1 = y1.sub(c0).sub(c2);
    [c0, c1, c2]
}

/// Precompute 2^k-th roots of unity inverses for folding.
fn fold_leaf_base(leaf: &[F; LEAF0_ELEMS], leaf_idx: usize, alphas: &[EF; K0]) -> EF {
    let w24_inv = F::two_adic_generator(LOG_N0).inv();
    let mut y_base_inv = w24_inv.pow(leaf_idx as u64);

    // Step 0: base -> EF (16 pairs)
    let w5_inv = F::two_adic_generator(5).inv();
    let half_alpha0 = alphas[0].scale(F(INV_2)).scale(y_base_inv);
    let mut cur = [EF::ZERO; 16];
    for m in 0..16 {
        let v0 = leaf[2 * m];
        let v1 = leaf[2 * m + 1];
        let sum_h = v0.add(v1).mul(F(INV_2));
        let diff = v0.sub(v1);
        let rot = w5_inv.pow(bitrev(m, 4) as u64);
        cur[m] = half_alpha0.scale(diff.mul(rot)).add_base(sum_h);
    }
    y_base_inv = y_base_inv.square();

    // Steps 1..4: EF -> EF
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

fn fold_leaf_ef(leaf: &[EF; LEAF1_ELEMS], leaf_idx: usize, alphas: &[EF; K1]) -> EF {
    let w23_inv = F::two_adic_generator(LOG_N1).inv();
    let g1_inv = F(G1_SHIFT).inv();
    let mut y_base_inv = g1_inv.mul(w23_inv.pow(leaf_idx as u64));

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

/// Evaluate analytic w0(z) at z in F_{p^3}^{15}.
pub fn eval_w0(
    z: &[EF; M0],
    r: &[EF; 10],
    r_prime: &[EF; 10],
    gamma_col: EF,
    beta_sh: EF,
    eta: EF,
) -> EF {
    let z_row: [EF; 10] = z[0..10].try_into().unwrap();
    let one_m_z14 = EF::ONE.sub(z[14]);

    // colW_gamma(z[10..14]) = prod_{b=0}^3 ((1 - z[10+b]) + gamma^(2^b) * z[10+b])
    let mut col_w_gamma = EF::ONE;
    let mut gp = gamma_col;
    for b in 0..4 {
        let zb = z[10 + b];
        col_w_gamma = col_w_gamma.mul(EF::ONE.sub(zb).add(gp.mul(zb)));
        gp = gp.square();
    }

    // colW_beta(z[10..14]) = (1 - z[13]) * prod_{b=0}^2 ((1 - z[10+b]) + beta^(2^b) * z[10+b])
    let mut col_w_beta = EF::ONE.sub(z[13]);
    let mut bp = beta_sh;
    for b in 0..3 {
        let zb = z[10 + b];
        col_w_beta = col_w_beta.mul(EF::ONE.sub(zb).add(bp.mul(zb)));
        bp = bp.square();
    }

    let eq_r_z = eval_eq(r, &z_row);
    let eq_rp_z = eval_eq(r_prime, &z_row);

    let wit_part = one_m_z14.mul(
        eq_r_z.mul(col_w_gamma).add(eta.mul(eq_rp_z.mul(col_w_beta))),
    );

    // Mask part on half=1 (z[14] = 1, col = 0,1,2 -> lanes 1, u, u^2)
    let w_lane = z[14]
        .mul(EF::ONE.sub(z[12]))
        .mul(EF::ONE.sub(z[13]))
        .mul(
            EF::ONE.sub(z[10]).mul(EF::ONE.sub(z[11]))
                .add(EF::U.mul(z[10]).mul(EF::ONE.sub(z[11])))
                .add(EF::U2.mul(EF::ONE.sub(z[10])).mul(z[11])),
        );

    let hi_zero = EF::ONE.sub(z[7]).mul(EF::ONE.sub(z[8])).mul(EF::ONE.sub(z[9]));
    let eq6 = build_eq_table(&z[0..6]);

    let eta2 = eta.square();
    let eta3 = eta2.mul(eta);
    let eta4 = eta3.mul(eta);
    let eta5 = eta4.mul(eta);

    // ZC mask: row k in 0..51 (z[6] = 0)
    let mut zc_acc = eq6[0].mul(eta2.scale(F(1024)).add(eta3));
    let mut k = 1usize;
    for i in 0..10 {
        let mut rp = r[i];
        for _d in 1..=5 {
            let coeff = eta2.scale(F(512)).add(eta3.mul(rp));
            zc_acc = zc_acc.add(eq6[k].mul(coeff));
            rp = rp.mul(r[i]);
            k += 1;
        }
    }

    // SH mask: row 64 + k, k in 0..21 (z[6] = 1)
    let mut sh_acc = eq6[0].mul(eta4.scale(F(1024)).add(eta5));
    let mut ks = 1usize;
    for i in 0..10 {
        let r1 = r_prime[i];
        let r2 = r1.square();
        sh_acc = sh_acc.add(eq6[ks].mul(eta4.scale(F(512)).add(eta5.mul(r1))));
        sh_acc = sh_acc.add(eq6[ks + 1].mul(eta4.scale(F(512)).add(eta5.mul(r2))));
        ks += 2;
    }

    let mask_part = w_lane.mul(hi_zero).mul(
        EF::ONE.sub(z[6]).mul(zc_acc).add(z[6].mul(sh_acc)),
    );

    wit_part.add(mask_part)
}

fn eval_libra_zc(a: &[EF; 51], r: &[EF; 10]) -> EF {
    let mut acc = a[0];
    let mut k = 1;
    for i in 0..10 {
        let mut pw = r[i];
        for _d in 1..=5 {
            acc = acc.add(a[k].mul(pw));
            pw = pw.mul(r[i]);
            k += 1;
        }
    }
    acc
}

fn eval_libra_sh(b: &[EF; 21], rp: &[EF; 10]) -> EF {
    let mut acc = b[0];
    let mut k = 1;
    for i in 0..10 {
        acc = acc.add(b[k].mul(rp[i])).add(b[k + 1].mul(rp[i].square()));
        k += 2;
    }
    acc
}

/// Evaluate a single base-field coset FFT for Tree 0 and extract leaf bytes for all q in 0..1024.
fn build_tree0(f0_mono: &[F], zk_seed: u64) -> MerkleTree {
    let n_cosets = 1usize << LB0; // 512
    let coset_len = 1usize << M0; // 32768
    let tw = precompute_twiddles(M0);
    let w24 = F::two_adic_generator(LOG_N0);

    let mut leaf_hashes = vec![[0u8; 32]; 1 << TREE0_H];
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let cosets_per_thread = (n_cosets + n_threads - 1) / n_threads;

    // Collect (coset_idx, Vec<[u8; 32]>) per thread to avoid shared mutable aliasing
    let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * cosets_per_thread;
            let end = (start + cosets_per_thread).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![F::ZERO; coset_len];
                let mut local = Vec::with_capacity(end - start);
                let mut leaf_bytes = [0u8; LEAF0_ELEMS * 8 + SALT_BYTES];
                let mut shift = w24.pow(start as u64);
                for k in start..end {
                    eval_coset_base(f0_mono, M0, shift, tw_ref, &mut buf);
                    let mut hashes_k = vec![[0u8; 32]; 1024];
                    for q in 0..1024 {
                        let leaf_idx = (q << LB0) | k;
                        for pos in 0..LEAF0_ELEMS {
                            let j = bitrev(pos, K0);
                            let v = buf[q + (j << 10)];
                            leaf_bytes[8 * pos..8 * pos + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        let salt = leaf_salt(zk_seed, 0, leaf_idx);
                        leaf_bytes[LEAF0_ELEMS * 8..].copy_from_slice(&salt);
                        hashes_k[q] = hash_leaf(&leaf_bytes);
                    }
                    local.push((k, hashes_k));
                    shift = shift.mul(w24);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (k, hashes_k) in batch {
            for q in 0..1024 {
                leaf_hashes[(q << LB0) | k] = hashes_k[q];
            }
        }
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree0_leaf(f0_mono: &[F], zk_seed: u64, leaf_idx: usize, tw15: &[F]) -> ([F; LEAF0_ELEMS], [u8; SALT_BYTES]) {
    let k = leaf_idx & ((1 << LB0) - 1);
    let q = leaf_idx >> LB0;
    let w24 = F::two_adic_generator(LOG_N0);
    let shift = w24.pow(k as u64);
    let mut buf = vec![F::ZERO; 1 << M0];
    eval_coset_base(f0_mono, M0, shift, tw15, &mut buf);
    let mut vals = [F::ZERO; LEAF0_ELEMS];
    for pos in 0..LEAF0_ELEMS {
        let j = bitrev(pos, K0);
        vals[pos] = buf[q + (j << 10)];
    }
    (vals, leaf_salt(zk_seed, 0, leaf_idx))
}

fn build_tree1(f1_mono: &[EF], zk_seed: u64) -> MerkleTree {
    let n_cosets = 1usize << LB1; // 8192
    let coset_len = 1usize << M1; // 1024
    let tw = precompute_twiddles(M1);
    let w23 = F::two_adic_generator(LOG_N1);
    let g1 = F(G1_SHIFT);

    let mut leaf_hashes = vec![[0u8; 32]; 1 << TREE1_H];
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let cosets_per_thread = (n_cosets + n_threads - 1) / n_threads;

    let results: Vec<Vec<(usize, Vec<[u8; 32]>)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for t in 0..n_threads {
            let start = t * cosets_per_thread;
            let end = (start + cosets_per_thread).min(n_cosets);
            if start >= end { continue; }
            let tw_ref = &tw;
            handles.push(s.spawn(move || {
                let mut buf = vec![EF::ZERO; coset_len];
                let mut local = Vec::with_capacity(end - start);
                let mut leaf_bytes = [0u8; LEAF1_ELEMS * 24 + SALT_BYTES];
                let mut shift = g1.mul(w23.pow(start as u64));
                for k in start..end {
                    eval_coset_ef(f1_mono, M1, shift, tw_ref, &mut buf);
                    let mut hashes_k = vec![[0u8; 32]; 128];
                    for q in 0..128 {
                        let leaf_idx = (q << LB1) | k;
                        for pos in 0..LEAF1_ELEMS {
                            let j = bitrev(pos, K1);
                            let v = buf[q + (j << 7)];
                            leaf_bytes[24 * pos..24 * pos + 24].copy_from_slice(&v.to_le_bytes());
                        }
                        let salt = leaf_salt(zk_seed, 1, leaf_idx);
                        leaf_bytes[LEAF1_ELEMS * 24..].copy_from_slice(&salt);
                        hashes_k[q] = hash_leaf(&leaf_bytes);
                    }
                    local.push((k, hashes_k));
                    shift = shift.mul(w23);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    for batch in results {
        for (k, hashes_k) in batch {
            for q in 0..128 {
                leaf_hashes[(q << LB1) | k] = hashes_k[q];
            }
        }
    }
    MerkleTree::from_leaf_hashes(leaf_hashes)
}

fn open_tree1_leaf(f1_mono: &[EF], zk_seed: u64, leaf_idx: usize, tw10: &[F]) -> ([EF; LEAF1_ELEMS], [u8; SALT_BYTES]) {
    let k = leaf_idx & ((1 << LB1) - 1);
    let q = leaf_idx >> LB1;
    let w23 = F::two_adic_generator(LOG_N1);
    let shift = F(G1_SHIFT).mul(w23.pow(k as u64));
    let mut buf = vec![EF::ZERO; 1 << M1];
    eval_coset_ef(f1_mono, M1, shift, tw10, &mut buf);
    let mut vals = [EF::ZERO; LEAF1_ELEMS];
    for pos in 0..LEAF1_ELEMS {
        let j = bitrev(pos, K1);
        vals[pos] = buf[q + (j << 7)];
    }
    (vals, leaf_salt(zk_seed, 1, leaf_idx))
}

/// Complete serialized `whir-m1-v1` proof + byte-section breakdown.
#[derive(Clone, Debug)]
pub struct ProofStats {
    pub total_bytes: usize,
    pub sib0_count: usize,
    pub sib1_count: usize,
    pub unique_q0: usize,
    pub unique_q1: usize,
    pub header_and_outer_bytes: usize,
    pub whir_meta_bytes: usize,
    pub final_poly_bytes: usize,
    pub tree0_bytes: usize,
    pub tree1_bytes: usize,
}

pub fn prove_m1(
    trace: &[F],
    pub_in: &PublicInputs,
    zk_seed: u64,
    cfg: WhirConfig,
) -> (Vec<u8>, ProofStats) {
    assert_eq!(trace.len(), N_COLS * N_ROWS);

    // 1. Build stacked 15-var base MLE f0_evals[0..32768]
    let mut f0_evals = vec![F::ZERO; 1 << M0];
    f0_evals[0..16384].copy_from_slice(trace);
    fill_randomizer(zk_seed, &mut f0_evals[16384..32768]);

    // Extract Libra mask polynomials directly from half=1 slots
    let mut a_zc = [EF::ZERO; 51];
    for k in 0..51 {
        a_zc[k] = EF([
            f0_evals[16384 + (0 << 10) + k],
            f0_evals[16384 + (1 << 10) + k],
            f0_evals[16384 + (2 << 10) + k],
        ]);
    }
    let mut b_sh = [EF::ZERO; 21];
    for k in 0..21 {
        b_sh[k] = EF([
            f0_evals[16384 + (0 << 10) + 64 + k],
            f0_evals[16384 + (1 << 10) + 64 + k],
            f0_evals[16384 + (2 << 10) + 64 + k],
        ]);
    }

    // Mobius transform to monomials & commit Tree 0
    let mut f0_mono = f0_evals.clone();
    evals_to_monomials_base(&mut f0_mono, M0);
    let tree0 = build_tree0(&f0_mono, zk_seed);
    let rt0 = tree0.root();

    let mut proof = Vec::with_capacity(35_000);
    let mut tr = Transcript::new();
    tr.observe_base_slice(&pub_in.to_lanes());

    // Emit rt0
    proof.extend_from_slice(&rt0);
    tr.observe_bytes(&rt0);

    // 2. Outer Zerocheck (10 rounds, deg 5) with Libra mask
    let mut h_zc = a_zc[0].scale(F(1024));
    for k in 1..51 {
        h_zc = h_zc.add(a_zc[k].scale(F(512)));
    }
    proof.extend_from_slice(&h_zc.to_le_bytes());
    tr.observe_ef(h_zc);

    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; 10];
    for i in 0..10 {
        tau[i] = tr.squeeze_ef();
    }
    let rho_zc = tr.squeeze_ef();

    // Prepare folded tables for Zerocheck
    let mut eq_tau = build_eq_table(&tau);
    let mut s_cur: Vec<Vec<EF>> = (0..8)
        .map(|c| (0..N_ROWS).map(|row| EF::from_base(trace[c * N_ROWS + row])).collect())
        .collect();
    let mut u_cur: Vec<Vec<EF>> = (0..8)
        .map(|c| (0..N_ROWS).map(|row| EF::from_base(trace[(8 + c) * N_ROWS + row])).collect())
        .collect();
    let mut sn_cur: Vec<Vec<EF>> = (0..8)
        .map(|c| (0..N_ROWS).map(|row| EF::from_base(trace[c * N_ROWS + ((row + 1) & 1023)])).collect())
        .collect();

    // Precompute periodic & slot selector tables over 1024 rows
    let ptab = periodic_table();
    let mut p_cur: Vec<Vec<EF>> = (0..11)
        .map(|c| (0..N_ROWS).map(|row| EF::from_base(ptab[c][row & 31])).collect())
        .collect();
    let mut l_cur: Vec<EF> = (0..N_ROWS).map(|row| if (row & 31) == 0 { EF::ONE } else { EF::ZERO }).collect();
    let mut z_cur: Vec<EF> = (0..N_ROWS).map(|row| if (row >> 5) == 0 { EF::ONE } else { EF::ZERO }).collect();
    let mut last_slot_cur: Vec<EF> = (0..N_ROWS).map(|row| if (row >> 5) == 31 { EF::ONE } else { EF::ZERO }).collect();

    let mut r_zc = [EF::ZERO; 10];
    let mut zc_claim = rho_zc.mul(h_zc);
    let mut libra_past = a_zc[0];

    for round in 0..10 {
        let half = 1usize << (9 - round);
        let mut evals6 = [EF::ZERO; 6];
        let t_vals = [F(0), F(1), F(2), F(3), F(4), F(5)];

        // Sum future libra terms
        let mut future_sum = EF::ZERO;
        if round < 9 {
            for j in (round + 1)..10 {
                for d in 0..5 {
                    future_sum = future_sum.add(a_zc[1 + 5 * j + d]);
                }
            }
            future_sum = future_sum.scale(F(1u64 << (8 - round)));
        }
        let past_scaled = libra_past.scale(F(1u64 << (9 - round)));

        for (ti, &tv) in t_vals.iter().enumerate() {
            let mut sum = EF::ZERO;
            for b in 0..half {
                let i0 = 2 * b;
                let i1 = i0 + 1;
                let lerp = |arr: &[EF]| -> EF { arr[i0].add(arr[i1].sub(arr[i0]).scale(tv)) };

                let eq_v = lerp(&eq_tau);
                let f_sel = lerp(&p_cur[8]);
                let pt_sel = lerp(&p_cur[9]);
                let c_sel = lerp(&p_cur[10]);
                let l_sel = lerp(&l_cur);
                let z_sel = lerp(&z_cur);
                let last_sl = lerp(&last_slot_cur);

                let is_first = l_sel.mul(z_sel);
                let is_last = c_sel.mul(last_sl);
                let c_not_last = c_sel.mul(EF::ONE.sub(last_sl));
                let c_z = c_sel.mul(z_sel);

                let mut s_v = [EF::ZERO; 8];
                let mut u_v = [EF::ZERO; 8];
                let mut sn_v = [EF::ZERO; 8];
                let mut x_v = [EF::ZERO; 8];
                let mut u2x_v = [EF::ZERO; 8];
                for i in 0..8 {
                    s_v[i] = lerp(&s_cur[i]);
                    u_v[i] = lerp(&u_cur[i]);
                    sn_v[i] = lerp(&sn_cur[i]);
                    let rc_v = lerp(&p_cur[i]);
                    x_v[i] = s_v[i].add(rc_v);
                    u2x_v[i] = u_v[i].square().mul(x_v[i]);
                }

                let mut acc = EF::ZERO;
                let mut push = |c: EF| { acc = acc.mul(alpha_air).add(c); };

                // A_0..7
                let sigma0 = f_sel.add(pt_sel);
                for i in 0..8 {
                    let sig = if i == 0 { sigma0 } else { f_sel };
                    let x3 = x_v[i].square().mul(x_v[i]);
                    push(sig.mul(u_v[i].sub(x3)));
                }
                // B_0..7
                let tau_mid = pt_sel.add(l_sel);
                let tau_hi = tau_mid.add(c_sel);
                for i in 0..8 {
                    let tau_i = if i == 0 { l_sel } else if i <= 4 { tau_mid } else { tau_hi };
                    push(tau_i.mul(u_v[i]));
                }
                // C_0..7
                let one_m_c = EF::ONE.sub(c_sel);
                let mut pt_sum = u2x_v[0];
                for i in 1..8 { pt_sum = pt_sum.add(s_v[i]); }
                for j in 0..8 {
                    let mut me_f = EF::ZERO;
                    let mut me_l = EF::ZERO;
                    for i in 0..8 {
                        let m = crate::poseidon2::me_entry(j, i);
                        me_f = me_f.add(u2x_v[i].scale(m));
                        me_l = me_l.add(s_v[i].scale(m));
                    }
                    let pt_lane = if j == 0 { u2x_v[0] } else { s_v[j] };
                    let mi_j = pt_lane.scale(F(crate::poseidon2::MATRIX_DIAG_8[j])).add(pt_sum);
                    let rhs = f_sel.mul(me_f).add(pt_sel.mul(mi_j)).add(l_sel.mul(me_l));
                    push(one_m_c.mul(sn_v[j]).sub(rhs));
                }
                // D_0..7
                for j in 0..8 {
                    let wj = if j < 4 {
                        s_v[j].add(u_v[4].mul(u_v[j].sub(s_v[j])))
                    } else {
                        u_v[j - 4].add(u_v[4].mul(s_v[j - 4].sub(u_v[j - 4])))
                    };
                    push(c_not_last.mul(sn_v[j].sub(wj)));
                }
                // E, F2
                push(c_sel.mul(u_v[4]).mul(u_v[4].sub(EF::ONE)));
                push(c_z.mul(u_v[4]));
                // G_0..3
                for k in 0..4 {
                    push(is_first.mul(s_v[4 + k].sub(EF::from_base(crate::poseidon2::IV_NF[k]))));
                }
                // H_0..3
                for j in 0..4 {
                    push(c_z.mul(s_v[j].sub(EF::from_base(pub_in.nf[j]))));
                }
                // I_0..3
                for j in 0..4 {
                    push(is_last.mul(s_v[j].sub(EF::from_base(pub_in.root[j]))));
                }
                // J_0..4
                for i in 0..5 {
                    push(is_last.mul(u_v[i]));
                }

                sum = sum.add(eq_v.mul(acc));
            }

            // Add Libra mask contribution at T = tv
            let mut cur_t = EF::ZERO;
            let mut t_pow = tv;
            for d in 0..5 {
                cur_t = cur_t.add(a_zc[1 + 5 * round + d].scale(t_pow));
                t_pow = t_pow.mul(tv);
            }
            let mask_val = past_scaled.add(future_sum).add(cur_t.scale(F(1u64 << (9 - round))));
            evals6[ti] = sum.add(rho_zc.mul(mask_val));
        }

        debug_assert_eq!(evals6[0].add(evals6[1]), zc_claim, "ZC sumcheck round {} sum mismatch", round);
        let coeffs = interp_deg5(&evals6);
        let send = [coeffs[0], coeffs[2], coeffs[3], coeffs[4], coeffs[5]];
        for &c in &send {
            proof.extend_from_slice(&c.to_le_bytes());
        }
        tr.observe_efs(&send);

        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&coeffs, ri);

        // Update libra_past
        let mut r_pow = ri;
        for d in 0..5 {
            libra_past = libra_past.add(a_zc[1 + 5 * round + d].mul(r_pow));
            r_pow = r_pow.mul(ri);
        }

        // Fold tables
        let fold_tbl = |tbl: &mut Vec<EF>| {
            for b in 0..half {
                tbl[b] = tbl[2 * b].add(ri.mul(tbl[2 * b + 1].sub(tbl[2 * b])));
            }
            tbl.truncate(half);
        };
        fold_tbl(&mut eq_tau);
        for c in 0..8 { fold_tbl(&mut s_cur[c]); fold_tbl(&mut u_cur[c]); fold_tbl(&mut sn_cur[c]); }
        for c in 0..11 { fold_tbl(&mut p_cur[c]); }
        fold_tbl(&mut l_cur);
        fold_tbl(&mut z_cur);
        fold_tbl(&mut last_slot_cur);
    }

    let mut s_eval = [EF::ZERO; 8];
    let mut u_eval = [EF::ZERO; 8];
    let mut sn_eval = [EF::ZERO; 8];
    for i in 0..8 {
        s_eval[i] = s_cur[i][0];
        u_eval[i] = u_cur[i][0];
        sn_eval[i] = sn_cur[i][0];
    }
    let v_g_zc = eval_libra_zc(&a_zc, &r_zc);
    debug_assert_eq!(v_g_zc, libra_past);

    // Emit 24 outer evals + v_g_zc
    let mut outer_obs = Vec::with_capacity(25);
    outer_obs.extend_from_slice(&s_eval);
    outer_obs.extend_from_slice(&u_eval);
    outer_obs.extend_from_slice(&sn_eval);
    outer_obs.push(v_g_zc);
    for &v in &outer_obs {
        proof.extend_from_slice(&v.to_le_bytes());
    }
    tr.observe_efs(&outer_obs);

    // Prover self-check of Zerocheck terminal equation
    let air_v = eval_m1_air_folded(&r_zc, &s_eval, &u_eval, &sn_eval, &pub_in.root, &pub_in.nf, alpha_air);
    debug_assert_eq!(zc_claim, eval_eq(&tau, &r_zc).mul(air_v).add(rho_zc.mul(v_g_zc)));

    // 3. Outer Shift Sumcheck (10 rounds, deg 2) with Libra mask
    let mut h_sh = b_sh[0].scale(F(1024));
    for k in 1..21 {
        h_sh = h_sh.add(b_sh[k].scale(F(512)));
    }
    proof.extend_from_slice(&h_sh.to_le_bytes());
    tr.observe_ef(h_sh);

    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..8 {
        sh_target = sh_target.add(bp.mul(sn_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));

    let eq_r = build_eq_table(&r_zc);
    let mut next_tbl: Vec<EF> = (0..N_ROWS).map(|y| eq_r[(y + N_ROWS - 1) & (N_ROWS - 1)]).collect();
    let mut s_comb: Vec<EF> = (0..N_ROWS).map(|y| {
        let mut acc = EF::ZERO;
        let mut p = EF::ONE;
        for j in 0..8 {
            acc = acc.add(p.scale(trace[j * N_ROWS + y]));
            p = p.mul(beta_sh);
        }
        acc
    }).collect();

    let mut r_prime = [EF::ZERO; 10];
    let mut sh_libra_past = b_sh[0];
    for round in 0..10 {
        let half = 1usize << (9 - round);
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let n0 = next_tbl[2 * b];
            let n1 = next_tbl[2 * b + 1];
            let s0 = s_comb[2 * b];
            let s1 = s_comb[2 * b + 1];
            y0 = y0.add(n0.mul(s0));
            y1 = y1.add(n1.mul(s1));
            let n2 = n1.add(n1).sub(n0);
            let s2 = s1.add(s1).sub(s0);
            y2 = y2.add(n2.mul(s2));
        }

        let mut future_sum = EF::ZERO;
        if round < 9 {
            for j in (round + 1)..10 {
                future_sum = future_sum.add(b_sh[1 + 2 * j]).add(b_sh[1 + 2 * j + 1]);
            }
            future_sum = future_sum.scale(F(1u64 << (8 - round)));
        }
        let scale_half = F(1u64 << (9 - round));
        let past_scaled = sh_libra_past.scale(scale_half);
        let b1 = b_sh[1 + 2 * round];
        let b2 = b_sh[1 + 2 * round + 1];

        let m0 = past_scaled.add(future_sum);
        let m1 = m0.add(b1.add(b2).scale(scale_half));
        let m2 = m0.add(b1.scale(F(2)).add(b2.scale(F(4))).scale(scale_half));

        let tot0 = y0.add(rho_sh.mul(m0));
        let tot1 = y1.add(rho_sh.mul(m1));
        let tot2 = y2.add(rho_sh.mul(m2));
        debug_assert_eq!(tot0.add(tot1), sh_claim, "SH sumcheck round {} sum mismatch", round);

        let coeffs = interp_deg2(tot0, tot1, tot2);
        let send = [coeffs[0], coeffs[2]];
        for &c in &send { proof.extend_from_slice(&c.to_le_bytes()); }
        tr.observe_efs(&send);

        let rpi = tr.squeeze_ef();
        r_prime[round] = rpi;
        sh_claim = coeffs[0].add(rpi.mul(coeffs[1].add(rpi.mul(coeffs[2]))));
        sh_libra_past = sh_libra_past.add(b1.mul(rpi)).add(b2.mul(rpi.square()));

        for b in 0..half {
            next_tbl[b] = next_tbl[2 * b].add(rpi.mul(next_tbl[2 * b + 1].sub(next_tbl[2 * b])));
            s_comb[b] = s_comb[2 * b].add(rpi.mul(s_comb[2 * b + 1].sub(s_comb[2 * b])));
        }
        next_tbl.truncate(half);
        s_comb.truncate(half);
    }

    let sigma_shift = s_comb[0];
    let v_g_sh = eval_libra_sh(&b_sh, &r_prime);
    debug_assert_eq!(sh_claim, eval_next_mle(&r_zc, &r_prime).mul(sigma_shift).add(rho_sh.mul(v_g_sh)));

    proof.extend_from_slice(&sigma_shift.to_le_bytes());
    proof.extend_from_slice(&v_g_sh.to_le_bytes());
    tr.observe_efs(&[sigma_shift, v_g_sh]);

    let header_and_outer_bytes = proof.len();

    // 4. Combine all outer claims into ONE WHIR initial claim <w0, f0> = sigma0
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..8 {
        sigma_loc = sigma_loc.add(gp.mul(s_eval[c]));
        gp = gp.mul(gamma_col);
    }
    for c in 0..8 {
        sigma_loc = sigma_loc.add(gp.mul(u_eval[c]));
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

    // Build initial weight table w_cur[0..32768]
    let eq_rp = build_eq_table(&r_prime);
    let mut w_cur = vec![EF::ZERO; 1 << M0];
    let mut gp = EF::ONE;
    let mut bp = EF::ONE;
    for col in 0..16 {
        let base_idx = col << 10;
        for row in 0..N_ROWS {
            let mut v = gp.mul(eq_r[row]);
            if col < 8 {
                v = v.add(eta.mul(bp.mul(eq_rp[row])));
            }
            w_cur[base_idx + row] = v;
        }
        gp = gp.mul(gamma_col);
        if col < 8 { bp = bp.mul(beta_sh); }
    }
    let lane_basis = [EF::ONE, EF::U, EF::U2];
    // ZC mask weights
    for lane in 0..3 {
        w_cur[16384 + (lane << 10)] = eta2.scale(F(1024)).add(eta3).mul(lane_basis[lane]);
    }
    let mut k = 1usize;
    for i in 0..10 {
        let mut pw = r_zc[i];
        for _d in 1..=5 {
            let coeff = eta2.scale(F(512)).add(eta3.mul(pw));
            for lane in 0..3 {
                w_cur[16384 + (lane << 10) + k] = coeff.mul(lane_basis[lane]);
            }
            pw = pw.mul(r_zc[i]);
            k += 1;
        }
    }
    // SH mask weights
    for lane in 0..3 {
        w_cur[16384 + (lane << 10) + 64] = eta4.scale(F(1024)).add(eta5).mul(lane_basis[lane]);
    }
    let mut ks = 1usize;
    for i in 0..10 {
        let c1 = eta4.scale(F(512)).add(eta5.mul(r_prime[i]));
        let c2 = eta4.scale(F(512)).add(eta5.mul(r_prime[i].square()));
        for lane in 0..3 {
            w_cur[16384 + (lane << 10) + 64 + ks] = c1.mul(lane_basis[lane]);
            w_cur[16384 + (lane << 10) + 64 + ks + 1] = c2.mul(lane_basis[lane]);
        }
        ks += 2;
    }

    let mut f_cur: Vec<EF> = f0_evals.iter().map(|&x| EF::from_base(x)).collect();
    #[cfg(debug_assertions)]
    {
        let mut chk = EF::ZERO;
        for i in 0..(1 << M0) { chk = chk.add(w_cur[i].mul(f_cur[i])); }
        assert_eq!(chk, whir_claim, "initial WHIR inner product mismatch");
    }

    // 5. WHIR Round 0 Folding Sumcheck (k0 = 5 rounds)
    let mut alphas0 = [EF::ZERO; K0];
    for j in 0..K0 {
        let half = f_cur.len() / 2;
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let w0v = w_cur[2 * b];
            let w1v = w_cur[2 * b + 1];
            let f0v = f_cur[2 * b];
            let f1v = f_cur[2 * b + 1];
            y0 = y0.add(w0v.mul(f0v));
            y1 = y1.add(w1v.mul(f1v));
            let w2v = w1v.add(w1v).sub(w0v);
            let f2v = f1v.add(f1v).sub(f0v);
            y2 = y2.add(w2v.mul(f2v));
        }
        debug_assert_eq!(y0.add(y1), whir_claim, "WHIR R0 sc round {} mismatch", j);
        let coeffs = interp_deg2(y0, y1, y2);
        let send = [coeffs[0], coeffs[2]];
        for &c in &send { proof.extend_from_slice(&c.to_le_bytes()); }
        tr.observe_efs(&send);

        if cfg.fold_pow[0] > 0 {
            let nonce = tr.grind_pow(cfg.fold_pow[0]);
            proof.extend_from_slice(&nonce.to_le_bytes());
        }
        let a = tr.squeeze_ef();
        alphas0[j] = a;
        whir_claim = coeffs[0].add(a.mul(coeffs[1].add(a.mul(coeffs[2]))));

        for b in 0..half {
            w_cur[b] = w_cur[2 * b].add(a.mul(w_cur[2 * b + 1].sub(w_cur[2 * b])));
            f_cur[b] = f_cur[2 * b].add(a.mul(f_cur[2 * b + 1].sub(f_cur[2 * b])));
        }
        w_cur.truncate(half);
        f_cur.truncate(half);
    }

    // 6. Commit Tree 1 on folded 10-var polynomial f1
    let mut f1_mono = f_cur.clone();
    evals_to_monomials_ef(&mut f1_mono, M1);
    let tree1 = build_tree1(&f1_mono, zk_seed);
    let rt1 = tree1.root();
    proof.extend_from_slice(&rt1);
    tr.observe_bytes(&rt1);

    // 7. OOD Sample (s0 = 1)
    let z_ood = tr.squeeze_ef();
    let y_ood = eval_poly_ef(&f1_mono, z_ood);
    proof.extend_from_slice(&y_ood.to_le_bytes());
    tr.observe_ef(y_ood);

    // 8. Tree 0 Shift Queries (t0 = 23)
    if cfg.query_pow[0] > 0 {
        let nonce = tr.grind_pow(cfg.query_pow[0]);
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let raw_q0 = tr.squeeze_queries(Q0, (1u32 << TREE0_H) - 1);
    let mut q0_unique = raw_q0;
    q0_unique.sort_unstable();
    q0_unique.dedup();

    let tw15 = precompute_twiddles(M0);
    let w19 = F::two_adic_generator(TREE0_H);
    let mut tree0_leaves = Vec::with_capacity(q0_unique.len());
    let mut tree0_folded = Vec::with_capacity(q0_unique.len());
    for &idx in &q0_unique {
        let (leaf_vals, salt) = open_tree0_leaf(&f0_mono, zk_seed, idx, &tw15);
        let folded = fold_leaf_base(&leaf_vals, idx, &alphas0);
        let z_r = w19.pow(idx as u64);
        debug_assert_eq!(folded, eval_poly_at_base(&f1_mono, z_r), "Tree0 fold != f1(z_r)");
        tree0_leaves.push((leaf_vals, salt));
        tree0_folded.push((z_r, folded));
    }
    let sib0 = tree0.open_pruned(&q0_unique);

    // 9. Combine claims on f1 with gamma_1
    let gamma1 = tr.squeeze_ef();
    let mut gp1 = gamma1;
    whir_claim = whir_claim.add(gp1.mul(y_ood));
    let eq_ood = build_eq_table(&pow_vec_ef(z_ood, M1));
    for i in 0..(1 << M1) {
        w_cur[i] = w_cur[i].add(gp1.mul(eq_ood[i]));
    }
    for &(z_r, v_r) in &tree0_folded {
        gp1 = gp1.mul(gamma1);
        whir_claim = whir_claim.add(gp1.mul(v_r));
        let eq_zr = build_eq_table(&pow_vec_base(z_r, M1));
        for i in 0..(1 << M1) {
            w_cur[i] = w_cur[i].add(gp1.mul(eq_zr[i]));
        }
    }

    // 10. WHIR Round 1 Folding Sumcheck (k1 = 3 rounds)
    let mut alphas1 = [EF::ZERO; K1];
    for j in 0..K1 {
        let half = f_cur.len() / 2;
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let w0v = w_cur[2 * b];
            let w1v = w_cur[2 * b + 1];
            let f0v = f_cur[2 * b];
            let f1v = f_cur[2 * b + 1];
            y0 = y0.add(w0v.mul(f0v));
            y1 = y1.add(w1v.mul(f1v));
            let w2v = w1v.add(w1v).sub(w0v);
            let f2v = f1v.add(f1v).sub(f0v);
            y2 = y2.add(w2v.mul(f2v));
        }
        debug_assert_eq!(y0.add(y1), whir_claim, "WHIR R1 sc round {} mismatch", j);
        let coeffs = interp_deg2(y0, y1, y2);
        let send = [coeffs[0], coeffs[2]];
        for &c in &send { proof.extend_from_slice(&c.to_le_bytes()); }
        tr.observe_efs(&send);

        if cfg.fold_pow[1] > 0 {
            let nonce = tr.grind_pow(cfg.fold_pow[1]);
            proof.extend_from_slice(&nonce.to_le_bytes());
        }
        let a = tr.squeeze_ef();
        alphas1[j] = a;
        whir_claim = coeffs[0].add(a.mul(coeffs[1].add(a.mul(coeffs[2]))));

        for b in 0..half {
            w_cur[b] = w_cur[2 * b].add(a.mul(w_cur[2 * b + 1].sub(w_cur[2 * b])));
            f_cur[b] = f_cur[2 * b].add(a.mul(f_cur[2 * b + 1].sub(f_cur[2 * b])));
        }
        w_cur.truncate(half);
        f_cur.truncate(half);
    }

    let whir_meta_end = proof.len();

    // 11. Emit Final Polynomial (128 monomial EF coeffs = 3,072 B)
    let mut a_final = f_cur.clone();
    evals_to_monomials_ef(&mut a_final, M_FINAL);
    for &c in &a_final {
        proof.extend_from_slice(&c.to_le_bytes());
    }
    tr.observe_efs(&a_final);
    let final_poly_bytes = a_final.len() * 24;

    // 12. Final 7-round Sumcheck (no PoW)
    for _j in 0..M_FINAL {
        let half = f_cur.len() / 2;
        let mut y0 = EF::ZERO;
        let mut y1 = EF::ZERO;
        let mut y2 = EF::ZERO;
        for b in 0..half {
            let w0v = w_cur[2 * b];
            let w1v = w_cur[2 * b + 1];
            let f0v = f_cur[2 * b];
            let f1v = f_cur[2 * b + 1];
            y0 = y0.add(w0v.mul(f0v));
            y1 = y1.add(w1v.mul(f1v));
            let w2v = w1v.add(w1v).sub(w0v);
            let f2v = f1v.add(f1v).sub(f0v);
            y2 = y2.add(w2v.mul(f2v));
        }
        debug_assert_eq!(y0.add(y1), whir_claim);
        let coeffs = interp_deg2(y0, y1, y2);
        let send = [coeffs[0], coeffs[2]];
        for &c in &send { proof.extend_from_slice(&c.to_le_bytes()); }
        tr.observe_efs(&send);

        let a = tr.squeeze_ef();
        whir_claim = coeffs[0].add(a.mul(coeffs[1].add(a.mul(coeffs[2]))));

        for b in 0..half {
            w_cur[b] = w_cur[2 * b].add(a.mul(w_cur[2 * b + 1].sub(w_cur[2 * b])));
            f_cur[b] = f_cur[2 * b].add(a.mul(f_cur[2 * b + 1].sub(f_cur[2 * b])));
        }
        w_cur.truncate(half);
        f_cur.truncate(half);
    }

    // 13. Tree 1 Final Queries (t1 = 16)
    if cfg.query_pow[1] > 0 {
        let nonce = tr.grind_pow(cfg.query_pow[1]);
        proof.extend_from_slice(&nonce.to_le_bytes());
    }
    let raw_q1 = tr.squeeze_queries(Q1, (1u32 << TREE1_H) - 1);
    let mut q1_unique = raw_q1;
    q1_unique.sort_unstable();
    q1_unique.dedup();

    let tw10 = precompute_twiddles(M1);
    let w20 = F::two_adic_generator(TREE1_H);
    let g1_8 = F(G1_SHIFT).pow(1 << K1);
    let mut tree1_leaves = Vec::with_capacity(q1_unique.len());
    for &idx in &q1_unique {
        let (leaf_vals, salt) = open_tree1_leaf(&f1_mono, zk_seed, idx, &tw10);
        let folded = fold_leaf_ef(&leaf_vals, idx, &alphas1);
        let z_p = g1_8.mul(w20.pow(idx as u64));
        debug_assert_eq!(folded, eval_poly_at_base(&a_final, z_p), "Tree1 fold != a_final(z')");
        tree1_leaves.push((leaf_vals, salt));
    }
    let sib1 = tree1.open_pruned(&q1_unique);

    let whir_meta_bytes = (whir_meta_end - header_and_outer_bytes)
        + M_FINAL * 48
        + if cfg.query_pow[1] > 0 { 8 } else { 0 };

    // 14. Append Tree 0 & Tree 1 pruned multiproof openings
    let t0_start = proof.len();
    for (vals, salt) in &tree0_leaves {
        for &v in vals {
            proof.extend_from_slice(&v.to_le_bytes());
        }
        proof.extend_from_slice(salt);
    }
    proof.extend_from_slice(&(sib0.len() as u16).to_le_bytes());
    for s in &sib0 {
        proof.extend_from_slice(s);
    }
    let tree0_bytes = proof.len() - t0_start;

    let t1_start = proof.len();
    for (vals, salt) in &tree1_leaves {
        for &v in vals {
            proof.extend_from_slice(&v.to_le_bytes());
        }
        proof.extend_from_slice(salt);
    }
    proof.extend_from_slice(&(sib1.len() as u16).to_le_bytes());
    for s in &sib1 {
        proof.extend_from_slice(s);
    }
    let tree1_bytes = proof.len() - t1_start;

    let stats = ProofStats {
        total_bytes: proof.len(),
        sib0_count: sib0.len(),
        sib1_count: sib1.len(),
        unique_q0: q0_unique.len(),
        unique_q1: q1_unique.len(),
        header_and_outer_bytes,
        whir_meta_bytes,
        final_poly_bytes,
        tree0_bytes,
        tree1_bytes,
    };
    (proof, stats)
}

/// Completely independent verifier: takes ONLY serialized `proof` bytes, public inputs, and `cfg`.
pub fn verify_m1(proof: &[u8], pub_in: &PublicInputs, cfg: WhirConfig) -> Result<(), String> {
    let mut pos = 0usize;
    let read_bytes = |p: &mut usize, n: usize| -> Result<&[u8], String> {
        if *p + n > proof.len() {
            return Err(format!("proof truncated at offset {} (need {})", *p, n));
        }
        let slice = &proof[*p..*p + n];
        *p += n;
        Ok(slice)
    };
    let read_ef = |p: &mut usize| -> Result<EF, String> {
        let b = read_bytes(p, 24)?;
        EF::from_le_bytes_checked(b).ok_or_else(|| format!("non-canonical EF at offset {}", *p - 24))
    };
    let read_u64 = |p: &mut usize| -> Result<u64, String> {
        let b = read_bytes(p, 8)?;
        Ok(u64::from_le_bytes(b.try_into().unwrap()))
    };
    let read_hash = |p: &mut usize| -> Result<[u8; 32], String> {
        let b = read_bytes(p, 32)?;
        Ok(b.try_into().unwrap())
    };

    // Check public values are canonical (< P)
    for &lane in &pub_in.to_lanes() {
        if lane.0 >= P {
            return Err("non-canonical public input".into());
        }
    }

    let mut tr = Transcript::new();
    tr.observe_base_slice(&pub_in.to_lanes());

    let rt0 = read_hash(&mut pos)?;
    tr.observe_bytes(&rt0);

    // 1. Outer Zerocheck
    let h_zc = read_ef(&mut pos)?;
    tr.observe_ef(h_zc);
    let alpha_air = tr.squeeze_ef();
    let mut tau = [EF::ZERO; 10];
    for i in 0..10 { tau[i] = tr.squeeze_ef(); }
    let rho_zc = tr.squeeze_ef();

    let mut zc_claim = rho_zc.mul(h_zc);
    let mut r_zc = [EF::ZERO; 10];
    for round in 0..10 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        let c3 = read_ef(&mut pos)?;
        let c4 = read_ef(&mut pos)?;
        let c5 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2, c3, c4, c5]);
        let c1 = zc_claim.sub(c0.add(c0)).sub(c2).sub(c3).sub(c4).sub(c5);
        let ri = tr.squeeze_ef();
        r_zc[round] = ri;
        zc_claim = eval_poly_ef(&[c0, c1, c2, c3, c4, c5], ri);
    }

    let mut s_eval = [EF::ZERO; 8];
    let mut u_eval = [EF::ZERO; 8];
    let mut sn_eval = [EF::ZERO; 8];
    for i in 0..8 { s_eval[i] = read_ef(&mut pos)?; }
    for i in 0..8 { u_eval[i] = read_ef(&mut pos)?; }
    for i in 0..8 { sn_eval[i] = read_ef(&mut pos)?; }
    let v_g_zc = read_ef(&mut pos)?;
    let mut outer_obs = Vec::with_capacity(25);
    outer_obs.extend_from_slice(&s_eval);
    outer_obs.extend_from_slice(&u_eval);
    outer_obs.extend_from_slice(&sn_eval);
    outer_obs.push(v_g_zc);
    tr.observe_efs(&outer_obs);

    let air_v = eval_m1_air_folded(&r_zc, &s_eval, &u_eval, &sn_eval, &pub_in.root, &pub_in.nf, alpha_air);
    let expected_zc = eval_eq(&tau, &r_zc).mul(air_v).add(rho_zc.mul(v_g_zc));
    if zc_claim != expected_zc {
        return Err("outer zerocheck terminal check failed".into());
    }

    // 2. Outer Shift Sumcheck
    let h_sh = read_ef(&mut pos)?;
    tr.observe_ef(h_sh);
    let beta_sh = tr.squeeze_ef();
    let rho_sh = tr.squeeze_ef();

    let mut sh_target = EF::ZERO;
    let mut bp = EF::ONE;
    for j in 0..8 {
        sh_target = sh_target.add(bp.mul(sn_eval[j]));
        bp = bp.mul(beta_sh);
    }
    let mut sh_claim = sh_target.add(rho_sh.mul(h_sh));
    let mut r_prime = [EF::ZERO; 10];
    for round in 0..10 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let c1 = sh_claim.sub(c0.add(c0)).sub(c2);
        let rpi = tr.squeeze_ef();
        r_prime[round] = rpi;
        sh_claim = c0.add(rpi.mul(c1.add(rpi.mul(c2))));
    }
    let sigma_shift = read_ef(&mut pos)?;
    let v_g_sh = read_ef(&mut pos)?;
    tr.observe_efs(&[sigma_shift, v_g_sh]);

    let expected_sh = eval_next_mle(&r_zc, &r_prime).mul(sigma_shift).add(rho_sh.mul(v_g_sh));
    if sh_claim != expected_sh {
        return Err("outer shift sumcheck terminal check failed".into());
    }

    // 3. Combine into initial WHIR claim
    let gamma_col = tr.squeeze_ef();
    let eta = tr.squeeze_ef();

    let mut sigma_loc = EF::ZERO;
    let mut gp = EF::ONE;
    for c in 0..8 { sigma_loc = sigma_loc.add(gp.mul(s_eval[c])); gp = gp.mul(gamma_col); }
    for c in 0..8 { sigma_loc = sigma_loc.add(gp.mul(u_eval[c])); gp = gp.mul(gamma_col); }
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

    // 4. WHIR Round 0 Folding Sumcheck (k0 = 5)
    let mut alphas0 = [EF::ZERO; K0];
    for j in 0..K0 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[0] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.verify_pow(cfg.fold_pow[0], nonce) {
                return Err(format!("WHIR R0 fold PoW {} failed", j));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas0[j] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }

    // 5. Tree 1 root & OOD
    let rt1 = read_hash(&mut pos)?;
    tr.observe_bytes(&rt1);
    let z_ood = tr.squeeze_ef();
    let y_ood = read_ef(&mut pos)?;
    tr.observe_ef(y_ood);

    // 6. Tree 0 Query indices (defer leaf parsing until end of stream, or parse now?
    //    Notice in our wire layout, leaves are at the end; we just need gamma1 & Tree0 folded values!
    //    Wait: Tree0 folded values are needed right here to update `whir_claim`!
    //    So let's record the stream position of R1, OR read Tree0 leaves right after query_pow[0] —
    //    wait: `verify_m1` has the whole slice `proof`, OR even better: we parse R1 sc -> final_poly ->
    //    final_sc -> query_pow[1] -> Tree0 -> Tree1, and wait: `whir_claim` for R1 DOES depend on `v_r`!
    //    Let's check: in `prove_m1`, `v_r` was added to `whir_claim` BEFORE R1 sumcheck!
    //    So in `verify_m1`, we just need to compute `v_r` before checking R1 sumcheck, which means
    //    knowing the offset of `tree0_opening` (it's deterministic: R1 sc + R1 pows + final_poly + final_sc + q1_pow!).
    if cfg.query_pow[0] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.verify_pow(cfg.query_pow[0], nonce) {
            return Err("WHIR R0 query PoW failed".into());
        }
    }
    let mut q0_unique = tr.squeeze_queries(Q0, (1u32 << TREE0_H) - 1);
    q0_unique.sort_unstable();
    q0_unique.dedup();
    let gamma1 = tr.squeeze_ef();

    // Compute exact offset of Tree 0 opening in `proof`
    let r1_fixed_len = K1 * (48 + if cfg.fold_pow[1] > 0 { 8 } else { 0 })
        + FINAL_LEN * 24
        + M_FINAL * 48
        + if cfg.query_pow[1] > 0 { 8 } else { 0 };
    let mut t0_pos = pos + r1_fixed_len;

    let w19 = F::two_adic_generator(TREE0_H);
    let mut t0_leaf_hashes = Vec::with_capacity(q0_unique.len());
    let mut t0_z_vals = Vec::with_capacity(q0_unique.len());
    let mut gp1 = gamma1;
    whir_claim = whir_claim.add(gp1.mul(y_ood));

    for &idx in &q0_unique {
        let leaf_raw = read_bytes(&mut t0_pos, LEAF0_ELEMS * 8 + SALT_BYTES)?;
        let mut leaf_vals = [F::ZERO; LEAF0_ELEMS];
        for i in 0..LEAF0_ELEMS {
            leaf_vals[i] = F::from_le_bytes_checked(&leaf_raw[8*i..8*i+8])
                .ok_or_else(|| "non-canonical Tree 0 leaf element".to_string())?;
        }
        t0_leaf_hashes.push((idx, hash_leaf(leaf_raw)));
        let v_r = fold_leaf_base(&leaf_vals, idx, &alphas0);
        let z_r = w19.pow(idx as u64);
        t0_z_vals.push(z_r);
        gp1 = gp1.mul(gamma1);
        whir_claim = whir_claim.add(gp1.mul(v_r));
    }
    let sib0_count = u16::from_le_bytes(read_bytes(&mut t0_pos, 2)?.try_into().unwrap()) as usize;
    let mut sib0 = Vec::with_capacity(sib0_count);
    for _ in 0..sib0_count {
        sib0.push(read_hash(&mut t0_pos)?);
    }
    if !verify_pruned(TREE0_H, &rt0, &t0_leaf_hashes, &sib0) {
        return Err("Tree 0 pruned Merkle multiproof failed".into());
    }

    // 7. WHIR Round 1 Folding Sumcheck (k1 = 3)
    let mut alphas1 = [EF::ZERO; K1];
    for j in 0..K1 {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        if cfg.fold_pow[1] > 0 {
            let nonce = read_u64(&mut pos)?;
            if !tr.verify_pow(cfg.fold_pow[1], nonce) {
                return Err(format!("WHIR R1 fold PoW {} failed", j));
            }
        }
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alphas1[j] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }

    // 8. Final Polynomial (128 EFs)
    let mut a_final = Vec::with_capacity(FINAL_LEN);
    for _ in 0..FINAL_LEN {
        a_final.push(read_ef(&mut pos)?);
    }
    tr.observe_efs(&a_final);

    // 9. Final 7-round Sumcheck
    let mut alpha_fin = [EF::ZERO; M_FINAL];
    for j in 0..M_FINAL {
        let c0 = read_ef(&mut pos)?;
        let c2 = read_ef(&mut pos)?;
        tr.observe_efs(&[c0, c2]);
        let c1 = whir_claim.sub(c0.add(c0)).sub(c2);
        let a = tr.squeeze_ef();
        alpha_fin[j] = a;
        whir_claim = c0.add(a.mul(c1.add(a.mul(c2))));
    }

    // Check final sumcheck equation: whir_claim == w1(alphas1, alpha_fin) * f_final(alpha_fin)
    let mut z_full = [EF::ZERO; M0];
    z_full[0..5].copy_from_slice(&alphas0);
    z_full[5..8].copy_from_slice(&alphas1);
    z_full[8..15].copy_from_slice(&alpha_fin);
    let r1_full: [EF; M1] = z_full[5..15].try_into().unwrap();

    let mut w1_eval = eval_w0(&z_full, &r_zc, &r_prime, gamma_col, beta_sh, eta);
    let mut gp1 = gamma1;
    w1_eval = w1_eval.add(gp1.mul(eval_eq_pow_ef(z_ood, &r1_full)));
    for &z_r in &t0_z_vals {
        gp1 = gp1.mul(gamma1);
        w1_eval = w1_eval.add(gp1.mul(eval_eq_pow_base(z_r, &r1_full)));
    }
    let f_final_eval = eval_mono_mle(&a_final, &alpha_fin);
    if whir_claim != w1_eval.mul(f_final_eval) {
        return Err("WHIR final sumcheck check failed".into());
    }

    // 10. Tree 1 Final Queries (t1 = 16)
    if cfg.query_pow[1] > 0 {
        let nonce = read_u64(&mut pos)?;
        if !tr.verify_pow(cfg.query_pow[1], nonce) {
            return Err("WHIR R1 query PoW failed".into());
        }
    }
    let mut q1_unique = tr.squeeze_queries(Q1, (1u32 << TREE1_H) - 1);
    q1_unique.sort_unstable();
    q1_unique.dedup();

    // Parse Tree 1 opening starting right after Tree 0 opening (t0_pos)
    let mut t1_pos = t0_pos;
    let w20 = F::two_adic_generator(TREE1_H);
    let g1_8 = F(G1_SHIFT).pow(1 << K1);
    let mut t1_leaf_hashes = Vec::with_capacity(q1_unique.len());
    for &idx in &q1_unique {
        let leaf_raw = read_bytes(&mut t1_pos, LEAF1_ELEMS * 24 + SALT_BYTES)?;
        let mut leaf_vals = [EF::ZERO; LEAF1_ELEMS];
        for i in 0..LEAF1_ELEMS {
            leaf_vals[i] = EF::from_le_bytes_checked(&leaf_raw[24*i..24*i+24])
                .ok_or_else(|| "non-canonical Tree 1 leaf element".to_string())?;
        }
        t1_leaf_hashes.push((idx, hash_leaf(leaf_raw)));
        let v_p = fold_leaf_ef(&leaf_vals, idx, &alphas1);
        let z_p = g1_8.mul(w20.pow(idx as u64));
        let expected_vp = eval_poly_at_base(&a_final, z_p);
        if v_p != expected_vp {
            return Err(format!("Tree 1 final poly mismatch at leaf {}", idx));
        }
    }
    let sib1_count = u16::from_le_bytes(read_bytes(&mut t1_pos, 2)?.try_into().unwrap()) as usize;
    let mut sib1 = Vec::with_capacity(sib1_count);
    for _ in 0..sib1_count {
        sib1.push(read_hash(&mut t1_pos)?);
    }
    if !verify_pruned(TREE1_H, &rt1, &t1_leaf_hashes, &sib1) {
        return Err("Tree 1 pruned Merkle multiproof failed".into());
    }
    if t1_pos != proof.len() {
        return Err(format!("trailing bytes in proof: {} vs {}", t1_pos, proof.len()));
    }
    Ok(())
}
