//! Radix-2 NTT/FFT over Goldilocks F and cubic extension EF, plus Mobius transform (evals <-> monomials).

use crate::field::{EF, F};

#[inline(always)]
pub fn bitrev(mut x: usize, bits: usize) -> usize {
    let mut r = 0usize;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

/// Convert multilinear hypercube evaluations v[0..2^m] to monomial coefficients a[0..2^m] in-place.
/// Convention: f(x) = sum_i a[i] * prod_j x_j^{bit_j(i)}, so a[i] = sum_{b subset i} (-1)^{|i|-|b|} v[b].
pub fn evals_to_monomials_base(v: &mut [F], m: usize) {
    assert_eq!(v.len(), 1 << m);
    for bit in 0..m {
        let step = 1 << bit;
        for base in (0..(1 << m)).step_by(step << 1) {
            for j in 0..step {
                v[base + j + step] = v[base + j + step].sub(v[base + j]);
            }
        }
    }
}

pub fn evals_to_monomials_ef(v: &mut [EF], m: usize) {
    assert_eq!(v.len(), 1 << m);
    for bit in 0..m {
        let step = 1 << bit;
        for base in (0..(1 << m)).step_by(step << 1) {
            for j in 0..step {
                v[base + j + step] = v[base + j + step].sub(v[base + j]);
            }
        }
    }
}

/// In-place radix-2 DIT FFT over F of length n = 2^log_n using primitive n-th root `omega`.
pub fn fft_base_in_place(a: &mut [F], log_n: usize, twiddles: &[F]) {
    let n = 1 << log_n;
    debug_assert_eq!(a.len(), n);
    // Bit-reversal permutation
    for i in 0..n {
        let j = bitrev(i, log_n);
        if i < j {
            a.swap(i, j);
        }
    }
    let mut half = 1usize;
    for _stage in 0..log_n {
        let len = half << 1;
        let step = n / len;
        for base in (0..n).step_by(len) {
            for j in 0..half {
                let u = a[base + j];
                let v = a[base + j + half].mul(twiddles[j * step]);
                a[base + j] = u.add(v);
                a[base + j + half] = u.sub(v);
            }
        }
        half = len;
    }
}

/// In-place radix-2 DIT FFT over EF of length n = 2^log_n using base-field twiddles.
pub fn fft_ef_in_place(a: &mut [EF], log_n: usize, twiddles: &[F]) {
    let n = 1 << log_n;
    debug_assert_eq!(a.len(), n);
    for i in 0..n {
        let j = bitrev(i, log_n);
        if i < j {
            a.swap(i, j);
        }
    }
    let mut half = 1usize;
    for _stage in 0..log_n {
        let len = half << 1;
        let step = n / len;
        for base in (0..n).step_by(len) {
            for j in 0..half {
                let u = a[base + j];
                let v = a[base + j + half].scale(twiddles[j * step]);
                a[base + j] = u.add(v);
                a[base + j + half] = u.sub(v);
            }
        }
        half = len;
    }
}

pub fn precompute_twiddles(log_n: usize) -> Vec<F> {
    let n = 1 << log_n;
    let w = F::two_adic_generator(log_n);
    let mut tw = vec![F::ONE; n / 2];
    for i in 1..(n / 2) {
        tw[i] = tw[i - 1].mul(w);
    }
    tw
}

/// Evaluate univariate polynomial `coeffs[0..2^m]` (monomial basis) on coset `shift * <omega_m>`.
pub fn eval_coset_base(coeffs: &[F], m: usize, shift: F, twiddles: &[F], buf: &mut [F]) {
    let n = 1 << m;
    debug_assert_eq!(coeffs.len(), n);
    debug_assert_eq!(buf.len(), n);
    let mut pw = F::ONE;
    for i in 0..n {
        buf[i] = coeffs[i].mul(pw);
        pw = pw.mul(shift);
    }
    fft_base_in_place(buf, m, twiddles);
}

pub fn eval_coset_ef(coeffs: &[EF], m: usize, shift: F, twiddles: &[F], buf: &mut [EF]) {
    let n = 1 << m;
    debug_assert_eq!(coeffs.len(), n);
    debug_assert_eq!(buf.len(), n);
    let mut pw = F::ONE;
    for i in 0..n {
        buf[i] = coeffs[i].scale(pw);
        pw = pw.mul(shift);
    }
    fft_ef_in_place(buf, m, twiddles);
}

/// Exact degree-9 Newton interpolation on `t = 0..=9` -> monomial coeffs `[c0..=c9]`.
pub fn interpolate_deg9(ys: &[EF; 10]) -> [EF; 10] {
    const N: usize = 10;
    let mut dd = *ys;
    for j in 1..N {
        let inv_j = F(j as u64).inv();
        for i in (j..N).rev() {
            dd[i] = dd[i].sub(dd[i - 1]).scale(inv_j);
        }
    }
    let mut coeffs = [EF::ZERO; N];
    let mut basis = [F::ZERO; N];
    basis[0] = F::ONE;
    for k in 0..N {
        for d in 0..=k {
            coeffs[d] = coeffs[d].add(dd[k].scale(basis[d]));
        }
        if k + 1 < N {
            let neg_k = F::ZERO.sub(F(k as u64));
            for d in (1..=(k + 1)).rev() {
                basis[d] = basis[d - 1].add(basis[d].mul(neg_k));
            }
            basis[0] = basis[0].mul(neg_k);
        }
    }
    coeffs
}

pub fn self_test() {
    // Check Mobius + FFT agreement with direct MLE evaluation at pow(y)
    let m = 4;
    let mut evals = vec![F::ZERO; 1 << m];
    for i in 0..(1 << m) {
        evals[i] = F((i as u64 * 13 + 7) % 97);
    }
    let mut mono = evals.clone();
    evals_to_monomials_base(&mut mono, m);

    let y = F(42);
    // Direct MLE eval at (y, y^2, y^4, y^8)
    let mut mle_buf = evals.clone();
    let mut yp = y;
    for b in 0..m {
        let half = 1 << (m - 1 - b);
        for i in 0..half {
            let v0 = mle_buf[2 * i];
            let v1 = mle_buf[2 * i + 1];
            mle_buf[i] = v0.add(yp.mul(v1.sub(v0)));
        }
        yp = yp.square();
    }
    // Direct univariate eval sum mono[i] * y^i
    let mut uni = F::ZERO;
    let mut pw = F::ONE;
    for i in 0..(1 << m) {
        uni = uni.add(mono[i].mul(pw));
        pw = pw.mul(y);
    }
    assert_eq!(mle_buf[0], uni, "Mobius MLE != univariate");

    // Check coset FFT
    let tw = precompute_twiddles(m);
    let mut buf = vec![F::ZERO; 1 << m];
    let shift = F(7);
    eval_coset_base(&mono, m, shift, &tw, &mut buf);
    let w = F::two_adic_generator(m);
    for j in 0..(1 << m) {
        let pt = shift.mul(w.pow(j as u64));
        let mut direct = F::ZERO;
        let mut p = F::ONE;
        for i in 0..(1 << m) {
            direct = direct.add(mono[i].mul(p));
            p = p.mul(pt);
        }
        assert_eq!(buf[j], direct, "FFT mismatch at {}", j);
    }
}
