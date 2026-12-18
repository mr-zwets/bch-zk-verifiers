//! Pure-Rust FIPS 180-4 SHA-256 with x86_64 hardware SHA-NI acceleration (+ scalar fallback),
//! CashVM-aligned Fiat-Shamir Transcript, and parallel PoW grinder.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use crate::field::{EF, F, P};

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// Returns true if runtime CPU detection reports x86_64 SHA-NI (+ SSE4.1 + SSSE3).
#[inline(always)]
pub fn has_sha_ni() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("sha")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("ssse3")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

#[inline(always)]
fn compress_scalar(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([block[4 * i], block[4 * i + 1], block[4 * i + 2], block[4 * i + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
#[inline]
unsafe fn compress_block_sha_ni(
    abef: &mut std::arch::x86_64::__m128i,
    cdgh: &mut std::arch::x86_64::__m128i,
    block: &[u8; 64],
) {
    use std::arch::x86_64::*;

    let shuf_mask = _mm_setr_epi8(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);
    let ptr = block.as_ptr();
    let mut msg0 = _mm_shuffle_epi8(_mm_loadu_si128(ptr as *const __m128i), shuf_mask);
    let mut msg1 = _mm_shuffle_epi8(_mm_loadu_si128(ptr.add(16) as *const __m128i), shuf_mask);
    let mut msg2 = _mm_shuffle_epi8(_mm_loadu_si128(ptr.add(32) as *const __m128i), shuf_mask);
    let mut msg3 = _mm_shuffle_epi8(_mm_loadu_si128(ptr.add(48) as *const __m128i), shuf_mask);

    let abef_save = *abef;
    let cdgh_save = *cdgh;
    let mut s_abef = abef_save;
    let mut s_cdgh = cdgh_save;

    macro_rules! rounds4 {
        ($w:expr, $r:expr) => {{
            let kvec = _mm_setr_epi32(
                K[$r] as i32,
                K[$r + 1] as i32,
                K[$r + 2] as i32,
                K[$r + 3] as i32,
            );
            let mut m = _mm_add_epi32($w, kvec);
            s_cdgh = _mm_sha256rnds2_epu32(s_cdgh, s_abef, m);
            m = _mm_shuffle_epi32(m, 0x0E);
            s_abef = _mm_sha256rnds2_epu32(s_abef, s_cdgh, m);
        }};
    }

    macro_rules! sched_next {
        ($m0:ident, $m1:ident, $m2:ident, $m3:ident) => {{
            let tmp = _mm_sha256msg1_epu32($m0, $m1);
            let tmp = _mm_add_epi32(tmp, _mm_alignr_epi8($m3, $m2, 4));
            $m0 = _mm_sha256msg2_epu32(tmp, $m3);
        }};
    }

    // Rounds 0..16
    rounds4!(msg0, 0);
    rounds4!(msg1, 4);
    rounds4!(msg2, 8);
    rounds4!(msg3, 12);

    // Rounds 16..32
    sched_next!(msg0, msg1, msg2, msg3);
    rounds4!(msg0, 16);
    sched_next!(msg1, msg2, msg3, msg0);
    rounds4!(msg1, 20);
    sched_next!(msg2, msg3, msg0, msg1);
    rounds4!(msg2, 24);
    sched_next!(msg3, msg0, msg1, msg2);
    rounds4!(msg3, 28);

    // Rounds 32..48
    sched_next!(msg0, msg1, msg2, msg3);
    rounds4!(msg0, 32);
    sched_next!(msg1, msg2, msg3, msg0);
    rounds4!(msg1, 36);
    sched_next!(msg2, msg3, msg0, msg1);
    rounds4!(msg2, 40);
    sched_next!(msg3, msg0, msg1, msg2);
    rounds4!(msg3, 44);

    // Rounds 48..64
    sched_next!(msg0, msg1, msg2, msg3);
    rounds4!(msg0, 48);
    sched_next!(msg1, msg2, msg3, msg0);
    rounds4!(msg1, 52);
    sched_next!(msg2, msg3, msg0, msg1);
    rounds4!(msg2, 56);
    sched_next!(msg3, msg0, msg1, msg2);
    rounds4!(msg3, 60);

    *abef = _mm_add_epi32(s_abef, abef_save);
    *cdgh = _mm_add_epi32(s_cdgh, cdgh_save);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
unsafe fn finalize_sha_ni(
    abef: std::arch::x86_64::__m128i,
    cdgh: std::arch::x86_64::__m128i,
) -> [u8; 32] {
    use std::arch::x86_64::*;
    let mut abef_arr = [0u32; 4];
    let mut cdgh_arr = [0u32; 4];
    _mm_storeu_si128(abef_arr.as_mut_ptr() as *mut __m128i, abef);
    _mm_storeu_si128(cdgh_arr.as_mut_ptr() as *mut __m128i, cdgh);
    let st = [
        abef_arr[3],
        abef_arr[2],
        cdgh_arr[3],
        cdgh_arr[2],
        abef_arr[1],
        abef_arr[0],
        cdgh_arr[1],
        cdgh_arr[0],
    ];
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4 * j..4 * j + 4].copy_from_slice(&st[j].to_be_bytes());
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
pub unsafe fn sha256_sha_ni(data: &[u8]) -> [u8; 32] {
    use std::arch::x86_64::*;
    let mut abef = _mm_set_epi32(H0[0] as i32, H0[1] as i32, H0[4] as i32, H0[5] as i32);
    let mut cdgh = _mm_set_epi32(H0[2] as i32, H0[3] as i32, H0[6] as i32, H0[7] as i32);

    let mut i = 0;
    while i + 64 <= data.len() {
        let block: &[u8; 64] = data[i..i + 64].try_into().unwrap();
        compress_block_sha_ni(&mut abef, &mut cdgh, block);
        i += 64;
    }
    let rem = data.len() - i;
    let mut buf = [0u8; 128];
    buf[..rem].copy_from_slice(&data[i..]);
    buf[rem] = 0x80;
    let bit_len = (data.len() as u64) * 8;
    if rem < 56 {
        buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let b0: &[u8; 64] = buf[0..64].try_into().unwrap();
        compress_block_sha_ni(&mut abef, &mut cdgh, b0);
    } else {
        buf[120..128].copy_from_slice(&bit_len.to_be_bytes());
        let b0: &[u8; 64] = buf[0..64].try_into().unwrap();
        let b1: &[u8; 64] = buf[64..128].try_into().unwrap();
        compress_block_sha_ni(&mut abef, &mut cdgh, b0);
        compress_block_sha_ni(&mut abef, &mut cdgh, b1);
    }
    finalize_sha_ni(abef, cdgh)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
unsafe fn sha256_pair_sha_ni(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    use std::arch::x86_64::*;
    let mut abef = _mm_set_epi32(H0[0] as i32, H0[1] as i32, H0[4] as i32, H0[5] as i32);
    let mut cdgh = _mm_set_epi32(H0[2] as i32, H0[3] as i32, H0[6] as i32, H0[7] as i32);
    let mut b0 = [0u8; 64];
    b0[0..32].copy_from_slice(left);
    b0[32..64].copy_from_slice(right);
    compress_block_sha_ni(&mut abef, &mut cdgh, &b0);
    let mut b1 = [0u8; 64];
    b1[0] = 0x80;
    b1[62] = 0x02;
    compress_block_sha_ni(&mut abef, &mut cdgh, &b1);
    finalize_sha_ni(abef, cdgh)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse4.1,ssse3")]
unsafe fn sha256_41_sha_ni(state_in: &[u8; 32], nonce: u64) -> [u8; 32] {
    use std::arch::x86_64::*;
    let mut abef = _mm_set_epi32(H0[0] as i32, H0[1] as i32, H0[4] as i32, H0[5] as i32);
    let mut cdgh = _mm_set_epi32(H0[2] as i32, H0[3] as i32, H0[6] as i32, H0[7] as i32);
    let mut block = [0u8; 64];
    block[0..32].copy_from_slice(state_in);
    block[32] = 0x03;
    block[33..41].copy_from_slice(&nonce.to_le_bytes());
    block[41] = 0x80;
    block[62] = 0x01;
    block[63] = 0x48;
    compress_block_sha_ni(&mut abef, &mut cdgh, &block);
    finalize_sha_ni(abef, cdgh)
}

/// Pure scalar FIPS 180-4 SHA-256 reference implementation.
pub fn sha256_scalar(data: &[u8]) -> [u8; 32] {
    let mut state = H0;
    let mut i = 0;
    while i + 64 <= data.len() {
        let block: &[u8; 64] = data[i..i + 64].try_into().unwrap();
        compress_scalar(&mut state, block);
        i += 64;
    }
    let rem = data.len() - i;
    let mut buf = [0u8; 128];
    buf[..rem].copy_from_slice(&data[i..]);
    buf[rem] = 0x80;
    let bit_len = (data.len() as u64) * 8;
    if rem < 56 {
        buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let b0: &[u8; 64] = buf[0..64].try_into().unwrap();
        compress_scalar(&mut state, b0);
    } else {
        buf[120..128].copy_from_slice(&bit_len.to_be_bytes());
        let b0: &[u8; 64] = buf[0..64].try_into().unwrap();
        let b1: &[u8; 64] = buf[64..128].try_into().unwrap();
        compress_scalar(&mut state, b0);
        compress_scalar(&mut state, b1);
    }
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4 * j..4 * j + 4].copy_from_slice(&state[j].to_be_bytes());
    }
    out
}

/// Hardware-accelerated SHA-256 (uses x86_64 SHA-NI when available, scalar fallback otherwise).
#[inline]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    #[cfg(target_arch = "x86_64")]
    {
        if has_sha_ni() {
            return unsafe { sha256_sha_ni(data) };
        }
    }
    sha256_scalar(data)
}

/// Fast precomputed PoW SHA-256 context for 41-byte inputs (32-byte state || 0x03 || 8-byte u64le nonce).
/// Precomputes w[0..8] and the first 8 SHA-256 rounds ONCE per grind_pow call.
pub struct PowHasher {
    w0_7: [u32; 8],
    st8: [u32; 8],
}

impl PowHasher {
    #[inline]
    pub fn new(state_in: &[u8; 32]) -> Self {
        let mut w0_7 = [0u32; 8];
        for i in 0..8 {
            w0_7[i] = u32::from_be_bytes([
                state_in[4 * i],
                state_in[4 * i + 1],
                state_in[4 * i + 2],
                state_in[4 * i + 3],
            ]);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = H0;
        for i in 0..8 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w0_7[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        Self { w0_7, st8: [a, b, c, d, e, f, g, h] }
    }

    #[inline(always)]
    pub fn check_u32le_scalar(&self, nonce: u64) -> u32 {
        let nb = nonce.to_le_bytes();
        let mut w = [0u32; 64];
        w[0..8].copy_from_slice(&self.w0_7);
        w[8] = u32::from_be_bytes([0x03, nb[0], nb[1], nb[2]]);
        w[9] = u32::from_be_bytes([nb[3], nb[4], nb[5], nb[6]]);
        w[10] = u32::from_be_bytes([nb[7], 0x80, 0x00, 0x00]);
        w[15] = 0x0000_0148;
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.st8;
        for i in 8..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        H0[0].wrapping_add(a).swap_bytes()
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn check_u32le_sha_ni(&self, nonce: u64) -> u32 {
        use std::arch::x86_64::*;

        let nb = nonce.to_le_bytes();
        let w8 = u32::from_be_bytes([0x03, nb[0], nb[1], nb[2]]);
        let w9 = u32::from_be_bytes([nb[3], nb[4], nb[5], nb[6]]);
        let w10 = u32::from_be_bytes([nb[7], 0x80, 0x00, 0x00]);

        let mut msg0 = _mm_setr_epi32(
            self.w0_7[0] as i32,
            self.w0_7[1] as i32,
            self.w0_7[2] as i32,
            self.w0_7[3] as i32,
        );
        let mut msg1 = _mm_setr_epi32(
            self.w0_7[4] as i32,
            self.w0_7[5] as i32,
            self.w0_7[6] as i32,
            self.w0_7[7] as i32,
        );
        let mut msg2 = _mm_setr_epi32(w8 as i32, w9 as i32, w10 as i32, 0);
        let mut msg3 = _mm_setr_epi32(0, 0, 0, 0x0000_0148);

        let mut s_abef = _mm_set_epi32(
            self.st8[0] as i32,
            self.st8[1] as i32,
            self.st8[4] as i32,
            self.st8[5] as i32,
        );
        let mut s_cdgh = _mm_set_epi32(
            self.st8[2] as i32,
            self.st8[3] as i32,
            self.st8[6] as i32,
            self.st8[7] as i32,
        );

        macro_rules! rounds4 {
            ($w:expr, $r:expr) => {{
                let kvec = _mm_setr_epi32(
                    K[$r] as i32,
                    K[$r + 1] as i32,
                    K[$r + 2] as i32,
                    K[$r + 3] as i32,
                );
                let mut m = _mm_add_epi32($w, kvec);
                s_cdgh = _mm_sha256rnds2_epu32(s_cdgh, s_abef, m);
                m = _mm_shuffle_epi32(m, 0x0E);
                s_abef = _mm_sha256rnds2_epu32(s_abef, s_cdgh, m);
            }};
        }
        macro_rules! sched_next {
            ($m0:ident, $m1:ident, $m2:ident, $m3:ident) => {{
                let tmp = _mm_sha256msg1_epu32($m0, $m1);
                let tmp = _mm_add_epi32(tmp, _mm_alignr_epi8($m3, $m2, 4));
                $m0 = _mm_sha256msg2_epu32(tmp, $m3);
            }};
        }

        rounds4!(msg2, 8);
        rounds4!(msg3, 12);

        sched_next!(msg0, msg1, msg2, msg3);
        rounds4!(msg0, 16);
        sched_next!(msg1, msg2, msg3, msg0);
        rounds4!(msg1, 20);
        sched_next!(msg2, msg3, msg0, msg1);
        rounds4!(msg2, 24);
        sched_next!(msg3, msg0, msg1, msg2);
        rounds4!(msg3, 28);

        sched_next!(msg0, msg1, msg2, msg3);
        rounds4!(msg0, 32);
        sched_next!(msg1, msg2, msg3, msg0);
        rounds4!(msg1, 36);
        sched_next!(msg2, msg3, msg0, msg1);
        rounds4!(msg2, 40);
        sched_next!(msg3, msg0, msg1, msg2);
        rounds4!(msg3, 44);

        sched_next!(msg0, msg1, msg2, msg3);
        rounds4!(msg0, 48);
        sched_next!(msg1, msg2, msg3, msg0);
        rounds4!(msg1, 52);
        sched_next!(msg2, msg3, msg0, msg1);
        rounds4!(msg2, 56);
        sched_next!(msg3, msg0, msg1, msg2);
        rounds4!(msg3, 60);

        let a = _mm_extract_epi32(s_abef, 3) as u32;
        H0[0].wrapping_add(a).swap_bytes()
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn scan_chunk_sha_ni(&self, start: u64, end: u64, thresh: u32) -> Option<u64> {
        for nonce in start..end {
            if self.check_u32le_sha_ni(nonce) < thresh {
                return Some(nonce);
            }
        }
        None
    }

    /// Return `u32::from_le_bytes(sha256_41(state_in, nonce)[0..4])` without full digest serialization.
    #[inline(always)]
    pub fn check_u32le(&self, nonce: u64) -> u32 {
        #[cfg(target_arch = "x86_64")]
        {
            if has_sha_ni() {
                return unsafe { self.check_u32le_sha_ni(nonce) };
            }
        }
        self.check_u32le_scalar(nonce)
    }
}

/// Fast single-block SHA-256 of exactly 41 bytes (32-byte state || 0x03 || 8-byte u64le nonce) for PoW.
#[inline(always)]
pub fn sha256_41(state_in: &[u8; 32], nonce: u64) -> [u8; 32] {
    #[cfg(target_arch = "x86_64")]
    {
        if has_sha_ni() {
            return unsafe { sha256_41_sha_ni(state_in, nonce) };
        }
    }
    let mut block = [0u8; 64];
    block[0..32].copy_from_slice(state_in);
    block[32] = 0x03;
    block[33..41].copy_from_slice(&nonce.to_le_bytes());
    block[41] = 0x80;
    // 41 * 8 = 328 = 0x148 bits
    block[62] = 0x01;
    block[63] = 0x48;
    let mut st = H0;
    compress_scalar(&mut st, &block);
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4 * j..4 * j + 4].copy_from_slice(&st[j].to_be_bytes());
    }
    out
}

/// Fast SHA-256 of two 32-byte digests (64 bytes total = 2 blocks).
#[inline(always)]
pub fn sha256_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    #[cfg(target_arch = "x86_64")]
    {
        if has_sha_ni() {
            return unsafe { sha256_pair_sha_ni(left, right) };
        }
    }
    let mut st = H0;
    let mut b0 = [0u8; 64];
    b0[0..32].copy_from_slice(left);
    b0[32..64].copy_from_slice(right);
    compress_scalar(&mut st, &b0);
    let mut b1 = [0u8; 64];
    b1[0] = 0x80;
    // 64 * 8 = 512 = 0x200 bits
    b1[62] = 0x02;
    compress_scalar(&mut st, &b1);
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4 * j..4 * j + 4].copy_from_slice(&st[j].to_be_bytes());
    }
    out
}

/// CashVM-aligned SHA-256 Fiat-Shamir Transcript (domain-separated + bias-free rejection sampling).
#[derive(Clone, Debug)]
pub struct Transcript {
    pub st: [u8; 32],
}

impl Transcript {
    pub fn new(domain_header: &[u8]) -> Self {
        Self { st: sha256(domain_header) }
    }

    pub fn observe_bytes(&mut self, msg: &[u8]) {
        let mut buf = Vec::with_capacity(33 + msg.len());
        buf.extend_from_slice(&self.st);
        buf.push(0x00);
        buf.extend_from_slice(msg);
        self.st = sha256(&buf);
    }

    pub fn observe_ef(&mut self, v: EF) {
        self.observe_bytes(&v.to_le_bytes());
    }

    pub fn observe_efs(&mut self, vals: &[EF]) {
        let mut buf = Vec::with_capacity(33 + vals.len() * 24);
        buf.extend_from_slice(&self.st);
        buf.push(0x00);
        for &v in vals {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        self.st = sha256(&buf);
    }

    pub fn observe_base_slice(&mut self, vals: &[F]) {
        let mut buf = Vec::with_capacity(33 + vals.len() * 8);
        buf.extend_from_slice(&self.st);
        buf.push(0x00);
        for &v in vals {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        self.st = sha256(&buf);
    }

    /// Exact bias-free rejection sampling over F_{p^3} (Pr[reject] ~ 3 * 2^-32 per call).
    pub fn squeeze_ef(&mut self) -> EF {
        loop {
            let mut buf = [0u8; 33];
            buf[0..32].copy_from_slice(&self.st);
            buf[32] = 0x01;
            let h = sha256(&buf);
            self.st = h;
            let v0 = u64::from_le_bytes(h[0..8].try_into().unwrap());
            let v1 = u64::from_le_bytes(h[8..16].try_into().unwrap());
            let v2 = u64::from_le_bytes(h[16..24].try_into().unwrap());
            if v0 < P && v1 < P && v2 < P {
                return EF([F::new(v0), F::new(v1), F::new(v2)]);
            }
        }
    }

    pub fn squeeze_queries(&mut self, count: usize, mask: u32) -> Vec<usize> {
        let mut out = Vec::with_capacity(count);
        let base_st = self.st;
        let mut last_h = base_st;
        let mut block_idx: u8 = 0;
        while out.len() < count {
            let mut buf = [0u8; 34];
            buf[0..32].copy_from_slice(&base_st);
            buf[32] = 0x02;
            buf[33] = block_idx;
            let h = sha256(&buf);
            last_h = h;
            for j in 0..8 {
                if out.len() < count {
                    let v = u32::from_le_bytes(h[4 * j..4 * j + 4].try_into().unwrap());
                    out.push((v & mask) as usize);
                }
            }
            block_idx = block_idx.wrapping_add(1);
        }
        self.st = last_h;
        out
    }

    pub fn verify_pow(&mut self, bits: u32, nonce: u64) -> bool {
        if bits == 0 {
            return true;
        }
        assert!(bits <= 28);
        let h = sha256_41(&self.st, nonce);
        let v = u32::from_le_bytes(h[0..4].try_into().unwrap());
        let thresh = 1u32 << (32 - bits);
        if v < thresh {
            self.st = h;
            true
        } else {
            false
        }
    }

    pub fn advance_pow_unchecked(&mut self, nonce: u64) {
        self.st = sha256_41(&self.st, nonce);
    }

    pub fn grind_pow(&mut self, bits: u32) -> u64 {
        if bits == 0 {
            return 0;
        }
        assert!(bits <= 28);
        let thresh = 1u32 << (32 - bits);
        let st = self.st;
        let hasher = PowHasher::new(&st);

        #[cfg(target_arch = "wasm32")]
        {
            let mut n = 0u64;
            let nonce = loop {
                if hasher.check_u32le(n) < thresh {
                    break n;
                }
                n += 1;
            };
            self.st = sha256_41(&st, nonce);
            return nonce;
        }

        #[cfg(not(target_arch = "wasm32"))]
        {
            let use_ni = has_sha_ni();
            if bits <= 18 {
                let mut nonce = 0u64;
                loop {
                    let v = {
                        #[cfg(target_arch = "x86_64")]
                        {
                            if use_ni {
                                unsafe { hasher.check_u32le_sha_ni(nonce) }
                            } else {
                                hasher.check_u32le_scalar(nonce)
                            }
                        }
                        #[cfg(not(target_arch = "x86_64"))]
                        {
                            hasher.check_u32le_scalar(nonce)
                        }
                    };
                    if v < thresh {
                        self.st = sha256_41(&st, nonce);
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

            std::thread::scope(|s| {
                for _ in 0..n_threads {
                    let h_ref = &hasher;
                    let found_ref = &found;
                    let best_ref = &best_nonce;
                    let next_ref = &next_chunk;
                    s.spawn(move || {
                        while !found_ref.load(Ordering::Relaxed) {
                            let start = next_ref.fetch_add(chunk_size, Ordering::Relaxed);
                            let end = start + chunk_size;
                            let hit = {
                                #[cfg(target_arch = "x86_64")]
                                {
                                    if use_ni {
                                        unsafe { h_ref.scan_chunk_sha_ni(start, end, thresh) }
                                    } else {
                                        (start..end).find(|&n| h_ref.check_u32le_scalar(n) < thresh)
                                    }
                                }
                                #[cfg(not(target_arch = "x86_64"))]
                                {
                                    (start..end).find(|&n| h_ref.check_u32le_scalar(n) < thresh)
                                }
                            };
                            if let Some(nonce) = hit {
                                best_ref.fetch_min(nonce, Ordering::Relaxed);
                                found_ref.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                    });
                }
            });

            let nonce = best_nonce.load(Ordering::Relaxed);
            assert!(self.verify_pow(bits, nonce));
            nonce
        }
    }
}

pub fn hex_encode(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for &byte in b {
        s.push_str(&format!("{:02x}", byte));
    }
    s
}

pub fn hex_decode(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

pub fn self_test() {
    assert_eq!(
        hex_encode(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex_encode(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let a = sha256(b"left");
    let b = sha256(b"right");
    let mut both = Vec::new();
    both.extend_from_slice(&a);
    both.extend_from_slice(&b);
    assert_eq!(sha256_pair(&a, &b), sha256(&both));
    assert_eq!(sha256_pair(&a, &b), sha256_scalar(&both));

    let mut m41 = Vec::new();
    m41.extend_from_slice(&a);
    m41.push(0x03);
    m41.extend_from_slice(&123456789u64.to_le_bytes());
    assert_eq!(sha256_41(&a, 123456789), sha256(&m41));
    assert_eq!(sha256_41(&a, 123456789), sha256_scalar(&m41));

    let ph = PowHasher::new(&a);
    let h_ref = sha256_41(&a, 123456789);
    let exp_u32 = u32::from_le_bytes(h_ref[0..4].try_into().unwrap());
    assert_eq!(ph.check_u32le(123456789), exp_u32);
    assert_eq!(ph.check_u32le_scalar(123456789), exp_u32);

    // Bit-exact agreement across 150+ deterministic pseudo-random lengths (including all boundary sizes)
    let mut rng = 0x9e37_79b9_7f4a_7c15u64;
    let next_u64 = |st: &mut u64| -> u64 {
        *st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *st ^ (*st >> 32)
    };
    let mut lengths: Vec<usize> = (0..=135).collect();
    for _ in 0..50 {
        lengths.push((next_u64(&mut rng) as usize) % 4096);
    }
    for &len in &lengths {
        let mut msg = vec![0u8; len];
        for byte in &mut msg {
            *byte = (next_u64(&mut rng) & 0xff) as u8;
        }
        let fast = sha256(&msg);
        let slow = sha256_scalar(&msg);
        assert_eq!(fast, slow, "sha256 vs sha256_scalar mismatch at len={}", len);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_sha256_bit_exact_and_bench() {
        self_test();
        let data = vec![0x5Au8; 64 * 16]; // 1 KiB (16 blocks)
        let iters = 20_000usize;

        let t_scalar = Instant::now();
        let mut acc_s = [0u8; 32];
        for _ in 0..iters {
            acc_s = sha256_scalar(&data);
            std::hint::black_box(&acc_s);
        }
        let dt_scalar = t_scalar.elapsed().as_secs_f64();

        let t_fast = Instant::now();
        let mut acc_f = [0u8; 32];
        for _ in 0..iters {
            acc_f = sha256(&data);
            std::hint::black_box(&acc_f);
        }
        let dt_fast = t_fast.elapsed().as_secs_f64();

        assert_eq!(acc_s, acc_f);
        let speedup = dt_scalar / dt_fast;
        let mb = (iters * data.len()) as f64 / (1024.0 * 1024.0);
        eprintln!(
            "[SHA256] has_sha_ni={} | scalar={:.1} MB/s ({:.2} ms) | fast={:.1} MB/s ({:.2} ms) | speedup={:.2}x",
            has_sha_ni(),
            mb / dt_scalar,
            dt_scalar * 1000.0,
            mb / dt_fast,
            dt_fast * 1000.0,
            speedup
        );
    }
}
