//! Pure-Rust FIPS 180-4 SHA-256, CashVM-aligned Fiat-Shamir Transcript, and parallel PoW grinder.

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

#[inline(always)]
fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([block[4*i], block[4*i+1], block[4*i+2], block[4*i+3]]);
    }
    for i in 16..64 {
        let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
        let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
        w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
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

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state = H0;
    let mut i = 0;
    while i + 64 <= data.len() {
        let block: &[u8; 64] = data[i..i+64].try_into().unwrap();
        compress(&mut state, block);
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
        compress(&mut state, b0);
    } else {
        buf[120..128].copy_from_slice(&bit_len.to_be_bytes());
        let b0: &[u8; 64] = buf[0..64].try_into().unwrap();
        let b1: &[u8; 64] = buf[64..128].try_into().unwrap();
        compress(&mut state, b0);
        compress(&mut state, b1);
    }
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4*j..4*j+4].copy_from_slice(&state[j].to_be_bytes());
    }
    out
}

/// Fast precomputed PoW SHA-256 context for 41-byte inputs (32-byte state || 0x03 || 8-byte u64le nonce).
/// Precomputes w[0..8] and the first 8 SHA-256 rounds ONCE per grind_pow call (~25-30% faster in WASM).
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

    /// Return `u32::from_le_bytes(sha256_41(state_in, nonce)[0..4])` without full digest serialization.
    #[inline(always)]
    pub fn check_u32le(&self, nonce: u64) -> u32 {
        let nb = nonce.to_le_bytes();
        let mut w = [0u32; 64];
        w[0] = self.w0_7[0];
        w[1] = self.w0_7[1];
        w[2] = self.w0_7[2];
        w[3] = self.w0_7[3];
        w[4] = self.w0_7[4];
        w[5] = self.w0_7[5];
        w[6] = self.w0_7[6];
        w[7] = self.w0_7[7];
        w[8] = u32::from_be_bytes([0x03, nb[0], nb[1], nb[2]]);
        w[9] = u32::from_be_bytes([nb[3], nb[4], nb[5], nb[6]]);
        w[10] = u32::from_be_bytes([nb[7], 0x80, 0x00, 0x00]);
        // w[11..15] = 0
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

    /// 4-way WASM SIMD128 PoW grinder: scans 256-nonce chunks (aligned to 256 so w[9], w[10], and
    /// w[16..22] are precomputed ONCE per 256 nonces!) and returns the exact lowest winning nonce.
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    pub fn grind_simd128(&self, thresh: u32) -> u64 {
        use std::arch::wasm32::*;

        #[inline(always)]
        fn rotr4(x: v128, n: u32) -> v128 {
            v128_or(u32x4_shr(x, n), i32x4_shl(x, 32 - n))
        }
        #[inline(always)]
        fn round4(a: v128, b: v128, c: v128, d: &mut v128, e: v128, f: v128, g: v128, h: &mut v128, wi: v128, ki: u32) {
            let s1 = v128_xor(v128_xor(rotr4(e, 6), rotr4(e, 11)), rotr4(e, 25));
            let ch = v128_bitselect(f, g, e);
            let t1 = i32x4_add(i32x4_add(i32x4_add(*h, s1), i32x4_add(ch, u32x4_splat(ki))), wi);
            let s0 = v128_xor(v128_xor(rotr4(a, 2), rotr4(a, 13)), rotr4(a, 22));
            let maj = v128_or(v128_and(a, b), v128_and(c, v128_or(a, b)));
            let t2 = i32x4_add(s0, maj);
            *d = i32x4_add(*d, t1);
            *h = i32x4_add(t1, t2);
        }
        #[inline(always)]
        fn round4_zero(a: v128, b: v128, c: v128, d: &mut v128, e: v128, f: v128, g: v128, h: &mut v128, ki: u32) {
            let s1 = v128_xor(v128_xor(rotr4(e, 6), rotr4(e, 11)), rotr4(e, 25));
            let ch = v128_bitselect(f, g, e);
            let t1 = i32x4_add(i32x4_add(*h, s1), i32x4_add(ch, u32x4_splat(ki)));
            let s0 = v128_xor(v128_xor(rotr4(a, 2), rotr4(a, 13)), rotr4(a, 22));
            let maj = v128_or(v128_and(a, b), v128_and(c, v128_or(a, b)));
            let t2 = i32x4_add(s0, maj);
            *d = i32x4_add(*d, t1);
            *h = i32x4_add(t1, t2);
        }
        #[inline(always)]
        fn sched4(w: &mut [v128; 16], i: usize) -> v128 {
            let w15 = w[(i + 1) & 15];
            let s0 = v128_xor(v128_xor(rotr4(w15, 7), rotr4(w15, 18)), u32x4_shr(w15, 3));
            let w2 = w[(i + 14) & 15];
            let s1 = v128_xor(v128_xor(rotr4(w2, 17), rotr4(w2, 19)), u32x4_shr(w2, 10));
            let val = i32x4_add(i32x4_add(w[i & 15], s0), i32x4_add(w[(i + 9) & 15], s1));
            w[i & 15] = val;
            val
        }
        #[inline(always)]
        fn s0_u32(x: u32) -> u32 { x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3) }
        #[inline(always)]
        fn s1_u32(x: u32) -> u32 { x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10) }

        let w0_7_v = [
            u32x4_splat(self.w0_7[0]), u32x4_splat(self.w0_7[1]),
            u32x4_splat(self.w0_7[2]), u32x4_splat(self.w0_7[3]),
            u32x4_splat(self.w0_7[4]), u32x4_splat(self.w0_7[5]),
            u32x4_splat(self.w0_7[6]), u32x4_splat(self.w0_7[7]),
        ];
        let st8_v = [
            u32x4_splat(self.st8[0]), u32x4_splat(self.st8[1]),
            u32x4_splat(self.st8[2]), u32x4_splat(self.st8[3]),
            u32x4_splat(self.st8[4]), u32x4_splat(self.st8[5]),
            u32x4_splat(self.st8[6]), u32x4_splat(self.st8[7]),
        ];
        let z = u32x4_splat(0);
        let w15_v = u32x4_splat(0x0000_0148);
        let h0_v = u32x4_splat(H0[0]);
        let thresh_v = u32x4_splat(thresh);
        let bswap = i8x16(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);
        let step4 = u32x4_splat(0x0004_0000);

        let mut chunk_base = 0u64;
        loop {
            let nb = chunk_base.to_le_bytes(); // nb[0] == 0 always!
            let w9_s = u32::from_be_bytes([nb[3], nb[4], nb[5], nb[6]]);
            let w10_s = u32::from_be_bytes([nb[7], 0x80, 0x00, 0x00]);
            let w9_v = u32x4_splat(w9_s);
            let w10_v = u32x4_splat(w10_s);

            // w[16..22] are independent of w[8] -> precompute scalarly ONCE per 256 nonces!
            let w16_s = self.w0_7[0].wrapping_add(s0_u32(self.w0_7[1])).wrapping_add(w9_s);
            let w17_s = self.w0_7[1].wrapping_add(s0_u32(self.w0_7[2])).wrapping_add(w10_s).wrapping_add(s1_u32(0x0000_0148));
            let w18_s = self.w0_7[2].wrapping_add(s0_u32(self.w0_7[3])).wrapping_add(s1_u32(w16_s));
            let w19_s = self.w0_7[3].wrapping_add(s0_u32(self.w0_7[4])).wrapping_add(s1_u32(w17_s));
            let w20_s = self.w0_7[4].wrapping_add(s0_u32(self.w0_7[5])).wrapping_add(s1_u32(w18_s));
            let w21_s = self.w0_7[5].wrapping_add(s0_u32(self.w0_7[6])).wrapping_add(s1_u32(w19_s));
            let w22_s = self.w0_7[6].wrapping_add(s0_u32(self.w0_7[7])).wrapping_add(0x0000_0148).wrapping_add(s1_u32(w20_s));
            let w16_v = u32x4_splat(w16_s);
            let w17_v = u32x4_splat(w17_s);
            let w18_v = u32x4_splat(w18_s);
            let w19_v = u32x4_splat(w19_s);
            let w20_v = u32x4_splat(w20_s);
            let w21_v = u32x4_splat(w21_s);
            let w22_v = u32x4_splat(w22_s);

            let w8_0 = u32::from_be_bytes([0x03, 0, nb[1], nb[2]]);
            let mut w8_v = u32x4(w8_0, w8_0 + 0x0001_0000, w8_0 + 0x0002_0000, w8_0 + 0x0003_0000);

            for sub in 0u64..64 {
                let mut w = [
                    w16_v, w17_v, w18_v, w19_v, w20_v, w21_v, w22_v, w0_7_v[7],
                    w8_v, w9_v, w10_v, z, z, z, z, w15_v,
                ];
                let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = st8_v;

                // Rounds 8..16
                round4(a, b, c, &mut d, e, f, g, &mut h, w8_v,  K[8]);
                round4(h, a, b, &mut c, d, e, f, &mut g, w9_v,  K[9]);
                round4(g, h, a, &mut b, c, d, e, &mut f, w10_v, K[10]);
                round4_zero(f, g, h, &mut a, b, c, d, &mut e, K[11]);
                round4_zero(e, f, g, &mut h, a, b, c, &mut d, K[12]);
                round4_zero(d, e, f, &mut g, h, a, b, &mut c, K[13]);
                round4_zero(c, d, e, &mut f, g, h, a, &mut b, K[14]);
                round4(b, c, d, &mut e, f, g, h, &mut a, w15_v, K[15]);

                // Rounds 16..24 (16..22 precomputed, 23 uses sched4!)
                round4(a, b, c, &mut d, e, f, g, &mut h, w16_v, K[16]);
                round4(h, a, b, &mut c, d, e, f, &mut g, w17_v, K[17]);
                round4(g, h, a, &mut b, c, d, e, &mut f, w18_v, K[18]);
                round4(f, g, h, &mut a, b, c, d, &mut e, w19_v, K[19]);
                round4(e, f, g, &mut h, a, b, c, &mut d, w20_v, K[20]);
                round4(d, e, f, &mut g, h, a, b, &mut c, w21_v, K[21]);
                round4(c, d, e, &mut f, g, h, a, &mut b, w22_v, K[22]);
                let wi = sched4(&mut w, 23);
                round4(b, c, d, &mut e, f, g, h, &mut a, wi, K[23]);

                // Rounds 24..64
                let mut base = 24;
                while base < 64 {
                    let wi = sched4(&mut w, base);     round4(a, b, c, &mut d, e, f, g, &mut h, wi, K[base]);
                    let wi = sched4(&mut w, base + 1); round4(h, a, b, &mut c, d, e, f, &mut g, wi, K[base + 1]);
                    let wi = sched4(&mut w, base + 2); round4(g, h, a, &mut b, c, d, e, &mut f, wi, K[base + 2]);
                    let wi = sched4(&mut w, base + 3); round4(f, g, h, &mut a, b, c, d, &mut e, wi, K[base + 3]);
                    let wi = sched4(&mut w, base + 4); round4(e, f, g, &mut h, a, b, c, &mut d, wi, K[base + 4]);
                    let wi = sched4(&mut w, base + 5); round4(d, e, f, &mut g, h, a, b, &mut c, wi, K[base + 5]);
                    let wi = sched4(&mut w, base + 6); round4(c, d, e, &mut f, g, h, a, &mut b, wi, K[base + 6]);
                    let wi = sched4(&mut w, base + 7); round4(b, c, d, &mut e, f, g, h, &mut a, wi, K[base + 7]);
                    base += 8;
                }

                let out_le = i8x16_swizzle(i32x4_add(h0_v, a), bswap);
                let mask = u32x4_bitmask(u32x4_lt(out_le, thresh_v));
                if mask != 0 {
                    let lane = mask.trailing_zeros() as u64;
                    return chunk_base + (sub << 2) + lane;
                }
                w8_v = i32x4_add(w8_v, step4);
            }
            chunk_base += 256;
        }
    }
}

/// Fast single-block SHA-256 of exactly 41 bytes (32-byte state || 0x03 || 8-byte u64le nonce) for PoW.
#[inline(always)]
pub fn sha256_41(state_in: &[u8; 32], nonce: u64) -> [u8; 32] {
    let mut block = [0u8; 64];
    block[0..32].copy_from_slice(state_in);
    block[32] = 0x03;
    block[33..41].copy_from_slice(&nonce.to_le_bytes());
    block[41] = 0x80;
    // 41 * 8 = 328 = 0x148 bits
    block[62] = 0x01;
    block[63] = 0x48;
    let mut st = H0;
    compress(&mut st, &block);
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4*j..4*j+4].copy_from_slice(&st[j].to_be_bytes());
    }
    out
}

/// Fast SHA-256 of two 32-byte digests (64 bytes total = 2 blocks).
#[inline(always)]
pub fn sha256_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut st = H0;
    let mut b0 = [0u8; 64];
    b0[0..32].copy_from_slice(left);
    b0[32..64].copy_from_slice(right);
    compress(&mut st, &b0);
    let mut b1 = [0u8; 64];
    b1[0] = 0x80;
    // 64 * 8 = 512 = 0x200 bits
    b1[62] = 0x02;
    compress(&mut st, &b1);
    let mut out = [0u8; 32];
    for j in 0..8 {
        out[4*j..4*j+4].copy_from_slice(&st[j].to_be_bytes());
    }
    out
}

/// 4-way WASM SIMD128 SHA-256 compression & helpers for fast Merkle trees and leaf salts in WASI.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline(always)]
fn compress_4x(st: &mut [std::arch::wasm32::v128; 8], mut w: [std::arch::wasm32::v128; 16]) {
    use std::arch::wasm32::*;
    #[inline(always)]
    fn rotr4(x: v128, n: u32) -> v128 {
        v128_or(u32x4_shr(x, n), i32x4_shl(x, 32 - n))
    }
    #[inline(always)]
    fn round4(a: v128, b: v128, c: v128, d: &mut v128, e: v128, f: v128, g: v128, h: &mut v128, wi: v128, ki: u32) {
        let s1 = v128_xor(v128_xor(rotr4(e, 6), rotr4(e, 11)), rotr4(e, 25));
        let ch = v128_bitselect(f, g, e);
        let t1 = i32x4_add(i32x4_add(i32x4_add(*h, s1), i32x4_add(ch, u32x4_splat(ki))), wi);
        let s0 = v128_xor(v128_xor(rotr4(a, 2), rotr4(a, 13)), rotr4(a, 22));
        let maj = v128_or(v128_and(a, b), v128_and(c, v128_or(a, b)));
        let t2 = i32x4_add(s0, maj);
        *d = i32x4_add(*d, t1);
        *h = i32x4_add(t1, t2);
    }
    #[inline(always)]
    fn sched4(w: &mut [v128; 16], i: usize) -> v128 {
        let w15 = w[(i + 1) & 15];
        let s0 = v128_xor(v128_xor(rotr4(w15, 7), rotr4(w15, 18)), u32x4_shr(w15, 3));
        let w2 = w[(i + 14) & 15];
        let s1 = v128_xor(v128_xor(rotr4(w2, 17), rotr4(w2, 19)), u32x4_shr(w2, 10));
        let val = i32x4_add(i32x4_add(w[i & 15], s0), i32x4_add(w[(i + 9) & 15], s1));
        w[i & 15] = val;
        val
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *st;
    round4(a, b, c, &mut d, e, f, g, &mut h, w[0],  K[0]);
    round4(h, a, b, &mut c, d, e, f, &mut g, w[1],  K[1]);
    round4(g, h, a, &mut b, c, d, e, &mut f, w[2],  K[2]);
    round4(f, g, h, &mut a, b, c, d, &mut e, w[3],  K[3]);
    round4(e, f, g, &mut h, a, b, c, &mut d, w[4],  K[4]);
    round4(d, e, f, &mut g, h, a, b, &mut c, w[5],  K[5]);
    round4(c, d, e, &mut f, g, h, a, &mut b, w[6],  K[6]);
    round4(b, c, d, &mut e, f, g, h, &mut a, w[7],  K[7]);
    round4(a, b, c, &mut d, e, f, g, &mut h, w[8],  K[8]);
    round4(h, a, b, &mut c, d, e, f, &mut g, w[9],  K[9]);
    round4(g, h, a, &mut b, c, d, e, &mut f, w[10], K[10]);
    round4(f, g, h, &mut a, b, c, d, &mut e, w[11], K[11]);
    round4(e, f, g, &mut h, a, b, c, &mut d, w[12], K[12]);
    round4(d, e, f, &mut g, h, a, b, &mut c, w[13], K[13]);
    round4(c, d, e, &mut f, g, h, a, &mut b, w[14], K[14]);
    round4(b, c, d, &mut e, f, g, h, &mut a, w[15], K[15]);
    let mut base = 16;
    while base < 64 {
        let wi = sched4(&mut w, base);     round4(a, b, c, &mut d, e, f, g, &mut h, wi, K[base]);
        let wi = sched4(&mut w, base + 1); round4(h, a, b, &mut c, d, e, f, &mut g, wi, K[base + 1]);
        let wi = sched4(&mut w, base + 2); round4(g, h, a, &mut b, c, d, e, &mut f, wi, K[base + 2]);
        let wi = sched4(&mut w, base + 3); round4(f, g, h, &mut a, b, c, d, &mut e, wi, K[base + 3]);
        let wi = sched4(&mut w, base + 4); round4(e, f, g, &mut h, a, b, c, &mut d, wi, K[base + 4]);
        let wi = sched4(&mut w, base + 5); round4(d, e, f, &mut g, h, a, b, &mut c, wi, K[base + 5]);
        let wi = sched4(&mut w, base + 6); round4(c, d, e, &mut f, g, h, a, &mut b, wi, K[base + 6]);
        let wi = sched4(&mut w, base + 7); round4(b, c, d, &mut e, f, g, h, &mut a, wi, K[base + 7]);
        base += 8;
    }
    st[0] = i32x4_add(st[0], a);
    st[1] = i32x4_add(st[1], b);
    st[2] = i32x4_add(st[2], c);
    st[3] = i32x4_add(st[3], d);
    st[4] = i32x4_add(st[4], e);
    st[5] = i32x4_add(st[5], f);
    st[6] = i32x4_add(st[6], g);
    st[7] = i32x4_add(st[7], h);
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline(always)]
fn finalize_4x(st: &[std::arch::wasm32::v128; 8]) -> [[u8; 32]; 4] {
    use std::arch::wasm32::*;
    let mut out = [[0u8; 32]; 4];
    for j in 0..8 {
        out[0][4 * j..4 * j + 4].copy_from_slice(&u32x4_extract_lane::<0>(st[j]).to_be_bytes());
        out[1][4 * j..4 * j + 4].copy_from_slice(&u32x4_extract_lane::<1>(st[j]).to_be_bytes());
        out[2][4 * j..4 * j + 4].copy_from_slice(&u32x4_extract_lane::<2>(st[j]).to_be_bytes());
        out[3][4 * j..4 * j + 4].copy_from_slice(&u32x4_extract_lane::<3>(st[j]).to_be_bytes());
    }
    out
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
pub fn sha256_pair_4x(prev: &[[u8; 32]]) -> [[u8; 32]; 4] {
    use std::arch::wasm32::*;
    let mut st = [
        u32x4_splat(H0[0]), u32x4_splat(H0[1]), u32x4_splat(H0[2]), u32x4_splat(H0[3]),
        u32x4_splat(H0[4]), u32x4_splat(H0[5]), u32x4_splat(H0[6]), u32x4_splat(H0[7]),
    ];
    let z = u32x4_splat(0);
    let mut w0 = [z; 16];
    for j in 0..8 {
        let o = 4 * j;
        w0[j] = u32x4(
            u32::from_be_bytes([prev[0][o], prev[0][o+1], prev[0][o+2], prev[0][o+3]]),
            u32::from_be_bytes([prev[2][o], prev[2][o+1], prev[2][o+2], prev[2][o+3]]),
            u32::from_be_bytes([prev[4][o], prev[4][o+1], prev[4][o+2], prev[4][o+3]]),
            u32::from_be_bytes([prev[6][o], prev[6][o+1], prev[6][o+2], prev[6][o+3]]),
        );
        w0[8 + j] = u32x4(
            u32::from_be_bytes([prev[1][o], prev[1][o+1], prev[1][o+2], prev[1][o+3]]),
            u32::from_be_bytes([prev[3][o], prev[3][o+1], prev[3][o+2], prev[3][o+3]]),
            u32::from_be_bytes([prev[5][o], prev[5][o+1], prev[5][o+2], prev[5][o+3]]),
            u32::from_be_bytes([prev[7][o], prev[7][o+1], prev[7][o+2], prev[7][o+3]]),
        );
    }
    compress_4x(&mut st, w0);
    let mut w1 = [z; 16];
    w1[0] = u32x4_splat(0x8000_0000);
    w1[15] = u32x4_splat(0x0000_0200);
    compress_4x(&mut st, w1);
    finalize_4x(&st)
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
pub fn sha256_fixed_4x(msgs: [&[u8]; 4]) -> [[u8; 32]; 4] {
    use std::arch::wasm32::*;
    let len = msgs[0].len();
    let mut st = [
        u32x4_splat(H0[0]), u32x4_splat(H0[1]), u32x4_splat(H0[2]), u32x4_splat(H0[3]),
        u32x4_splat(H0[4]), u32x4_splat(H0[5]), u32x4_splat(H0[6]), u32x4_splat(H0[7]),
    ];
    let z = u32x4_splat(0);
    let mut off = 0usize;
    while off + 64 <= len {
        let mut w = [z; 16];
        for j in 0..16 {
            let o = off + 4 * j;
            w[j] = u32x4(
                u32::from_be_bytes([msgs[0][o], msgs[0][o+1], msgs[0][o+2], msgs[0][o+3]]),
                u32::from_be_bytes([msgs[1][o], msgs[1][o+1], msgs[1][o+2], msgs[1][o+3]]),
                u32::from_be_bytes([msgs[2][o], msgs[2][o+1], msgs[2][o+2], msgs[2][o+3]]),
                u32::from_be_bytes([msgs[3][o], msgs[3][o+1], msgs[3][o+2], msgs[3][o+3]]),
            );
        }
        compress_4x(&mut st, w);
        off += 64;
    }
    let rem = len - off;
    let mut tail = [[0u8; 128]; 4];
    for lane in 0..4 {
        tail[lane][..rem].copy_from_slice(&msgs[lane][off..]);
        tail[lane][rem] = 0x80;
    }
    let bit_len = (len as u64) * 8;
    let n_tail_blocks = if rem < 56 { 1 } else { 2 };
    let len_off = n_tail_blocks * 64 - 8;
    let bl = bit_len.to_be_bytes();
    for lane in 0..4 {
        tail[lane][len_off..len_off + 8].copy_from_slice(&bl);
    }
    for b in 0..n_tail_blocks {
        let mut w = [z; 16];
        for j in 0..16 {
            let o = b * 64 + 4 * j;
            w[j] = u32x4(
                u32::from_be_bytes([tail[0][o], tail[0][o+1], tail[0][o+2], tail[0][o+3]]),
                u32::from_be_bytes([tail[1][o], tail[1][o+1], tail[1][o+2], tail[1][o+3]]),
                u32::from_be_bytes([tail[2][o], tail[2][o+1], tail[2][o+2], tail[2][o+3]]),
                u32::from_be_bytes([tail[3][o], tail[3][o+1], tail[3][o+2], tail[3][o+3]]),
            );
        }
        compress_4x(&mut st, w);
    }
    finalize_4x(&st)
}

/// CashVM-aligned SHA-256 Fiat-Shamir Transcript (whir-m1-v2, domain-separated + bias-free rejection sampling).
/// Every operation uses an explicit 1-byte domain-separation tag:
///   - init(header): st = SHA256(header)  (binds "whir-m1-v2" + full geometry/ZK/PoW WhirConfig)
///   - observe(msg): st = SHA256(st || 0x00 || msg)
///   - squeeze_ef(): loop { st = SHA256(st || 0x01); v0,v1,v2 = u64le(st[0..24]); if max(v0,v1,v2) < P { return EF([v0,v1,v2]); } }
///   - squeeze_queries(n, mask): for b=0..ceil(n/8): h = SHA256(base_st || [0x02, b]); extract u32le & mask; st = last h
///   - pow(bits): h = SHA256(st || 0x03 || nonce_u64le); require u32le(h[0..4]) < (1 << (32 - bits)); st = h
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
                    let v = u32::from_le_bytes(h[4*j..4*j+4].try_into().unwrap());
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

    /// Advance transcript state with an arbitrary PoW nonce without checking threshold (used for PoW defect proofs).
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
            #[cfg(target_feature = "simd128")]
            let nonce = hasher.grind_simd128(thresh);
            #[cfg(not(target_feature = "simd128"))]
            let nonce = {
                let mut n = 0u64;
                loop {
                    if hasher.check_u32le(n) < thresh {
                        break n;
                    }
                    n += 1;
                }
            };
            self.st = sha256_41(&st, nonce);
            return nonce;
        }

        #[cfg(not(target_arch = "wasm32"))]
        {
            // Fast single-thread path for small bits
            if bits <= 18 {
                let mut nonce = 0u64;
                loop {
                    if hasher.check_u32le(nonce) < thresh {
                        self.st = sha256_41(&st, nonce);
                        return nonce;
                    }
                    nonce += 1;
                }
            }

            // Parallel deterministic-lowest-nonce grind across all threads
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
                            for nonce in start..end {
                                if h_ref.check_u32le(nonce) < thresh {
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
        .map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap())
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
    let mut m41 = Vec::new();
    m41.extend_from_slice(&a);
    m41.push(0x03);
    m41.extend_from_slice(&123456789u64.to_le_bytes());
    assert_eq!(sha256_41(&a, 123456789), sha256(&m41));
    let ph = PowHasher::new(&a);
    let h_ref = sha256_41(&a, 123456789);
    assert_eq!(ph.check_u32le(123456789), u32::from_le_bytes(h_ref[0..4].try_into().unwrap()));
}
