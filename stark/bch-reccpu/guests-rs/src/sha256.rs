//! Pure safe `#![no_std]` FIPS 180-4 SHA-256 implementation for RV32IM guests.
//!
//! Designed for compact RV32IM codegen (zero `u64` division, zero `core::fmt`,
//! zero `memcpy` bloat, statically provable array bounds so zero panic/trap branches).

/// FIPS 180-4 initial hash values `H0..H7`.
pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// FIPS 180-4 round constants `K[0..64]`.
pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Initialize `state` in-place to the FIPS 180-4 IV (avoids `memcpy` of `IV`).
#[inline(always)]
pub fn reset_iv(state: &mut [u32; 8]) {
    state[0] = 0x6a09e667;
    state[1] = 0xbb67ae85;
    state[2] = 0x3c6ef372;
    state[3] = 0xa54ff53a;
    state[4] = 0x510e527f;
    state[5] = 0x9b05688c;
    state[6] = 0x1f83d9ab;
    state[7] = 0x5be0cd19;
}

/// Compress a single 64-byte big-endian block stored in `w[0..16]` into `state`.
/// Expands `w[16..64]` in-place (caller provides the 64-word schedule buffer, avoiding
/// hidden `memcpy`/`memset` calls).
#[inline(never)]
pub fn compress_schedule(state: &mut [u32; 8], w: &mut [u32; 64]) {
    let mut i = 16usize;
    while i < 64 {
        let wm15 = w[i - 15];
        let wm2 = w[i - 2];
        let s0 = wm15.rotate_right(7) ^ wm15.rotate_right(18) ^ (wm15 >> 3);
        let s1 = wm2.rotate_right(17) ^ wm2.rotate_right(19) ^ (wm2 >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
        i += 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    let mut r = 0usize;
    while r < 64 {
        let big_s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(big_s1)
            .wrapping_add(ch)
            .wrapping_add(K[r])
            .wrapping_add(w[r]);
        let big_s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = big_s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        r += 1;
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

/// Compute FIPS 180-4 SHA-256 of a single-block (`0 <= msg_len <= 55` bytes) message
/// already packed into `w[0..14]` (with unused words in `0..14` zeroed), writing the
/// 8-word digest into `out`.
#[inline(never)]
pub fn sha256_padded_single_block_into(w: &mut [u32; 64], msg_len: u32, out: &mut [u32; 8]) {
    let pad_word = ((msg_len >> 2) as usize) & 15;
    let pad_byte = msg_len & 3;
    if pad_byte == 0 {
        w[pad_word] = 0x8000_0000;
    } else {
        let keep_shift = (4 - pad_byte) << 3;
        let mask = 0xffff_ffffu32 << keep_shift;
        w[pad_word] = (w[pad_word] & mask) | (0x80u32 << (keep_shift - 8));
    }
    w[14] = 0;
    w[15] = msg_len << 3;

    reset_iv(out);
    compress_schedule(out, w);
}

/// FIPS 180-4 SHA-256 single-block compression of two 256-bit Merkle children `left || right`
/// (`64` bytes = `16 × u32`) into `out`, using standard SHA-256 compression (`IV` -> `out`).
#[inline(never)]
pub fn sha256_compress_pair_into(
    w: &mut [u32; 64],
    left: &[u32; 8],
    right: &[u32; 8],
    out: &mut [u32; 8],
) {
    let mut i = 0usize;
    while i < 8 {
        w[i] = left[i];
        w[8 + i] = right[i];
        i += 1;
    }
    reset_iv(out);
    compress_schedule(out, w);
}

/// Compute full FIPS 180-4 SHA-256 of an arbitrary byte slice (host tests & reference checks).
pub fn sha256_bytes(msg: &[u8]) -> [u32; 8] {
    let mut state = [0u32; 8];
    reset_iv(&mut state);
    let mut sched = [0u32; 64];
    let len = msg.len();
    let mut offset = 0usize;

    while offset + 64 <= len {
        let mut w = 0usize;
        while w < 16 {
            let b = offset + 4 * w;
            sched[w] = ((msg[b] as u32) << 24)
                | ((msg[b + 1] as u32) << 16)
                | ((msg[b + 2] as u32) << 8)
                | (msg[b + 3] as u32);
            w += 1;
        }
        compress_schedule(&mut state, &mut sched);
        offset += 64;
    }

    let rem = len - offset;
    let mut tail = [0u8; 64];
    let mut i = 0usize;
    while i < rem {
        tail[i] = msg[offset + i];
        i += 1;
    }
    tail[rem] = 0x80;

    let bit_len = (len as u64) << 3;
    if rem >= 56 {
        let mut w = 0usize;
        while w < 16 {
            let b = 4 * w;
            sched[w] = ((tail[b] as u32) << 24)
                | ((tail[b + 1] as u32) << 16)
                | ((tail[b + 2] as u32) << 8)
                | (tail[b + 3] as u32);
            w += 1;
        }
        compress_schedule(&mut state, &mut sched);
        tail = [0u8; 64];
    }

    let mut w = 0usize;
    while w < 14 {
        let b = 4 * w;
        sched[w] = ((tail[b] as u32) << 24)
            | ((tail[b + 1] as u32) << 16)
            | ((tail[b + 2] as u32) << 8)
            | (tail[b + 3] as u32);
        w += 1;
    }
    sched[14] = (bit_len >> 32) as u32;
    sched[15] = bit_len as u32;
    compress_schedule(&mut state, &mut sched);
    state
}

/// Guest entrypoint logic for `rust_sha256.elf`, parameterized over `HostIo` for host testing.
///
/// I/O ABI:
/// - `priv_wit[0]`     = `msg_len` (`0 <= msg_len <= 55`)
/// - `priv_wit[1..]`   = big-endian packed `u32` message words
/// - `pub_in[0..8]`    = expected 256-bit SHA-256 digest (`8 × u32`)
/// - `pub_out[0..8]`   = computed 256-bit SHA-256 digest (`8 × u32`)
/// - `exit_code`       = `0` iff `computed == expected`, else `1` (or `2` if `msg_len > 55`)
pub fn run_sha256_preimage<IO: crate::abi::HostIo>(io: &mut IO) -> u32 {
    let msg_len = io.read_wit(0);
    if msg_len > 55 {
        return 2;
    }

    let mut w = [0u32; 64];
    let n_words = ((msg_len + 3) >> 2) as usize;
    let mut i = 0usize;
    while i < 14 {
        if i < n_words {
            w[i] = io.read_wit(1 + (i as u32));
        }
        i += 1;
    }

    let mut digest = [0u32; 8];
    sha256_padded_single_block_into(&mut w, msg_len, &mut digest);

    let mut diff = 0u32;
    let mut k = 0usize;
    while k < 8 {
        let expected = io.read_pub(k as u32);
        io.write_out(k as u32, digest[k]);
        diff |= digest[k] ^ expected;
        k += 1;
    }

    if diff == 0 { 0 } else { 1 }
}

/// Pack a byte slice (`<= 55` bytes) into `[msg_len, w0, w1, ...]` matching `emu::pack_sha256_witness`.
#[cfg(test)]
pub fn pack_witness(msg: &[u8]) -> Vec<u32> {
    assert!(msg.len() <= 55);
    let n_words = (msg.len() + 3) / 4;
    let mut wit = Vec::with_capacity(1 + n_words);
    wit.push(msg.len() as u32);
    for w in 0..n_words {
        let mut word = 0u32;
        for b in 0..4 {
            let idx = 4 * w + b;
            let byte = if idx < msg.len() { msg[idx] } else { 0 };
            word |= (byte as u32) << (24 - 8 * b);
        }
        wit.push(word);
    }
    wit
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::HostIo;

    struct MockIo {
        pub_in: Vec<u32>,
        priv_wit: Vec<u32>,
        pub_out: [u32; 8],
    }

    impl HostIo for MockIo {
        fn read_pub(&mut self, idx: u32) -> u32 {
            *self.pub_in.get(idx as usize).unwrap_or(&0)
        }
        fn read_wit(&mut self, idx: u32) -> u32 {
            *self.priv_wit.get(idx as usize).unwrap_or(&0)
        }
        fn write_out(&mut self, idx: u32, val: u32) {
            self.pub_out[idx as usize] = val;
        }
        fn poseidon2_compress(&mut self, _inp: &[u32; 16], _out: &mut [u32; 8]) {
            unimplemented!("sha256 test does not use poseidon2_compress");
        }
    }

    #[test]
    fn test_fips_180_4_abc() {
        let expected: [u32; 8] = [
            0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
            0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad,
        ];
        assert_eq!(sha256_bytes(b"abc"), expected);

        let mut io = MockIo {
            pub_in: expected.to_vec(),
            priv_wit: pack_witness(b"abc"),
            pub_out: [0; 8],
        };
        assert_eq!(run_sha256_preimage(&mut io), 0);
        assert_eq!(io.pub_out, expected);

        let mut bad = expected.to_vec();
        bad[0] ^= 1;
        let mut io_bad = MockIo {
            pub_in: bad,
            priv_wit: pack_witness(b"abc"),
            pub_out: [0; 8],
        };
        assert_eq!(run_sha256_preimage(&mut io_bad), 1);
        assert_eq!(io_bad.pub_out, expected);
    }

    #[test]
    fn test_verifier_cash_test_vector() {
        let msg = b"verifier.cash-rv32im-sha256-test";
        // Independently verified via `printf "verifier.cash-rv32im-sha256-test" | sha256sum`:
        // 55d7a3b9d7ddad9fd289797892f46c501e13e3ac7f4ff7b9e7c5f04a72899cd3
        let expected: [u32; 8] = [
            0x55d7a3b9, 0xd7ddad9f, 0xd2897978, 0x92f46c50,
            0x1e13e3ac, 0x7f4ff7b9, 0xe7c5f04a, 0x72899cd3,
        ];
        assert_eq!(sha256_bytes(msg), expected);
        let mut io = MockIo {
            pub_in: expected.to_vec(),
            priv_wit: pack_witness(msg),
            pub_out: [0; 8],
        };
        assert_eq!(run_sha256_preimage(&mut io), 0);
        assert_eq!(io.pub_out, expected);
    }

    #[test]
    fn test_fips_180_4_empty_and_multiblock() {
        let empty: [u32; 8] = [
            0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924,
            0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855,
        ];
        assert_eq!(sha256_bytes(b""), empty);

        let two_blk: [u32; 8] = [
            0x248d6a61, 0xd20638b8, 0xe5c02693, 0x0c3e6039,
            0xa33ce459, 0x64ff2167, 0xf6ecedd4, 0x19db06c1,
        ];
        assert_eq!(
            sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            two_blk
        );
    }
}
