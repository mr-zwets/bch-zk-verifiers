//! Multi-Chunk IVC Safe `#![no_std]` Rust Guests (`linker_chunk.ld`, `K = 8` & `K = 16` chunks):
//! 1. `run_rollup_pq_32tx` (`K = 8` chunks, ~24k–30k cycles, ~840 native Poseidon2 calls):
//!    32-tx / 16-account Poseidon2 Merkle Rollup + 4 independent 128-bit Post-Quantum `WOTS+C`
//!    (`EUF-CMA`, key-rotating, `CTX`-bound) committee signatures.
//! 2. `run_spv_header_chain` (`K = 16` chunks, ~55k–62k cycles):
//!    4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier (real FIPS 180-4 double-SHA-256
//!    across 4 chained 80-byte headers + `prev_hash` linkage + compact `nBits` PoW target check
//!    + monotonic `nTime` + live `CTX` binding).

use crate::abi::HostIo;
use crate::rollup_p2::{
    Account, DOMAIN_P2_LEAF2, DOMAIN_P2_STATE, DOMAIN_WOTS_CHAIN, DOMAIN_WOTS_MSG, DOMAIN_WOTS_PK,
    FEE_DENOM, HALF_FEE_DENOM, WOTS_L, WOTS_MAX_STEP, WOTS_TARGET_SUM,
};
use crate::sha256::{compress_schedule, reset_iv};

pub const ROLLUP16_ACCOUNTS: usize = 16;
pub const ROLLUP16_MAX_TX: usize = 32;
pub const ROLLUP16_SIGNERS: usize = 4;
pub const DOMAIN_COMMITTEE_PK: u32 = 0x4350_4B34; // "CPK4"
pub const DOMAIN_SPV_ANCHOR: u32 = 0x5350_5641;   // "SPVA"
pub const DOMAIN_SPV_BIND: u32 = 0x5350_5634;     // "SPV4"

#[inline(never)]
fn compress_pair<IO: HostIo>(io: &mut IO, left: &[u32; 8], right: &[u32; 8], out: &mut [u32; 8]) {
    let buf = [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
    ];
    io.poseidon2_compress(&buf, out);
}

/// 16-account paired Poseidon2 binary Merkle tree (8 paired leaves -> 4 -> 2 -> 1 + meta = 16 P2 calls).
#[inline(never)]
pub fn compute_p2_state_root_16<IO: HostIo>(
    io: &mut IO,
    accounts: &[Account; ROLLUP16_ACCOUNTS],
    fee_pool: u32,
    out: &mut [u32; 8],
) {
    let mut leaf_in = [
        DOMAIN_P2_LEAF2, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut pair = [0u32; 16];
    let mut mid = [[0u32; 8]; 4];

    // 4 subtrees of 4 accounts each (2 paired leaves -> 1 parent)
    let mut g = 0usize;
    while g < 4 {
        let a0 = 4 * g;
        leaf_in[1] = (2 * g) as u32;
        leaf_in[2] = accounts[a0].bal;
        leaf_in[3] = accounts[a0].nonce;
        leaf_in[4] = accounts[a0 + 1].bal;
        leaf_in[5] = accounts[a0 + 1].nonce;
        io.poseidon2_compress_lo(&leaf_in, &mut pair);

        leaf_in[1] = (2 * g + 1) as u32;
        leaf_in[2] = accounts[a0 + 2].bal;
        leaf_in[3] = accounts[a0 + 2].nonce;
        leaf_in[4] = accounts[a0 + 3].bal;
        leaf_in[5] = accounts[a0 + 3].nonce;
        io.poseidon2_compress_hi(&leaf_in, &mut pair);

        io.poseidon2_compress(&pair, &mut mid[g]);
        g += 1;
    }

    let mut q0 = [0u32; 8];
    let mut q1 = [0u32; 8];
    compress_pair(io, &mid[0], &mid[1], &mut q0);
    compress_pair(io, &mid[2], &mid[3], &mut q1);

    let mut root_only = [0u32; 8];
    compress_pair(io, &q0, &q1, &mut root_only);
    let meta = [DOMAIN_P2_STATE, ROLLUP16_ACCOUNTS as u32, fee_pool, 0, 0, 0, 0, 0];
    compress_pair(io, &root_only, &meta, out);
}

/// 4-leaf Poseidon2 Merkle root of 4 256-bit WOTS+C public keys (`4` P2 calls).
#[inline(never)]
fn hash_committee_4<IO: HostIo>(io: &mut IO, pks: &[[u32; 8]; 4], out: &mut [u32; 8]) {
    let mut l = [0u32; 8];
    let mut r = [0u32; 8];
    compress_pair(io, &pks[0], &pks[1], &mut l);
    compress_pair(io, &pks[2], &pks[3], &mut r);
    let mut top = [0u32; 8];
    compress_pair(io, &l, &r, &mut top);
    let dom = [DOMAIN_COMMITTEE_PK, ROLLUP16_SIGNERS as u32, 0, 0, 0, 0, 0, 0];
    compress_pair(io, &top, &dom, out);
}

/// Verify ONE 128-bit PQ `WOTS+C` signature (`w = 16, L = 36, S = 360, V = 180` exact chain steps)
/// starting at witness offset `wit_base`, returning the recovered `pk_root` (`200` P2 calls).
/// Witness layout at `wit_base` (`151` words):
///   `[ctr, ps0, ps1, ps2, ps3, salt0, salt1, sig_chain_0[4], ..., sig_chain_35[4]]`
#[inline(never)]
fn verify_one_wots_c<IO: HostIo>(
    io: &mut IO,
    h_msg: &[u32; 8],
    signer_id: u32,
    wit_base: u32,
    pk_out: &mut [u32; 8],
) -> Result<(), u32> {
    let ctr = io.read_wit(wit_base);
    let ps0 = io.read_wit(wit_base + 1);
    let ps1 = io.read_wit(wit_base + 2);
    let ps2 = io.read_wit(wit_base + 3);
    let ps3 = io.read_wit(wit_base + 4);
    let salt0 = io.read_wit(wit_base + 5);
    let salt1 = io.read_wit(wit_base + 6);

    let msg_hdr = [DOMAIN_WOTS_MSG ^ signer_id, ctr, ps0, ps1, ps2, ps3, salt0, salt1];
    let mut digest = [0u32; 8];
    compress_pair(io, &msg_hdr, h_msg, &mut digest);

    let mut pk_buf = [
        DOMAIN_WOTS_PK, ps0, ps1, ps2, ps3, WOTS_L as u32, signer_id, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut chain_buf = [
        0, 0, 0, 0,
        0, 0, 0, 0,
        DOMAIN_WOTS_CHAIN, ps0, ps1, ps2, ps3, 0, 0, 0, 0, 0, 0, 0,
    ];

    let mut wit_cursor = wit_base + 7;
    let mut sum = 0u32;
    let mut ch = 0u32;
    let mut wi = 0usize;
    while wi < 5 {
        let mut word = digest[wi];
        let pairs = if wi < 4 { 4u32 } else { 2u32 };
        let mut p = 0u32;
        while p < pairs {
            let step0 = word & 0xf;
            word >>= 4;
            sum = sum.wrapping_add(step0);
            io.read_wit4_at4(wit_cursor, &mut chain_buf);
            chain_buf[13] = ch;
            io.poseidon2_wots_chain_shift4(&mut chain_buf, step0, WOTS_MAX_STEP);
            pk_buf[8] = chain_buf[4];
            pk_buf[9] = chain_buf[5];
            pk_buf[10] = chain_buf[6];
            pk_buf[11] = chain_buf[7];

            let step1 = word & 0xf;
            word >>= 4;
            sum = sum.wrapping_add(step1);
            io.read_wit4_at4(wit_cursor + 4, &mut chain_buf);
            wit_cursor += 8;
            chain_buf[13] = ch + 1;
            io.poseidon2_wots_chain_shift4(&mut chain_buf, step1, WOTS_MAX_STEP);
            pk_buf[12] = chain_buf[4];
            pk_buf[13] = chain_buf[5];
            pk_buf[14] = chain_buf[6];
            pk_buf[15] = chain_buf[7];
            io.poseidon2_compress_in_place(&mut pk_buf);

            ch += 2;
            p += 1;
        }
        wi += 1;
    }
    if sum != WOTS_TARGET_SUM {
        return Err(20 + signer_id);
    }
    let mut k = 0usize;
    while k < 8 {
        pk_out[k] = pk_buf[k];
        k += 1;
    }
    Ok(())
}

/// Guest 1 (`K = 8` chunks): **32-tx / 16-account Poseidon2 Merkle Rollup + 4 independent 128-bit PQ `WOTS+C`
/// (`EUF-CMA`, key-rotating, `CTX`-bound) committee signatures**!
///
/// Witness layout (`wit`):
/// - `0`: `old_fee_pool`
/// - `1..33`: `16` accounts (`bal, nonce`)
/// - `33`: `n_tx` (`1..=32`)
/// - `34 .. 34 + 5*n_tx`: transactions (`from, to, amount, expected_nonce, fee_bps`)
/// - `sig_base = 34 + 5*n_tx`:
///     * `0..32`: `4` `next_pk_root[s]` (`8` words each)
///     * `32 + 151*s .. 32 + 151*(s+1)`: signer `s ∈ 0..4` `WOTS+C` signature (`151` words each)
/// Public inputs (`pub_in[0..8]`): `old_root = H(old_state_root || committee_old_pk_root)`.
/// Public outputs (`pub_out[0..8]`): `new_root = H(new_state_root || committee_next_pk_root)`.
pub fn run_rollup_pq_32tx<IO: HostIo>(io: &mut IO) -> u32 {
    let old_fee_pool = io.read_wit(0);
    let mut accounts = [Account { bal: 0, nonce: 0 }; ROLLUP16_ACCOUNTS];
    let mut init_sum = old_fee_pool;

    let mut i = 0usize;
    while i < ROLLUP16_ACCOUNTS {
        let bal = io.read_wit(1 + 2 * (i as u32));
        let nonce = io.read_wit(2 + 2 * (i as u32));
        accounts[i] = Account { bal, nonce };
        match init_sum.checked_add(bal) {
            Some(s) => init_sum = s,
            None => return 2,
        }
        i += 1;
    }

    let mut old_state_root = [0u32; 8];
    compute_p2_state_root_16(io, &accounts, old_fee_pool, &mut old_state_root);

    let n_tx = io.read_wit(33);
    if n_tx == 0 || (n_tx as usize) > ROLLUP16_MAX_TX {
        return 4;
    }

    let mut fee_pool = old_fee_pool;
    let mut t = 0u32;
    while t < n_tx {
        let base = 34 + 5 * t;
        let from_u32 = io.read_wit(base);
        let to_u32 = io.read_wit(base + 1);
        let amount = io.read_wit(base + 2);
        let expected_nonce = io.read_wit(base + 3);
        let fee_bps = io.read_wit(base + 4);

        if from_u32 >= (ROLLUP16_ACCOUNTS as u32)
            || to_u32 >= (ROLLUP16_ACCOUNTS as u32)
            || from_u32 == to_u32
            || amount == 0
            || fee_bps >= FEE_DENOM
        {
            return 5;
        }
        let from = (from_u32 as usize) & 15;
        let to = (to_u32 as usize) & 15;

        if accounts[from].nonce != expected_nonce {
            return 6;
        }
        if accounts[from].bal < amount {
            return 7;
        }

        let prod_u64 = (amount as u64).wrapping_mul(fee_bps as u64);
        if (prod_u64 >> 32) != 0 {
            return 8;
        }
        let prod = prod_u64 as u32;
        let mut fee = prod / FEE_DENOM;
        let rem = prod % FEE_DENOM;
        if rem >= HALF_FEE_DENOM && fee < amount {
            fee = fee.wrapping_add(1);
        }
        let net = amount.wrapping_sub(fee);

        let new_to_bal = match accounts[to].bal.checked_add(net) {
            Some(v) => v,
            None => return 9,
        };
        let new_pool = match fee_pool.checked_add(fee) {
            Some(v) => v,
            None => return 10,
        };
        let new_nonce = match accounts[from].nonce.checked_add(1) {
            Some(v) => v,
            None => return 11,
        };

        accounts[from].bal = accounts[from].bal.wrapping_sub(amount);
        accounts[from].nonce = new_nonce;
        accounts[to].bal = new_to_bal;
        fee_pool = new_pool;
        t += 1;
    }

    let mut final_sum = fee_pool;
    let mut j = 0usize;
    while j < ROLLUP16_ACCOUNTS {
        match final_sum.checked_add(accounts[j].bal) {
            Some(s) => final_sum = s,
            None => return 12,
        }
        j += 1;
    }
    if final_sum != init_sum {
        return 13;
    }

    let mut new_state_root = [0u32; 8];
    compute_p2_state_root_16(io, &accounts, fee_pool, &mut new_state_root);

    let sig_base = 34 + 5 * n_tx;
    let mut pub_old_root = [0u32; 8];
    let mut ctx = [0u32; 8];
    let mut k = 0usize;
    while k < 8 {
        pub_old_root[k] = io.read_pub(k as u32);
        ctx[k] = io.read_ctx(k as u32);
        k += 1;
    }

    // Read 4 rotated next public keys & hash into `next_committee_root`
    let mut next_pks = [[0u32; 8]; ROLLUP16_SIGNERS];
    let mut s = 0usize;
    while s < ROLLUP16_SIGNERS {
        let mut w = 0usize;
        while w < 8 {
            next_pks[s][w] = io.read_wit(sig_base + (8 * s + w) as u32);
            w += 1;
        }
        s += 1;
    }
    let mut next_committee_root = [0u32; 8];
    hash_committee_4(io, &next_pks, &mut next_committee_root);

    let mut new_root = [0u32; 8];
    compress_pair(io, &new_state_root, &next_committee_root, &mut new_root);

    // Common message digest signed by all 4 PQ committee signers (bound to old_root, new_root, live CTX!)
    let mut h1 = [0u32; 8];
    compress_pair(io, &pub_old_root, &new_root, &mut h1);
    let mut h_msg = [0u32; 8];
    compress_pair(io, &h1, &ctx, &mut h_msg);

    // Verify all 4 independent 128-bit PQ WOTS+C signatures (4 * 180 = 720 chain hashes!)
    let mut old_pks = [[0u32; 8]; ROLLUP16_SIGNERS];
    let mut s2 = 0usize;
    while s2 < ROLLUP16_SIGNERS {
        let off = sig_base + 32 + 151 * (s2 as u32);
        if let Err(code) = verify_one_wots_c(io, &h_msg, s2 as u32, off, &mut old_pks[s2]) {
            return code;
        }
        s2 += 1;
    }

    let mut old_committee_root = [0u32; 8];
    hash_committee_4(io, &old_pks, &mut old_committee_root);

    let mut computed_old_root = [0u32; 8];
    compress_pair(io, &old_state_root, &old_committee_root, &mut computed_old_root);

    let mut diff = 0u32;
    let mut q = 0usize;
    while q < 8 {
        diff |= computed_old_root[q] ^ pub_old_root[q];
        q += 1;
    }
    if diff != 0 {
        return 30;
    }

    let mut o = 0usize;
    while o < 8 {
        io.write_out(o as u32, new_root[o]);
        o += 1;
    }
    0
}

// =========================================================================
// Guest 2 (`K = 16` chunks): 4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier
// =========================================================================

pub const SPV_N_HEADERS: usize = 4;

/// Compute real FIPS 180-4 Double-SHA-256 (`SHA256(SHA256(header_80B))`) of an 80-byte
/// Bitcoin/BCH block header supplied as 20 big-endian u32 words (each word = 4 consecutive
/// raw header bytes packed big-endian for direct SHA-256 block ingestion).
/// Outputs `hash_be[0..8]` (standard SHA-256 digest words; bytes 0..32 in wire order).
#[inline(never)]
pub fn double_sha256_header80(hdr_be: &[u32; 20], w: &mut [u32; 64], out_be: &mut [u32; 8]) {
    let mut st = [0u32; 8];
    reset_iv(&mut st);

    // Block 0: bytes 0..64 (`hdr_be[0..16]`)
    let mut i = 0usize;
    while i < 16 {
        w[i] = hdr_be[i];
        i += 1;
    }
    compress_schedule(&mut st, w);

    // Block 1: bytes 64..80 (`hdr_be[16..20]`) + 0x8000_0000 + zeros + bit_len (640 = 0x280)
    w[0] = hdr_be[16];
    w[1] = hdr_be[17];
    w[2] = hdr_be[18];
    w[3] = hdr_be[19];
    w[4] = 0x8000_0000;
    let mut j = 5usize;
    while j < 15 {
        w[j] = 0;
        j += 1;
    }
    w[15] = 640; // 80 * 8 bits
    compress_schedule(&mut st, w);

    // Outer SHA-256 on the 32-byte inner digest (`st[0..8]`)
    let mut k = 0usize;
    while k < 8 {
        w[k] = st[k];
        k += 1;
    }
    w[8] = 0x8000_0000;
    let mut m = 9usize;
    while m < 15 {
        w[m] = 0;
        m += 1;
    }
    w[15] = 256; // 32 * 8 bits
    reset_iv(out_be);
    compress_schedule(out_be, w);
}

/// Decode Bitcoin compact `nBits` (`u32` little-endian header field) into a 256-bit
/// big-endian unsigned target `target_be[0..8]` (`target_be[0]` is most-significant word).
/// Enforces standard Bitcoin Core / BCHN validity (`mant != 0`, sign bit clear, `exp <= 32`).
#[inline(never)]
pub fn decode_nbits_target_be(nbits: u32, target_be: &mut [u32; 8]) -> Result<(), u32> {
    let mut i = 0usize;
    while i < 8 {
        target_be[i] = 0;
        i += 1;
    }
    let exp = (nbits >> 24) as usize;
    let mant = nbits & 0x007f_ffff;
    if mant == 0 || (nbits & 0x0080_0000) != 0 || exp > 32 {
        return Err(40);
    }
    // Value is `mant * 256^(exp - 3)` (or `mant >> (8*(3 - exp))` for exp < 3)
    if exp <= 3 {
        let shift = 8 * (3 - exp);
        target_be[7] = mant >> shift;
        return Ok(());
    }
    // Place the 3 bytes of `mant` at byte positions `(32 - exp) .. (32 - exp + 3)` in big-endian 32-byte array
    let start_byte = 32 - exp;
    let b0 = (mant >> 16) & 0xff;
    let b1 = (mant >> 8) & 0xff;
    let b2 = mant & 0xff;
    let bytes = [b0, b1, b2];
    let mut bi = 0usize;
    while bi < 3 {
        let pos = start_byte + bi;
        if pos < 32 {
            let word_idx = pos >> 2;
            let shift = (3 - (pos & 3)) << 3;
            target_be[word_idx] |= bytes[bi] << shift;
        }
        bi += 1;
    }
    Ok(())
}

/// Unsigned 256-bit big-endian comparison: returns `true` iff `a <= b`.
#[inline(never)]
pub fn u256_be_le(a: &[u32; 8], b: &[u32; 8]) -> bool {
    let mut i = 0usize;
    while i < 8 {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Convert a 32-byte SHA-256 digest (8 big-endian words, wire order = Bitcoin internal LE order)
/// into its 256-bit big-endian numeric value (reversed byte order for Bitcoin PoW comparison).
#[inline(never)]
fn hash_wire_to_pow_be(h_wire: &[u32; 8], pow_be: &mut [u32; 8]) {
    let mut i = 0usize;
    while i < 8 {
        pow_be[i] = h_wire[7 - i].swap_bytes();
        i += 1;
    }
}

/// Guest 2 (`K = 16` chunks): **4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier**!
///
/// Public inputs (`pub_in[0..8]`):
/// - `Poseidon2(DOMAIN_SPV_ANCHOR || max_nbits || anchor_prev_hash[0..8])` committing to BOTH
///   the 256-bit `anchor_prev_hash` and the compact `max_nbits` difficulty ceiling!
///
/// Private witness (`wit[0..89]`):
/// - `0..8`: `anchor_prev_hash` (`8` big-endian u32 words matching raw wire bytes `header0[4..36]`)
/// - `8`: `max_nbits` (compact `nBits` difficulty ceiling; every header's decoded target must be `<= target(max_nbits)`)
/// - `9..89`: `4` consecutive 80-byte Bitcoin/BCH headers (`20` big-endian u32 words each)
///   * `hdr[0]` = version (wire bytes 0..4)
///   * `hdr[1..9]` = `prevBlockHash` (wire bytes 4..36)
///   * `hdr[9..17]` = `merkleRoot` (wire bytes 36..68)
///   * `hdr[17]` = `nTime` (wire bytes 68..72 -> LE u32 via `swap_bytes()`)
///   * `hdr[18]` = `nBits` (wire bytes 72..76 -> LE u32 via `swap_bytes()`)
///   * `hdr[19]` = `nNonce` (wire bytes 76..80)
///
/// Public outputs (`pub_out[0..8]`):
/// - `Poseidon2(Poseidon2(DOMAIN_SPV_BIND || SPV_N_HEADERS || tip_hash_wire[0..8]) || ctx[0..8])`
///   binding the verified 4-header FIPS 180-4 Double-SHA-256 PoW tip directly to the live CashToken `CTX`!
pub fn run_spv_header_chain<IO: HostIo>(io: &mut IO) -> u32 {
    let mut expected_prev = [0u32; 8];
    let mut i = 0usize;
    while i < 8 {
        expected_prev[i] = io.read_wit(i as u32);
        i += 1;
    }
    let max_nbits = io.read_wit(8);

    // 0. Verify anchor commitment `P2(DOMAIN_SPV_ANCHOR, max_nbits, 0..0 || anchor_prev_hash) == pub_in[0..8]`
    let anc_hdr = [DOMAIN_SPV_ANCHOR, max_nbits, SPV_N_HEADERS as u32, 0, 0, 0, 0, 0];
    let mut anc_digest = [0u32; 8];
    compress_pair(io, &anc_hdr, &expected_prev, &mut anc_digest);

    let mut anc_diff = 0u32;
    let mut pi = 0usize;
    while pi < 8 {
        anc_diff |= anc_digest[pi] ^ io.read_pub(pi as u32);
        pi += 1;
    }
    if anc_diff != 0 {
        return 45;
    }

    let mut max_target = [0u32; 8];
    if let Err(code) = decode_nbits_target_be(max_nbits, &mut max_target) {
        return code;
    }

    let mut w = [0u32; 64];
    let mut hdr = [0u32; 20];
    let mut cur_hash = [0u32; 8];
    let mut pow_be = [0u32; 8];
    let mut hdr_target = [0u32; 8];
    let mut prev_ntime = 0u32;

    let mut h = 0usize;
    while h < SPV_N_HEADERS {
        let base = 9u32 + (h * 20) as u32;
        let mut j = 0usize;
        while j < 20 {
            hdr[j] = io.read_wit(base + (j as u32));
            j += 1;
        }

        // 1. Strict `prevBlockHash` linkage (`hdr[1..9] == expected_prev`)
        let mut diff = 0u32;
        let mut k = 0usize;
        while k < 8 {
            diff |= hdr[1 + k] ^ expected_prev[k];
            k += 1;
        }
        if diff != 0 {
            return 50 + (h as u32);
        }

        // 2. Monotonic `nTime` check
        let ntime = hdr[17].swap_bytes();
        if h > 0 && ntime < prev_ntime {
            return 60 + (h as u32);
        }
        prev_ntime = ntime;

        // 3. Compact `nBits` PoW target validity + ceiling check (`hdr_target <= max_target`)
        let nbits = hdr[18].swap_bytes();
        if let Err(code) = decode_nbits_target_be(nbits, &mut hdr_target) {
            return code;
        }
        if !u256_be_le(&hdr_target, &max_target) {
            return 70 + (h as u32);
        }

        // 4. Real FIPS 180-4 Double-SHA-256 of the 80-byte header + PoW target check (`hash_be <= hdr_target`)
        double_sha256_header80(&hdr, &mut w, &mut cur_hash);
        hash_wire_to_pow_be(&cur_hash, &mut pow_be);
        if !u256_be_le(&pow_be, &hdr_target) {
            return 80 + (h as u32);
        }

        // Advance `expected_prev = cur_hash`
        let mut c = 0usize;
        while c < 8 {
            expected_prev[c] = cur_hash[c];
            c += 1;
        }
        h += 1;
    }

    // 5. Bind verified 4-header PoW tip (`cur_hash`) + live `CTX` (`8` words) via native Poseidon2
    let mut ctx = [0u32; 8];
    let mut ci = 0usize;
    while ci < 8 {
        ctx[ci] = io.read_ctx(ci as u32);
        ci += 1;
    }
    let bind_hdr = [DOMAIN_SPV_BIND, SPV_N_HEADERS as u32, max_nbits, 0, 0, 0, 0, 0];
    let mut tip_tag = [0u32; 8];
    compress_pair(io, &bind_hdr, &cur_hash, &mut tip_tag);
    let mut out_bind = [0u32; 8];
    compress_pair(io, &tip_tag, &ctx, &mut out_bind);

    let mut o = 0usize;
    while o < 8 {
        io.write_out(o as u32, out_bind[o]);
        o += 1;
    }
    0
}
