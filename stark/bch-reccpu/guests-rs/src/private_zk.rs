//! Safe `#![no_std]` Rust Full-ZK Showcase Guests for Stage 5 (`L0B_M19_ZK_P2`):
//!
//! 1. `run_private_pool`: 16-level (`65,536`-note) Full-ZK 256-Bit Shielded Transfer + Live BCH CashToken `CTX`.
//!    - Secret witness (`READ_WIT`, `156` words):
//!        * `0`: `in_val`, `1`: `fee`, `2`: `out_val`, `3`: `leaf_idx`
//!        * `4..12`: full 256-bit `sk[0..8]`
//!        * `12..16`: 128-bit `in_blind[0..4]`
//!        * `16..24`: full 256-bit `rcpt_pk[0..8]`
//!        * `24..28`: 128-bit `out_blind[0..4]`
//!        * `28..156`: `16 × 8` `u32` Poseidon2 Merkle sibling path
//!    - Public inputs (`READ_PUB`): full 256-bit `merkle_root[0..8]` (`8` words) + live `CTX` (`8` words via `READ_CTX`).
//!    - Proves (zero 32b/64b truncation!):
//!        * `in_val >= fee`, `out_val + fee == in_val` (overflow-safe), `leaf_idx < 65,536`
//!        * 256-bit `pk[0..8] = P2([DOMAIN_POOL_PK, 0..0, sk[0..8]])`
//!        * 256-bit `cm_in[0..8] = P2([DOMAIN_POOL_CM, in_val, in_blind[0..4], 0, 0, pk[0..8]])`
//!        * 16-level Poseidon2 Merkle inclusion of `cm_in` matching full 256-bit `merkle_root[0..8]`
//!        * 256-bit `nullifier[0..8] = P2([DOMAIN_POOL_NULL, leaf_idx, 0..0, sk[0..8]])`
//!        * 256-bit `cm_out[0..8] = P2([DOMAIN_POOL_CM, out_val, out_blind[0..4], 0, 0, rcpt_pk[0..8]])`
//!        * Domain-separated 256-bit public output commitment `tx_out_hash[0..8]`:
//!            `h_nc = P2(nullifier[0..8] || cm_out[0..8])`
//!            `h_fc = P2([DOMAIN_POOL_OUT, fee, 0,0,0,0,0,0, ctx[0..8]])`
//!            `tx_out_hash = P2(h_nc[0..8] || h_fc[0..8])`
//!    - Outputs (`WRITE_OUT`): full 256-bit `tx_out_hash[0..8]` (`8` words).
//!    - Keeps `in_val`, `out_val`, `sk`, `pk`, `in_blind`, `out_blind`, `rcpt_pk`, `leaf_idx`, and all `16` Merkle siblings
//!      100% PRIVATE (while `fee`, `nullifier`, `cm_out`, `merkle_root`, and `ctx` are 256-bit cryptographically bound)!
//!
//! 2. `run_private_rollup`: Full-ZK Operator-Sequenced Balance-Hiding 4-Account / 4-Tx Poseidon2 Merkle Rollup
//!    + Live BCH CashToken `CTX` (for 128-bit PQ user-signed transfers see Stage 3B-P2 `rust_rollup_pq_signed.elf`).
//!    - Secret witness (`READ_WIT`, `48` words):
//!        * `0..4`: `init_bal[0..4]`
//!        * `4..20`: `old_salts[0..4][0..4]` (128-bit secret blinding salt per account for `old_root`)
//!        * `20..32`: `4` secret transfers `(from, to, amt)`
//!        * `32..48`: `new_salts[0..4][0..4]` (fresh 128-bit secret blinding salt per account for `new_root`)
//!    - Public inputs (`READ_PUB`): full 256-bit `old_root[0..8]` (`8` words) + live `CTX` (`8` words via `READ_CTX`).
//!    - Proves: salted 4-leaf Poseidon2 Merkle root == `old_root[0..8]` (`leaf_i = P2([DOMAIN_PRIV_LEAF, i, bal, 0, salt[0..4], 0..0])`),
//!      all 4 transfers valid (distinct accounts in `0..4`, `amt > 0`, `bal[from] >= amt`, overflow-safe),
//!      exact conservation `sum(final) == sum(init)`, fresh salted `new_root[0..8]`, and domain-separated output:
//!        `h_ctx = P2([DOMAIN_PRIV_BIND, 4, 0,0,0,0,0,0, ctx[0..8]])`
//!        `out_commit = P2(new_root[0..8] || h_ctx[0..8])`
//!    - Keeps ALL account balances, per-account blinding salts, senders, receivers, and transfer amounts 100% PRIVATE!

use crate::abi::HostIo;

pub const DOMAIN_POOL_PK: u32 = 0x504C_504B;   // "PLPK"
pub const DOMAIN_POOL_CM: u32 = 0x504C_434D;   // "PLCM"
pub const DOMAIN_POOL_NULL: u32 = 0x504C_4E4C; // "PLNL"
pub const DOMAIN_POOL_OUT: u32 = 0x504C_4F54;  // "PLOT"
pub const POOL_DEPTH: usize = 16;

pub const DOMAIN_PRIV_LEAF: u32 = 0x5052_4C46; // "PRLF"
pub const DOMAIN_PRIV_BIND: u32 = 0x5052_424E; // "PRBN"
pub const PRIV_ACCOUNTS: usize = 4;
pub const PRIV_TXS: usize = 4;

#[inline(never)]
fn read_wit4<IO: HostIo>(io: &mut IO, base: u32, dst: &mut [u32; 16], off: usize) {
    dst[off] = io.read_wit(base);
    dst[off + 1] = io.read_wit(base.wrapping_add(1));
    dst[off + 2] = io.read_wit(base.wrapping_add(2));
    dst[off + 3] = io.read_wit(base.wrapping_add(3));
}

#[inline(never)]
fn read_wit8<IO: HostIo>(io: &mut IO, base: u32, dst: &mut [u32; 16], off: usize) {
    dst[off] = io.read_wit(base);
    dst[off + 1] = io.read_wit(base.wrapping_add(1));
    dst[off + 2] = io.read_wit(base.wrapping_add(2));
    dst[off + 3] = io.read_wit(base.wrapping_add(3));
    dst[off + 4] = io.read_wit(base.wrapping_add(4));
    dst[off + 5] = io.read_wit(base.wrapping_add(5));
    dst[off + 6] = io.read_wit(base.wrapping_add(6));
    dst[off + 7] = io.read_wit(base.wrapping_add(7));
}

/// 16-level (`65,536`-note) Full-ZK 256-Bit Shielded Transfer + Live BCH CashToken `CTX` (`23` P2 calls).
#[inline(never)]
pub fn run_private_pool<IO: HostIo>(io: &mut IO) -> u32 {
    // 1. Read scalar note/transfer fields & check overflow-safe value conservation + leaf bound
    let in_val = io.read_wit(0);
    let fee = io.read_wit(1);
    let out_val = io.read_wit(2);
    let leaf_idx = io.read_wit(3);

    if in_val < fee {
        return 1;
    }
    match out_val.checked_add(fee) {
        Some(sum) if sum == in_val => {}
        _ => return 2,
    }
    if leaf_idx >= (1u32 << POOL_DEPTH) {
        return 3;
    }

    // 2. Derive full 256-bit pk[0..8] = P2([DOMAIN_POOL_PK, 0..0, sk[0..8]])
    //    and full 256-bit nullifier[0..8] = P2([DOMAIN_POOL_NULL, leaf_idx, 0..0, sk[0..8]])
    //    reusing `sk_buf[8..16]` directly (zero sk copy!).
    let mut sk_buf = [0u32; 16];
    sk_buf[0] = DOMAIN_POOL_PK;
    read_wit8(io, 4, &mut sk_buf, 8);

    // Put pk directly into cm_buf[8..16]!
    let mut cm_buf = [0u32; 16];
    io.poseidon2_compress_hi(&sk_buf, &mut cm_buf);

    // Derive full 256-bit nullifier directly into nc_pair[0..8]!
    sk_buf[0] = DOMAIN_POOL_NULL;
    sk_buf[1] = leaf_idx;
    let mut nc_pair = [0u32; 16];
    io.poseidon2_compress_lo(&sk_buf, &mut nc_pair);

    // 3. Derive full 256-bit cm_in = P2([DOMAIN_POOL_CM, in_val, in_blind[0..4], 0, 0, pk[0..8]])
    //    directly into pair[0..8] (even leaf) or pair[8..16] (odd leaf) for zero-copy Merkle climb!
    cm_buf[0] = DOMAIN_POOL_CM;
    cm_buf[1] = in_val;
    read_wit4(io, 12, &mut cm_buf, 2);
    let mut pair = [0u32; 16];
    if (leaf_idx & 1) == 0 {
        io.poseidon2_compress_lo(&cm_buf, &mut pair);
    } else {
        io.poseidon2_compress_hi(&cm_buf, &mut pair);
    }

    // 4. Verify 16-level Poseidon2 Merkle inclusion (65,536-note anonymity set; zero-copy in-place!)
    let mut wit_cursor = 28u32;
    let mut idx = leaf_idx;
    let mut lvl = 0usize;
    while lvl < POOL_DEPTH {
        let sib_off = if (idx & 1) != 0 { 0usize } else { 8usize };
        read_wit8(io, wit_cursor, &mut pair, sib_off);
        wit_cursor = wit_cursor.wrapping_add(8);
        idx >>= 1;
        lvl += 1;
        if lvl < POOL_DEPTH && (idx & 1) != 0 {
            io.poseidon2_compress_hi_in_place(&mut pair);
        } else {
            io.poseidon2_compress_in_place(&mut pair);
        }
    }

    // Final 256-bit Merkle root sits in pair[0..8]; verify ALL 8 words against public merkle_root[0..8]!
    let mut r_i = 0usize;
    while r_i < 8 {
        if pair[r_i] != io.read_pub(r_i as u32) {
            return 4;
        }
        r_i += 1;
    }

    // 5. Derive full 256-bit cm_out = P2([DOMAIN_POOL_CM, out_val, out_blind[0..4], 0, 0, rcpt_pk[0..8]])
    //    directly into nc_pair[8..16], then h_nc = P2(nullifier || cm_out) into pair[0..8]!
    cm_buf[1] = out_val;
    read_wit4(io, 24, &mut cm_buf, 2);
    read_wit8(io, 16, &mut cm_buf, 8);
    io.poseidon2_compress_hi(&cm_buf, &mut nc_pair);
    io.poseidon2_compress_lo(&nc_pair, &mut pair);

    // 6. Domain-separated fee + live CashToken CTX commitment (reusing `sk_buf` whose [2..8] are already 0!):
    //    h_fc = P2([DOMAIN_POOL_OUT, fee, 0,0,0,0,0,0, ctx[0..8]]) -> pair[8..16]
    sk_buf[0] = DOMAIN_POOL_OUT;
    sk_buf[1] = fee;
    let mut k = 0usize;
    while k < 8 {
        sk_buf[8 + k] = io.read_ctx(k as u32);
        k += 1;
    }
    io.poseidon2_compress_hi(&sk_buf, &mut pair);

    // 7. Final 256-bit public output commitment: tx_out_hash = P2(h_nc || h_fc) -> WRITE_OUT(0..8)
    io.poseidon2_compress_in_place(&mut pair);
    k = 0;
    while k < 8 {
        io.write_out(k as u32, pair[k]);
        k += 1;
    }
    0
}

/// Rolled zero-copy 4-leaf 128-bit-salted binary Poseidon2 Merkle root helper (`7` P2 calls).
/// Reads `4 × 4` `u32` secret blinding salts starting at witness offset `salt_wit_base`:
/// `leaf_i = P2([DOMAIN_PRIV_LEAF, i, bal[i], 0, salt[i][0..4], 0..0])`.
#[inline(never)]
fn compute_4acct_salted_merkle_root<IO: HostIo>(
    io: &mut IO,
    bals: &[u32; PRIV_ACCOUNTS],
    salt_wit_base: u32,
    out_lo_of: &mut [u32; 16],
) {
    let mut leaf_in = [DOMAIN_PRIV_LEAF, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut pair = [0u32; 16];
    let mut top = [0u32; 16];

    // Left pair: Leaf 0 -> pair[0..8], Leaf 1 -> pair[8..16], compress -> top[0..8]
    leaf_in[1] = 0;
    leaf_in[2] = bals[0];
    read_wit4(io, salt_wit_base, &mut leaf_in, 4);
    io.poseidon2_compress_lo(&leaf_in, &mut pair);

    leaf_in[1] = 1;
    leaf_in[2] = bals[1];
    read_wit4(io, salt_wit_base.wrapping_add(4), &mut leaf_in, 4);
    io.poseidon2_compress_hi(&leaf_in, &mut pair);
    io.poseidon2_compress_lo(&pair, &mut top);

    // Right pair: Leaf 2 -> pair[0..8], Leaf 3 -> pair[8..16], compress -> top[8..16]
    leaf_in[1] = 2;
    leaf_in[2] = bals[2];
    read_wit4(io, salt_wit_base.wrapping_add(8), &mut leaf_in, 4);
    io.poseidon2_compress_lo(&leaf_in, &mut pair);

    leaf_in[1] = 3;
    leaf_in[2] = bals[3];
    read_wit4(io, salt_wit_base.wrapping_add(12), &mut leaf_in, 4);
    io.poseidon2_compress_hi(&leaf_in, &mut pair);
    io.poseidon2_compress_hi(&pair, &mut top);

    io.poseidon2_compress_lo(&top, out_lo_of);
}

/// Full-ZK Operator-Sequenced Balance-Hiding 4-Account / 4-Tx Poseidon2 Merkle Rollup + Live BCH CashToken `CTX` (`16` P2 calls).
#[inline(never)]
pub fn run_private_rollup<IO: HostIo>(io: &mut IO) -> u32 {
    // 1. Read 4 secret initial balances & sum (overflow-checked)
    let mut bals = [0u32; PRIV_ACCOUNTS];
    let mut init_sum = 0u32;
    let mut i = 0usize;
    while i < PRIV_ACCOUNTS {
        let b = io.read_wit(i as u32);
        bals[i] = b;
        match init_sum.checked_add(b) {
            Some(s) => init_sum = s,
            None => return 1,
        }
        i += 1;
    }

    // 2. Verify salted initial 4-account Poseidon2 Merkle root == full 256-bit public old_root[0..8]
    //    (old_salts at witness offsets 4..20)
    let mut root_buf = [0u32; 16];
    compute_4acct_salted_merkle_root(io, &bals, 4, &mut root_buf);
    let mut r_i = 0usize;
    while r_i < 8 {
        if root_buf[r_i] != io.read_pub(r_i as u32) {
            return 2;
        }
        r_i += 1;
    }

    // 3. Execute 4 secret transfers (from, to, amt) at witness offsets 20..32
    let mut t = 0u32;
    while t < (PRIV_TXS as u32) {
        let base = 20u32 + 3u32 * t;
        let from_u = io.read_wit(base);
        let to_u = io.read_wit(base + 1);
        let amt = io.read_wit(base + 2);
        if from_u >= (PRIV_ACCOUNTS as u32) || to_u >= (PRIV_ACCOUNTS as u32) || from_u == to_u || amt == 0 {
            return 3;
        }
        let from = (from_u as usize) & 3;
        let to = (to_u as usize) & 3;
        if bals[from] < amt {
            return 4;
        }
        let new_to = match bals[to].checked_add(amt) {
            Some(v) => v,
            None => return 5,
        };
        bals[from] = bals[from].wrapping_sub(amt);
        bals[to] = new_to;
        t += 1;
    }

    // 4. Verify exact conservation
    let mut final_sum = 0u32;
    i = 0;
    while i < PRIV_ACCOUNTS {
        match final_sum.checked_add(bals[i]) {
            Some(s) => final_sum = s,
            None => return 6,
        }
        i += 1;
    }
    if final_sum != init_sum {
        return 7;
    }

    // 5. Compute fresh 128-bit-salted final 4-account Poseidon2 Merkle root into root_buf[0..8]
    //    (new_salts at witness offsets 32..48)
    compute_4acct_salted_merkle_root(io, &bals, 32, &mut root_buf);

    // 6. Domain-separated CTX binding:
    //    h_ctx = P2([DOMAIN_PRIV_BIND, PRIV_TXS, 0,0,0,0,0,0, ctx[0..8]]) -> root_buf[8..16]
    let mut ctx_in = [0u32; 16];
    ctx_in[0] = DOMAIN_PRIV_BIND;
    ctx_in[1] = PRIV_TXS as u32;
    let mut k = 0usize;
    while k < 8 {
        ctx_in[8 + k] = io.read_ctx(k as u32);
        k += 1;
    }
    io.poseidon2_compress_hi(&ctx_in, &mut root_buf);

    // 7. Output full 256-bit out_commit = P2(new_root || h_ctx)[0..8]
    let mut out_commit = [0u32; 8];
    io.poseidon2_compress(&root_buf, &mut out_commit);
    k = 0;
    while k < 8 {
        io.write_out(k as u32, out_commit[k]);
        k += 1;
    }
    0
}
