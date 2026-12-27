//! Safe `#![no_std]` Rust Cryptographic Poseidon2 Merkle Rollup + 128-bit Post-Quantum `WOTS+C` Signed Rollup.
//!
//! Powered by the native `SYSCALL_POSEIDON2_COMPRESS` (`a7 = 4`) precompile (`DM-GL16`, `R_F = 8, R_P = 26`):
//! 1. `run_rollup_p2`: 8-account / 8-tx cryptographic Poseidon2 binary Merkle rollup (8 individual leaves,
//!    depth-3 binary tree, `33` `poseidon2_compress` calls) binding live on-chain `CTX`.
//! 2. `run_rollup_pq_signed`: 128-bit Post-Quantum Constant-Sum Winternitz (`WOTS+C`, `w = 16` 4-bit nibbles,
//!    `L = 36` chains, target sum `S = 360`, exact constant `V = 36*15 - 360 = 180` verifier chain steps,
//!    `log2|C(36, 16, 360)| = 130.136 b > 128 b` antichain + 64-bit randomizer salt `(salt0, salt1)` for
//!    `>= 128`-bit `EUF-CMA`, 128-bit NIST FIPS 205 Cat 1 tweakable chains with live partial overlap
//!    (`poseidon2_compress_shift4`) + exact overlap (`poseidon2_compress_in_place`), 256-bit key commitment
//!    + rotation `cur_pk_root -> next_pk_root`, and live `CTX` binding) signed 8-account / 8-tx Poseidon2
//!    Merkle rollup!

use crate::abi::HostIo;

pub const P2_ACCOUNTS: usize = 8;
pub const P2_MAX_TX: usize = 8;
pub const FEE_DENOM: u32 = 10_000;
pub const HALF_FEE_DENOM: u32 = 5_000;

pub const DOMAIN_P2_LEAF: u32 = 0x5032_4C46; // "P2LF"
pub const DOMAIN_P2_LEAF2: u32 = 0x5032_4C32; // "P2L2" (paired 2-account leaf)
pub const DOMAIN_P2_STATE: u32 = 0x5032_5354; // "P2ST"
pub const DOMAIN_WOTS_CHAIN: u32 = 0x574F_5453; // "WOTS"
pub const DOMAIN_WOTS_PK: u32 = 0x5750_4B30; // "WPK0"
pub const DOMAIN_WOTS_MSG: u32 = 0x574D_5347; // "WMSG"

pub const WOTS_L: usize = 36;
pub const WOTS_MAX_STEP: u32 = 15; // w = 16 -> steps 0..15 (4-bit nibbles)
pub const WOTS_TARGET_SUM: u32 = 360; // V = 36 * 15 - 360 = 180 constant verifier hashes! log2|C|=130.136b!

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Account {
    pub bal: u32,
    pub nonce: u32,
}

#[inline(never)]
fn compress_pair<IO: HostIo>(io: &mut IO, left: &[u32; 8], right: &[u32; 8], out: &mut [u32; 8]) {
    let buf = [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
    ];
    io.poseidon2_compress(&buf, out);
}

#[inline(never)]
fn hash_leaf_pair<IO: HostIo>(
    io: &mut IO,
    leaf_in: &mut [u32; 16],
    base_idx: usize,
    accounts: &[Account; P2_ACCOUNTS],
    out: &mut [u32; 8],
) {
    let mut l0 = [0u32; 8];
    let mut l1 = [0u32; 8];
    let i0 = base_idx & 7;
    let i1 = (base_idx + 1) & 7;
    leaf_in[1] = i0 as u32;
    leaf_in[2] = accounts[i0].bal;
    leaf_in[3] = accounts[i0].nonce;
    io.poseidon2_compress(leaf_in, &mut l0);
    leaf_in[1] = i1 as u32;
    leaf_in[2] = accounts[i1].bal;
    leaf_in[3] = accounts[i1].nonce;
    io.poseidon2_compress(leaf_in, &mut l1);
    compress_pair(io, &l0, &l1, out);
}

/// 8-leaf binary Poseidon2 Merkle tree + fee_pool state root (`16` `poseidon2_compress` calls).
#[inline(never)]
pub fn compute_p2_state_root<IO: HostIo>(
    io: &mut IO,
    accounts: &[Account; P2_ACCOUNTS],
    fee_pool: u32,
    out: &mut [u32; 8],
) {
    let mut leaf_in = [
        DOMAIN_P2_LEAF, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut n0 = [0u32; 8];
    let mut n1 = [0u32; 8];
    let mut q0 = [0u32; 8];
    let mut q1 = [0u32; 8];

    hash_leaf_pair(io, &mut leaf_in, 0, accounts, &mut n0);
    hash_leaf_pair(io, &mut leaf_in, 2, accounts, &mut n1);
    compress_pair(io, &n0, &n1, &mut q0);

    hash_leaf_pair(io, &mut leaf_in, 4, accounts, &mut n0);
    hash_leaf_pair(io, &mut leaf_in, 6, accounts, &mut n1);
    compress_pair(io, &n0, &n1, &mut q1);

    compress_pair(io, &q0, &q1, &mut n0);
    let meta = [DOMAIN_P2_STATE, P2_ACCOUNTS as u32, fee_pool, 0, 0, 0, 0, 0];
    compress_pair(io, &n0, &meta, out);
}

/// Zero-copy 8-account binary Poseidon2 Merkle tree (4 paired leaves × 2 accounts/leaf, `8` `poseidon2_compress` calls).
#[inline(never)]
pub fn compute_p2_state_root_paired<IO: HostIo>(
    io: &mut IO,
    accounts: &[Account; P2_ACCOUNTS],
    fee_pool: u32,
    out: &mut [u32; 8],
) {
    let mut leaf_in = [
        DOMAIN_P2_LEAF2, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut pair = [0u32; 16];
    let mut top = [0u32; 16];

    // Left pair: Leaf 0 (accts 0,1) -> pair[0..8], Leaf 1 (accts 2,3) -> pair[8..16], compress -> top[0..8]
    leaf_in[1] = 0;
    leaf_in[2] = accounts[0].bal;
    leaf_in[3] = accounts[0].nonce;
    leaf_in[4] = accounts[1].bal;
    leaf_in[5] = accounts[1].nonce;
    io.poseidon2_compress_lo(&leaf_in, &mut pair);

    leaf_in[1] = 1;
    leaf_in[2] = accounts[2].bal;
    leaf_in[3] = accounts[2].nonce;
    leaf_in[4] = accounts[3].bal;
    leaf_in[5] = accounts[3].nonce;
    io.poseidon2_compress_hi(&leaf_in, &mut pair);
    io.poseidon2_compress_lo(&pair, &mut top);

    // Right pair: Leaf 2 (accts 4,5) -> pair[0..8], Leaf 3 (accts 6,7) -> pair[8..16], compress -> top[8..16]
    leaf_in[1] = 2;
    leaf_in[2] = accounts[4].bal;
    leaf_in[3] = accounts[4].nonce;
    leaf_in[4] = accounts[5].bal;
    leaf_in[5] = accounts[5].nonce;
    io.poseidon2_compress_lo(&leaf_in, &mut pair);

    leaf_in[1] = 3;
    leaf_in[2] = accounts[6].bal;
    leaf_in[3] = accounts[6].nonce;
    leaf_in[4] = accounts[7].bal;
    leaf_in[5] = accounts[7].nonce;
    io.poseidon2_compress_hi(&leaf_in, &mut pair);
    io.poseidon2_compress_hi(&pair, &mut top);

    // Top Merkle root -> pair[0..8], bind meta -> out
    io.poseidon2_compress_lo(&top, &mut pair);
    pair[8] = DOMAIN_P2_STATE;
    pair[9] = P2_ACCOUNTS as u32;
    pair[10] = fee_pool;
    pair[11] = 0;
    pair[12] = 0;
    pair[13] = 0;
    pair[14] = 0;
    pair[15] = 0;
    io.poseidon2_compress(&pair, out);
}

/// Shared 8-account rollup loader + transfer execution + conservation check.
#[inline(never)]
fn exec_rollup_core<IO: HostIo, const PAIRED: bool>(
    io: &mut IO,
    old_state_root: &mut [u32; 8],
    new_state_root: &mut [u32; 8],
) -> Result<u32, u32> {
    let old_fee_pool = io.read_wit(0);
    let mut accounts = [Account { bal: 0, nonce: 0 }; P2_ACCOUNTS];
    let mut init_sum = old_fee_pool;

    let mut i = 0usize;
    while i < P2_ACCOUNTS {
        let bal = io.read_wit(1 + 2 * (i as u32));
        let nonce = io.read_wit(2 + 2 * (i as u32));
        accounts[i] = Account { bal, nonce };
        match init_sum.checked_add(bal) {
            Some(s) => init_sum = s,
            None => return Err(2),
        }
        i += 1;
    }

    if PAIRED {
        compute_p2_state_root_paired(io, &accounts, old_fee_pool, old_state_root);
    } else {
        compute_p2_state_root(io, &accounts, old_fee_pool, old_state_root);
    }

    let n_tx = io.read_wit(17);
    if n_tx == 0 || (n_tx as usize) > P2_MAX_TX {
        return Err(4);
    }

    let mut fee_pool = old_fee_pool;
    let mut t = 0u32;
    while t < n_tx {
        let base = 18 + 5 * t;
        let from_u32 = io.read_wit(base);
        let to_u32 = io.read_wit(base + 1);
        let amount = io.read_wit(base + 2);
        let expected_nonce = io.read_wit(base + 3);
        let fee_bps = io.read_wit(base + 4);

        if from_u32 >= (P2_ACCOUNTS as u32)
            || to_u32 >= (P2_ACCOUNTS as u32)
            || from_u32 == to_u32
            || amount == 0
            || fee_bps >= FEE_DENOM
        {
            return Err(5);
        }
        let from = (from_u32 as usize) & 7;
        let to = (to_u32 as usize) & 7;

        if accounts[from].nonce != expected_nonce {
            return Err(6);
        }
        if accounts[from].bal < amount {
            return Err(7);
        }

        let prod_u64 = (amount as u64).wrapping_mul(fee_bps as u64);
        if (prod_u64 >> 32) != 0 {
            return Err(8);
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
            None => return Err(9),
        };
        let new_pool = match fee_pool.checked_add(fee) {
            Some(v) => v,
            None => return Err(10),
        };
        let new_nonce = match accounts[from].nonce.checked_add(1) {
            Some(v) => v,
            None => return Err(11),
        };

        accounts[from].bal = accounts[from].bal.wrapping_sub(amount);
        accounts[from].nonce = new_nonce;
        accounts[to].bal = new_to_bal;
        fee_pool = new_pool;
        t += 1;
    }

    let mut final_sum = fee_pool;
    let mut j = 0usize;
    while j < P2_ACCOUNTS {
        match final_sum.checked_add(accounts[j].bal) {
            Some(s) => final_sum = s,
            None => return Err(12),
        }
        j += 1;
    }
    if final_sum != init_sum {
        return Err(13);
    }

    if PAIRED {
        compute_p2_state_root_paired(io, &accounts, fee_pool, new_state_root);
    } else {
        compute_p2_state_root(io, &accounts, fee_pool, new_state_root);
    }
    Ok(n_tx)
}

/// Guest 1: `rust_rollup_p2.elf` — 8-account / 8-tx cryptographic Poseidon2 Merkle rollup binding live `CTX`.
pub fn run_rollup_p2<IO: HostIo>(io: &mut IO) -> u32 {
    let mut old_state_root = [0u32; 8];
    let mut new_state_root = [0u32; 8];
    if let Err(code) = exec_rollup_core::<_, false>(io, &mut old_state_root, &mut new_state_root) {
        return code;
    }

    let mut diff = 0u32;
    let mut i = 0usize;
    while i < 8 {
        diff |= old_state_root[i] ^ io.read_pub(i as u32);
        i += 1;
    }
    if diff != 0 {
        return 3;
    }

    let ctx = [
        io.read_ctx(0), io.read_ctx(1), io.read_ctx(2), io.read_ctx(3),
        io.read_ctx(4), io.read_ctx(5), io.read_ctx(6), io.read_ctx(7),
    ];
    let mut final_out = [0u32; 8];
    compress_pair(io, &new_state_root, &ctx, &mut final_out);

    let mut o = 0usize;
    while o < 8 {
        io.write_out(o as u32, final_out[o]);
        o += 1;
    }
    0
}

/// Guest 2: `rust_rollup_pq_signed.elf` — 128-bit Post-Quantum Constant-Sum Winternitz (`WOTS+C`)
/// (`w = 16` 4-bit nibbles, `L = 36`, `S = 360`, `V = 180` constant steps, `log2|C(36, 16, 360)| = 130.136 b > 128 b`)
/// Signed 8-account / 8-tx Poseidon2 Merkle Rollup with Key Rotation, Live Partial & Exact Overlap, & `CTX` Binding!
pub fn run_rollup_pq_signed<IO: HostIo>(io: &mut IO) -> u32 {
    let mut old_state_root = [0u32; 8];
    let mut new_state_root = [0u32; 8];
    let n_tx = match exec_rollup_core::<_, true>(io, &mut old_state_root, &mut new_state_root) {
        Ok(n) => n,
        Err(code) => return code,
    };

    let mut pub_old_root = [0u32; 8];
    let mut ctx = [0u32; 8];
    let mut next_pk_root = [0u32; 8];
    let sig_base = 18 + 5 * n_tx;
    let mut i = 0usize;
    while i < 8 {
        pub_old_root[i] = io.read_pub(i as u32);
        ctx[i] = io.read_ctx(i as u32);
        next_pk_root[i] = io.read_wit(sig_base + (i as u32));
        i += 1;
    }
    let mut new_root = [0u32; 8];
    compress_pair(io, &new_state_root, &next_pk_root, &mut new_root);

    let mut h1 = [0u32; 8];
    compress_pair(io, &pub_old_root, &new_root, &mut h1);
    let mut h2 = [0u32; 8];
    compress_pair(io, &h1, &ctx, &mut h2);

    let ctr = io.read_wit(sig_base + 8);
    let ps0 = io.read_wit(sig_base + 9);
    let ps1 = io.read_wit(sig_base + 10);
    let ps2 = io.read_wit(sig_base + 11);
    let ps3 = io.read_wit(sig_base + 12);
    let salt0 = io.read_wit(sig_base + 13);
    let salt1 = io.read_wit(sig_base + 14);

    let msg_hdr = [DOMAIN_WOTS_MSG, ctr, ps0, ps1, ps2, ps3, salt0, salt1];
    let mut digest = [0u32; 8];
    compress_pair(io, &msg_hdr, &h2, &mut digest);

    // Verify all 36 WOTS+C chains (`w=16` nibbles, constant sum `S=360` -> `V=180` exact steps!)
    // using LIVE PARTIAL OVERLAP (`in_ptr = &buf[4..20]`, `out_ptr = &mut buf[0..8]` -> `buf[4..8] = out[4..8]`,
    // preserving tweak words `buf[8..20]` untouched with ZERO per-step stores!) and exact overlap for `pk_buf`!
    let mut pk_buf = [
        DOMAIN_WOTS_PK, ps0, ps1, ps2, ps3, WOTS_L as u32, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut chain_buf = [
        0, 0, 0, 0,
        0, 0, 0, 0,
        DOMAIN_WOTS_CHAIN, ps0, ps1, ps2, ps3, 0, 0, 0, 0, 0, 0, 0,
    ];

    let mut wit_cursor = sig_base + 15;
    let mut sum = 0u32;
    let mut ch = 0u32;
    let mut wi = 0usize;
    while wi < 5 {
        let mut word = digest[wi];
        let pairs = if wi < 4 { 4u32 } else { 2u32 };
        let mut p = 0u32;
        while p < pairs {
            // Even chain `ch`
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

            // Odd chain `ch + 1`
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
        return 20;
    }

    let pk_root = [
        pk_buf[0], pk_buf[1], pk_buf[2], pk_buf[3],
        pk_buf[4], pk_buf[5], pk_buf[6], pk_buf[7],
    ];
    let mut computed_old_root = [0u32; 8];
    compress_pair(io, &old_state_root, &pk_root, &mut computed_old_root);

    let mut diff = 0u32;
    let mut q = 0usize;
    while q < 8 {
        diff |= computed_old_root[q] ^ pub_old_root[q];
        q += 1;
    }
    if diff != 0 {
        return 21;
    }

    let mut o = 0usize;
    while o < 8 {
        io.write_out(o as u32, new_root[o]);
        o += 1;
    }
    0
}
