//! Safe `#![no_std]` Rust Batched L2 Rollup Transfer Processor.
//!
//! Shared state-transition engine compiled into two ELF targets:
//! - `rust_rollup_compact.elf` (`--features compact`): compact ARX/Murmur 256-bit state root
//!   (<= 7,167 cycles; fits in a single `L0b_M20` chunk).
//! - `rust_rollup_sha256.elf` (default): full FIPS 180-4 SHA-256 binary Merkle tree state root
//!   with dirty-leaf incremental Merkle updates (~30k-60k cycles; ready for Phase 2 multi-chunk IVC).
//!
//! ### Public I/O ABI (identical for both targets)
//! - `pub_in[0..8]`  = `old_root: [u32; 8]` (256-bit pre-state root)
//! - `pub_out[0..8]` = `new_root: [u32; 8]` (256-bit post-state root)
//! - `exit_code`     = `0` on valid state transition, non-zero error code otherwise.
//!
//! ### Private Witness Layout
//! - `wit[0]` = `n_accounts` (power-of-2 table size: `2`, `4`, or `8`)
//! - `wit[1]` = `old_fee_pool` (accumulated sequencer fee pool before batch)
//! - For `i in 0..n_accounts`:
//!   - `wit[2 + 2*i]`     = `accounts[i].bal`
//!   - `wit[2 + 2*i + 1]` = `accounts[i].nonce`
//! - `tx_base = 2 + 2 * n_accounts`:
//! - `wit[tx_base]` = `n_tx` (`1 <= n_tx <= MAX_TX`)
//! - For `t in 0..n_tx`:
//!   - `wit[tx_base + 1 + 5*t + 0]` = `from`
//!   - `wit[tx_base + 1 + 5*t + 1]` = `to`
//!   - `wit[tx_base + 1 + 5*t + 2]` = `amount`
//!   - `wit[tx_base + 1 + 5*t + 3]` = `expected_nonce`
//!   - `wit[tx_base + 1 + 5*t + 4]` = `fee_bps` (`< 10_000`)

use crate::abi::HostIo;
use crate::sha256::{reset_iv, sha256_compress_pair_into, sha256_padded_single_block_into};

pub const MAX_ACCOUNTS: usize = 8;
pub const MAX_TX: usize = 16;
pub const FEE_DENOM: u32 = 10_000;
pub const HALF_FEE_DENOM: u32 = 5_000;

/// Domain tags (ASCII big-endian u32s) for leaf and root commitments.
const DOMAIN_LEAF: u32 = 0x4c45_4146; // "LEAF"
const DOMAIN_ROOT: u32 = 0x524f_4f54; // "ROOT"

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Account {
    pub bal: u32,
    pub nonce: u32,
}

/// Compact 256-bit mixing step using RV32M `MUL` + shifts + XOR.
#[inline(always)]
fn mix32(mut acc: u32, x: u32) -> u32 {
    acc ^= x
        .wrapping_add(0x9e37_79b9)
        .wrapping_add(acc << 6)
        .wrapping_add(acc >> 2);
    acc = acc.wrapping_mul(0x85eb_ca6b) ^ (acc >> 13);
    acc = acc.wrapping_mul(0xc2b2_ae35) ^ (acc >> 16);
    acc
}

/// Compact 256-bit state root over `accounts[0..n_accounts]` + `fee_pool`.
#[inline(never)]
pub fn compute_root_compact_into(
    accounts: &[Account; MAX_ACCOUNTS],
    n_accounts: usize,
    fee_pool: u32,
    out: &mut [u32; 8],
) {
    reset_iv(out);
    let mut i = 0usize;
    while i < n_accounts && i < MAX_ACCOUNTS {
        let acc = accounts[i];
        let tag = (i as u32).wrapping_mul(0x0101_0101) ^ DOMAIN_LEAF;
        let lane_a = i & 7;
        let lane_b = (i + 3) & 7;
        let lane_c = (i + 5) & 7;
        out[lane_a] = mix32(out[lane_a], acc.bal ^ tag);
        out[lane_b] = mix32(out[lane_b], acc.nonce ^ out[lane_a]);
        out[lane_c] = mix32(out[lane_c], acc.bal.wrapping_add(acc.nonce) ^ out[lane_b]);
        i += 1;
    }
    let mut prev = mix32(DOMAIN_ROOT ^ (n_accounts as u32), fee_pool);
    let mut k = 0usize;
    while k < 8 {
        prev = mix32(out[k] ^ prev, fee_pool.wrapping_add(k as u32));
        out[k] = prev;
        k += 1;
    }
}

pub fn compute_root_compact(
    accounts: &[Account; MAX_ACCOUNTS],
    n_accounts: usize,
    fee_pool: u32,
) -> [u32; 8] {
    let mut out = [0u32; 8];
    compute_root_compact_into(accounts, n_accounts, fee_pool, &mut out);
    out
}

/// Cached binary Merkle tree state for incremental FIPS 180-4 SHA-256 root updates.
///
/// Layout for up to `MAX_ACCOUNTS = 8` leaves:
/// - `leaves[0..n_accounts]`: `SHA256(DOMAIN_LEAF || i || bal || nonce)` (16 B padded)
/// - `lvl1[0..n_accounts/2]`: `SHA256_compress(IV, leaves[2j] || leaves[2j+1])`
/// - `lvl2[0..n_accounts/4]`: `SHA256_compress(IV, lvl1[2j] || lvl1[2j+1])` (used for n >= 4)
/// - `merkle_root`: top node (for n=2: `lvl1[0]`, for n=4: `lvl2[0]`, for n=8: `compress(lvl2[0], lvl2[1])`)
/// - `state_root`: `SHA256(DOMAIN_ROOT || merkle_root[0..8] || fee_pool)` (40 B padded)
struct Sha256MerkleCache {
    leaves: [[u32; 8]; MAX_ACCOUNTS],
    lvl1: [[u32; 8]; MAX_ACCOUNTS / 2],
    lvl2: [[u32; 8]; MAX_ACCOUNTS / 4],
}

impl Sha256MerkleCache {
    #[inline(always)]
    fn new() -> Self {
        Self {
            leaves: [[0u32; 8]; MAX_ACCOUNTS],
            lvl1: [[0u32; 8]; MAX_ACCOUNTS / 2],
            lvl2: [[0u32; 8]; MAX_ACCOUNTS / 4],
        }
    }

    /// Recompute leaves & internal nodes indicated by `dirty_mask` (`0xff` for full build)
    /// and write the resulting state root (binding `fee_pool`) into `out`.
    #[inline(never)]
    fn update_and_root(
        &mut self,
        accounts: &[Account; MAX_ACCOUNTS],
        n_accounts: usize,
        fee_pool: u32,
        dirty_mask: u32,
        out: &mut [u32; 8],
    ) {
        let mut sched = [0u32; 64];

        // Level 0: leaves
        let mut i = 0usize;
        while i < n_accounts && i < MAX_ACCOUNTS {
            if ((dirty_mask >> i) & 1) != 0 {
                let mut z = 4usize;
                while z < 14 {
                    sched[z] = 0;
                    z += 1;
                }
                sched[0] = DOMAIN_LEAF;
                sched[1] = i as u32;
                sched[2] = accounts[i].bal;
                sched[3] = accounts[i].nonce;
                sha256_padded_single_block_into(&mut sched, 16, &mut self.leaves[i]);
            }
            i += 1;
        }

        // Level 1: pairs of leaves
        let n1 = (n_accounts >> 1).min(MAX_ACCOUNTS / 2);
        let mut j = 0usize;
        while j < n1 {
            if ((dirty_mask >> (2 * j)) & 3) != 0 {
                sha256_compress_pair_into(
                    &mut sched,
                    &self.leaves[2 * j],
                    &self.leaves[2 * j + 1],
                    &mut self.lvl1[j],
                );
            }
            j += 1;
        }

        // Level 2 & top Merkle root
        let mut merkle_root = [0u32; 8];
        if n_accounts == 2 {
            let mut w = 0usize;
            while w < 8 {
                merkle_root[w] = self.lvl1[0][w];
                w += 1;
            }
        } else {
            let n2 = (n_accounts >> 2).min(MAX_ACCOUNTS / 4);
            let mut k = 0usize;
            while k < n2 {
                if ((dirty_mask >> (4 * k)) & 0xf) != 0 {
                    sha256_compress_pair_into(
                        &mut sched,
                        &self.lvl1[2 * k],
                        &self.lvl1[2 * k + 1],
                        &mut self.lvl2[k],
                    );
                }
                k += 1;
            }
            if n_accounts == 4 {
                let mut w = 0usize;
                while w < 8 {
                    merkle_root[w] = self.lvl2[0][w];
                    w += 1;
                }
            } else {
                sha256_compress_pair_into(
                    &mut sched,
                    &self.lvl2[0],
                    &self.lvl2[1],
                    &mut merkle_root,
                );
            }
        }

        // Bind Merkle root with fee_pool (40 bytes = 10 words <= 55 bytes -> 1 FIPS 180-4 block)
        sched[0] = DOMAIN_ROOT;
        let mut m = 0usize;
        while m < 8 {
            sched[1 + m] = merkle_root[m];
            m += 1;
        }
        sched[9] = fee_pool;
        sched[10] = 0;
        sched[11] = 0;
        sched[12] = 0;
        sched[13] = 0;
        sha256_padded_single_block_into(&mut sched, 40, out);
    }
}

/// Full FIPS 180-4 SHA-256 binary Merkle tree root over `accounts[0..n_accounts]` + `fee_pool`.
pub fn compute_root_sha256(
    accounts: &[Account; MAX_ACCOUNTS],
    n_accounts: usize,
    fee_pool: u32,
) -> [u32; 8] {
    let mut cache = Sha256MerkleCache::new();
    let mut out = [0u32; 8];
    cache.update_and_root(accounts, n_accounts, fee_pool, 0xff, &mut out);
    out
}

/// Execute and verify a batched L2 rollup state transition.
///
/// Compile-time `const USE_SHA256: bool` lets LTO completely eliminate the unused hash path.
#[inline(always)]
pub fn run_rollup_batch<IO: HostIo, const USE_SHA256: bool>(io: &mut IO) -> u32 {
    let n_accounts_u32 = io.read_wit(0);
    if n_accounts_u32 != 2 && n_accounts_u32 != 4 && n_accounts_u32 != 8 {
        return 1;
    }
    let n_accounts = n_accounts_u32 as usize;
    let old_fee_pool = io.read_wit(1);

    let mut accounts = [Account { bal: 0, nonce: 0 }; MAX_ACCOUNTS];
    let mut init_sum = old_fee_pool;
    let mut i = 0usize;
    while i < n_accounts && i < MAX_ACCOUNTS {
        let bal = io.read_wit(2 + 2 * (i as u32));
        let nonce = io.read_wit(3 + 2 * (i as u32));
        accounts[i] = Account { bal, nonce };
        match init_sum.checked_add(bal) {
            Some(s) => init_sum = s,
            None => return 2, // initial sum overflow
        }
        i += 1;
    }

    // Verify pre-state root matches public input `old_root`
    let mut merkle_cache = Sha256MerkleCache::new();
    let mut computed_old_root = [0u32; 8];
    if USE_SHA256 {
        merkle_cache.update_and_root(&accounts, n_accounts, old_fee_pool, 0xff, &mut computed_old_root);
    } else {
        compute_root_compact_into(&accounts, n_accounts, old_fee_pool, &mut computed_old_root);
    }

    let mut root_diff = 0u32;
    let mut k = 0usize;
    while k < 8 {
        let pub_old = io.read_pub(k as u32);
        root_diff |= computed_old_root[k] ^ pub_old;
        k += 1;
    }
    if root_diff != 0 {
        return 3; // old_root mismatch
    }

    let tx_base = 2u32 + 2u32 * n_accounts_u32;
    let n_tx = io.read_wit(tx_base);
    if n_tx == 0 || (n_tx as usize) > MAX_TX {
        return 4;
    }

    let mut fee_pool = old_fee_pool;
    let mut dirty_mask = 0u32;
    let mut t = 0u32;
    while t < n_tx {
        let base = tx_base + 1 + 5 * t;
        let from_u32 = io.read_wit(base);
        let to_u32 = io.read_wit(base + 1);
        let amount = io.read_wit(base + 2);
        let expected_nonce = io.read_wit(base + 3);
        let fee_bps = io.read_wit(base + 4);

        if from_u32 >= n_accounts_u32
            || to_u32 >= n_accounts_u32
            || from_u32 == to_u32
            || amount == 0
            || fee_bps >= FEE_DENOM
        {
            return 5;
        }
        let from = (from_u32 as usize) & (MAX_ACCOUNTS - 1);
        let to = (to_u32 as usize) & (MAX_ACCOUNTS - 1);

        if accounts[from].nonce != expected_nonce {
            return 6;
        }
        if accounts[from].bal < amount {
            return 7;
        }

        // RV32M fee arithmetic: MUL + MULHU overflow check + DIVU + REMU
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
        dirty_mask |= (1u32 << from) | (1u32 << to);

        t += 1;
    }

    // Conservation invariant: sum(accounts.bal) + fee_pool == init_sum
    let mut final_sum = fee_pool;
    let mut j = 0usize;
    while j < n_accounts && j < MAX_ACCOUNTS {
        match final_sum.checked_add(accounts[j].bal) {
            Some(s) => final_sum = s,
            None => return 12,
        }
        j += 1;
    }
    if final_sum != init_sum {
        return 13;
    }

    let mut new_root = [0u32; 8];
    if USE_SHA256 {
        merkle_cache.update_and_root(&accounts, n_accounts, fee_pool, dirty_mask, &mut new_root);
    } else {
        compute_root_compact_into(&accounts, n_accounts, fee_pool, &mut new_root);
    }

    let mut out_idx = 0usize;
    while out_idx < 8 {
        io.write_out(out_idx as u32, new_root[out_idx]);
        out_idx += 1;
    }
    0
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
            unimplemented!("rollup sha256/compact test does not use poseidon2_compress");
        }
    }

    fn sample_accounts_and_txs() -> ([Account; MAX_ACCOUNTS], Vec<u32>) {
        let mut init = [Account::default(); MAX_ACCOUNTS];
        init[0] = Account { bal: 100_000, nonce: 0 };
        init[1] = Account { bal: 50_000, nonce: 0 };
        init[2] = Account { bal: 25_000, nonce: 0 };
        init[3] = Account { bal: 10_000, nonce: 0 };

        let wit = vec![
            4, 0,
            100_000, 0,
            50_000, 0,
            25_000, 0,
            10_000, 0,
            4,
            0, 1, 10_000, 0, 50,
            1, 2, 20_000, 0, 25,
            2, 3, 5_000, 0, 100,
            0, 3, 12_345, 1, 30,
        ];
        (init, wit)
    }

    #[test]
    fn test_rollup_compact_and_sha256_valid_and_rejects() {
        let (init, wit) = sample_accounts_and_txs();

        let mut expected_final = init;
        expected_final[0] = Account { bal: 77_655, nonce: 2 };
        expected_final[1] = Account { bal: 39_950, nonce: 1 };
        expected_final[2] = Account { bal: 39_950, nonce: 1 };
        expected_final[3] = Account { bal: 27_258, nonce: 0 };
        let expected_pool = 50 + 50 + 50 + 37;
        assert_eq!(
            expected_final[0].bal
                + expected_final[1].bal
                + expected_final[2].bal
                + expected_final[3].bal
                + expected_pool,
            185_000
        );

        let old_c = compute_root_compact(&init, 4, 0);
        let new_c = compute_root_compact(&expected_final, 4, expected_pool);
        let mut io_c = MockIo {
            pub_in: old_c.to_vec(),
            priv_wit: wit.clone(),
            pub_out: [0; 8],
        };
        assert_eq!(run_rollup_batch::<_, false>(&mut io_c), 0);
        assert_eq!(io_c.pub_out, new_c);

        let old_s = compute_root_sha256(&init, 4, 0);
        let new_s = compute_root_sha256(&expected_final, 4, expected_pool);
        let mut io_s = MockIo {
            pub_in: old_s.to_vec(),
            priv_wit: wit.clone(),
            pub_out: [0; 8],
        };
        assert_eq!(run_rollup_batch::<_, true>(&mut io_s), 0);
        assert_eq!(io_s.pub_out, new_s);

        // Incremental dirty-leaf update check: 4 accounts, only accounts 0 & 1 modified
        let wit_partial = vec![
            4, 0,
            100_000, 0,
            50_000, 0,
            25_000, 0,
            10_000, 0,
            2,
            0, 1, 10_000, 0, 50,
            1, 0, 5_000, 0, 100,
        ];
        let mut exp_partial = init;
        exp_partial[0] = Account { bal: 94_950, nonce: 1 };
        exp_partial[1] = Account { bal: 54_950, nonce: 1 };
        let new_partial = compute_root_sha256(&exp_partial, 4, 100);
        let mut io_p = MockIo {
            pub_in: old_s.to_vec(),
            priv_wit: wit_partial,
            pub_out: [0; 8],
        };
        assert_eq!(run_rollup_batch::<_, true>(&mut io_p), 0);
        assert_eq!(io_p.pub_out, new_partial);

        let mut bad_root = old_c.to_vec();
        bad_root[7] ^= 1;
        let mut io_bad = MockIo {
            pub_in: bad_root,
            priv_wit: wit.clone(),
            pub_out: [0; 8],
        };
        assert_eq!(run_rollup_batch::<_, false>(&mut io_bad), 3);

        let mut bad_nonce_wit = wit.clone();
        bad_nonce_wit[2 + 8 + 1 + 3] = 99;
        let mut io_nonce = MockIo {
            pub_in: old_c.to_vec(),
            priv_wit: bad_nonce_wit,
            pub_out: [0; 8],
        };
        assert_eq!(run_rollup_batch::<_, false>(&mut io_nonce), 6);
    }
}
