#![allow(dead_code)]
//! Canonical IVC Tree Statement (`NodeStatement`) & `PubStmt16` Helpers for Path 1C
//! (`L0B_CHUNK_P2 -> WCPU-64(64K) [LEAF2 + NODE2] -> WCPU-64(32K)_ROOT -> L1_PLONK_32K [94,266 B]`).
//!
//! Every internal node (`LEAF2`, `NODE2`) proves a `NodeStatement` compressed via `DM-GL16`
//! `hash_leaf_r9` (`42` F elements = `14` EFs -> `5` `RATE_EF=9` perms) into a `5`-F
//! `node_stmt_hash[0..5]` placed in `WCPU-64` `pub_words[0..5]` (`pub_words[5..16] = 0`).

use crate::dm_gl16::{hash_leaf_r9, Digest5};
use crate::emu::CHUNK_PC_INIT;
use crate::field::{EF, F};
use crate::inner_rv32im::{PubStmtBytes, MAX_PUB_IN, MAX_PUB_OUT};
use crate::l1_plonk_l0a::{compute_io_hash_gl16, pack_pub_stmt_16};
use crate::rv32im_air::{init_chunk_state_hash, ChunkBoundary};

/// Domain separator placed in `ef[11].0[2]` (`elem 35` of the `42`-F `NodeStatement` preimage)
/// so `NodeStatement` hashes are strictly domain-separated from WHIR leaf hashes!
pub const DOMAIN_IVC_NODE: F = F(0x495643314e4f4445); // "IVC1NODE"

/// Number of `EF` slots (`14`) = `42` base-F elements in a serialized `NodeStatement`.
pub const NODE_STMT_EFS: usize = 14;
pub const NODE_STMT_ELEMS: usize = NODE_STMT_EFS * 3; // 42

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeStatement {
    pub state_in: Digest5,
    pub state_out: Digest5,
    pub elf_boot_hash: Digest5,
    pub v_self_hash: Digest5,
    pub ctx: [F; 4],
    pub io_in_empty: Digest5,
    pub io_out_hash: Digest5,
    pub halted_in: bool,
    pub halted_out: bool,
    pub exit_code_in: u32,
    pub exit_code_out: u32,
    pub n_pub_in: u8,
    pub n_pub_out: u8,
}

impl NodeStatement {
    /// Build a single-chunk leaf `NodeStatement` (with `v_self_hash = 0`).
    pub fn from_chunk(
        cb: &ChunkBoundary,
        elf_boot_hash: Digest5,
        ctx: [F; 4],
        n_pub_in: u8,
        pub_in: &[u32; MAX_PUB_IN],
        n_pub_out: u8,
        pub_out: &[(u32, u32); MAX_PUB_OUT],
    ) -> Self {
        let zero_out = [(0u32, 0u32); MAX_PUB_OUT];
        let io_in_empty = compute_io_hash_gl16(pub_in, &zero_out);
        let h_in = cb.halted_in != 0;
        let h_out = cb.halted_out != 0;
        let is_halt_edge = !h_in && h_out;
        let io_out_hash = if is_halt_edge {
            compute_io_hash_gl16(pub_in, pub_out)
        } else {
            assert_eq!(n_pub_out, 0, "non-halting chunk must have n_pub_out == 0");
            assert_eq!(*pub_out, zero_out, "non-halting chunk must have empty pub_out");
            io_in_empty
        };
        Self {
            state_in: cb.state_in_hash,
            state_out: cb.state_out_hash,
            elf_boot_hash,
            v_self_hash: [F::ZERO; 5],
            ctx,
            io_in_empty,
            io_out_hash,
            halted_in: h_in,
            halted_out: h_out,
            exit_code_in: cb.exit_code_in,
            exit_code_out: cb.exit_code_out,
            n_pub_in,
            n_pub_out: if is_halt_edge { n_pub_out } else { 0 },
        }
    }

    /// Combine two adjacent child statements `(left, right)` into a parent `NodeStatement`
    /// with the given `v_self_hash` (`0` for `LEAF2`, `ROM_HASH_NODE2` for `NODE2`).
    pub fn merge(left: &Self, right: &Self, v_self_hash: Digest5) -> Result<Self, String> {
        if left.state_out != right.state_in {
            return Err("IVC merge: left.state_out != right.state_in".into());
        }
        if left.elf_boot_hash != right.elf_boot_hash {
            return Err("IVC merge: elf_boot_hash mismatch".into());
        }
        if left.ctx != right.ctx {
            return Err("IVC merge: ctx mismatch".into());
        }
        if left.io_in_empty != right.io_in_empty || left.n_pub_in != right.n_pub_in {
            return Err("IVC merge: io_in mismatch".into());
        }
        if left.halted_out != right.halted_in {
            return Err("IVC merge: left.halted_out != right.halted_in".into());
        }
        if left.exit_code_out != right.exit_code_in {
            return Err("IVC merge: left.exit_code_out != right.exit_code_in".into());
        }
        let l_edge = !left.halted_in && left.halted_out;
        let r_edge = !right.halted_in && right.halted_out;
        if l_edge && r_edge {
            return Err("IVC merge: duplicate halting edge".into());
        }
        let (io_out_hash, n_pub_out) = if l_edge {
            if right.n_pub_out != 0 || right.io_out_hash != right.io_in_empty {
                return Err("IVC merge: non-empty right pub_out after left halt".into());
            }
            (left.io_out_hash, left.n_pub_out)
        } else {
            if left.n_pub_out != 0 || left.io_out_hash != left.io_in_empty {
                return Err("IVC merge: non-empty left pub_out without left halt".into());
            }
            (right.io_out_hash, right.n_pub_out)
        };
        Ok(Self {
            state_in: left.state_in,
            state_out: right.state_out,
            elf_boot_hash: left.elf_boot_hash,
            v_self_hash,
            ctx: left.ctx,
            io_in_empty: left.io_in_empty,
            io_out_hash,
            halted_in: left.halted_in,
            halted_out: right.halted_out,
            exit_code_in: left.exit_code_in,
            exit_code_out: right.exit_code_out,
            n_pub_in: left.n_pub_in,
            n_pub_out,
        })
    }

    /// Serialize into canonical `14` EFs (`42` base-F elements).
    pub fn to_efs(&self) -> [EF; NODE_STMT_EFS] {
        [
            EF([self.state_in[0], self.state_in[1], self.state_in[2]]),
            EF([self.state_in[3], self.state_in[4], F(self.halted_in as u64)]),
            EF([self.state_out[0], self.state_out[1], self.state_out[2]]),
            EF([self.state_out[3], self.state_out[4], F(self.halted_out as u64)]),
            EF([self.elf_boot_hash[0], self.elf_boot_hash[1], self.elf_boot_hash[2]]),
            EF([self.elf_boot_hash[3], self.elf_boot_hash[4], F(self.exit_code_in as u64)]),
            EF([self.v_self_hash[0], self.v_self_hash[1], self.v_self_hash[2]]),
            EF([self.v_self_hash[3], self.v_self_hash[4], F(self.exit_code_out as u64)]),
            EF([self.ctx[0], self.ctx[1], self.ctx[2]]),
            EF([self.ctx[3], F(self.n_pub_in as u64), F(self.n_pub_out as u64)]),
            EF([self.io_in_empty[0], self.io_in_empty[1], self.io_in_empty[2]]),
            EF([self.io_in_empty[3], self.io_in_empty[4], DOMAIN_IVC_NODE]),
            EF([self.io_out_hash[0], self.io_out_hash[1], self.io_out_hash[2]]),
            EF([self.io_out_hash[3], self.io_out_hash[4], F::ZERO]),
        ]
    }

    /// Canonical `320`-bit `DM-GL16` (`RATE_EF = 9`) hash of `NodeStatement`.
    pub fn hash(&self) -> Digest5 {
        let efs = self.to_efs();
        let mut elems = [F::ZERO; NODE_STMT_ELEMS];
        for (i, ef) in efs.iter().enumerate() {
            elems[3 * i..3 * i + 3].copy_from_slice(&ef.0);
        }
        hash_leaf_r9(&elems)
    }

    /// Pack into `WCPU-64` internal node `pub_words[16]` (`[node_stmt_hash[0..5], 0..0]`).
    pub fn to_node_pub_words(&self) -> [F; 16] {
        let h = self.hash();
        let mut out = [F::ZERO; 16];
        out[0..5].copy_from_slice(&h);
        out
    }

    /// Check root-level final execution invariants (`state_in == INIT_STATE_HASH`,
    /// `halted_in == 0`, `halted_out == 1`, `exit_code_in == 0`, `exit_code_out == 0`)
    /// and produce canonical `PubStmt16` (`128 B`) matching `onchain/tx.mjs`!
    pub fn to_root_pub_stmt_16(&self) -> Result<[F; 16], String> {
        let init_h = init_chunk_state_hash();
        if self.state_in != init_h {
            return Err("IVC root: state_in != INIT_STATE_HASH".into());
        }
        if self.halted_in || !self.halted_out {
            return Err(format!(
                "IVC root: invalid halted ({} -> {})",
                self.halted_in, self.halted_out
            ));
        }
        if self.exit_code_in != 0 || self.exit_code_out != 0 {
            return Err(format!(
                "IVC root: nonzero exit_code ({} -> {})",
                self.exit_code_in, self.exit_code_out
            ));
        }
        let mut out = [F::ZERO; 16];
        out[0..5].copy_from_slice(&self.elf_boot_hash);
        out[5] = F(CHUNK_PC_INIT as u64);
        out[6] = F(
            (self.exit_code_out as u64)
                + ((self.n_pub_in as u64) << 32)
                + ((self.n_pub_out as u64) << 40),
        );
        out[7..12].copy_from_slice(&self.io_out_hash);
        out[12..16].copy_from_slice(&self.ctx);
        Ok(out)
    }

    /// Cross-check against canonical `pack_pub_stmt_16(&PubStmtBytes)`.
    pub fn verify_matches_pub_stmt_bytes(&self, ps: &PubStmtBytes) -> Result<(), String> {
        let mine = self.to_root_pub_stmt_16()?;
        let canon = pack_pub_stmt_16(ps);
        if mine != canon {
            return Err(format!("IVC root PubStmt16 mismatch: {:?} != {:?}", mine, canon));
        }
        Ok(())
    }
}
