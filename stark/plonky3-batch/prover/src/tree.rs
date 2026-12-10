//! Benchmark trees for the M1 "private spend" statement (TREE.md is the definition).
//!
//! A tree `T<t>` is a depth-30 Merkle tree with 1,024 notes, built from a published seed. Every note
//! of one tree proves against the same ROOT, so a verifier script that holds ROOT as a constant is the
//! same program for every statement. T0 is the benchmark tree; T1 is a second tree used for the
//! "valid proof for another tree" rejection.
//!
//!   S_t        = SHA-256("verifier.cash/stark/private-spend/tree/v1" ‖ u32le(t))
//!   lanes(h)   = the four u64le words of h[0..32), each reduced mod p
//!   nk_i       = lanes(SHA-256(S_t ‖ "nk"  ‖ u32le(i)))
//!   r_i        = lanes(SHA-256(S_t ‖ "r"   ‖ u32le(i)))
//!   leaf index = i · 2^20 + (u32le(SHA-256(S_t ‖ "pos" ‖ u32le(i))[0..4)) mod 2^20)
//!   NF_i       = T(P(nk_i ‖ IV_NF)),  leaf_i = H(NF_i, r_i)
//!   empty leaf = (0, 0, 0, 0); every other leaf of the 2^30 is empty
//!
//! Note i is alone in its 2^20-leaf subtree (the top 10 index bits are i), so the path bits vary on
//! all 30 levels while no two notes can collide.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_sha256::Sha256;
use p3_symmetric::CryptographicHasher;

use crate::cfg::Val;
use crate::stmt::{DEPTH, Witness, cat, compress, iv_nf, perm, trunc};

pub const TREE_DOMAIN: &str = "verifier.cash/stark/private-spend/tree/v1";
pub const LOG_NOTES: usize = 10;
pub const NOTES: usize = 1 << LOG_NOTES;
/// Levels below the notes' top index bits: each note is alone in a subtree of 2^SUB leaves.
pub const SUB: usize = DEPTH - LOG_NOTES;

pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    Sha256.hash_iter(parts.iter().flat_map(|p| p.iter().copied()))
}

fn lanes(h: &[u8; 32]) -> [Val; 4] {
    // from_u64 reduces mod p
    core::array::from_fn(|k| Val::from_u64(u64::from_le_bytes(h[8 * k..8 * k + 8].try_into().unwrap())))
}

pub struct Note {
    pub leaf_index: u64,
    pub nk: [Val; 4],
    pub r: [Val; 4],
    pub nf: [Val; 4],
    pub leaf: [Val; 4],
}

pub struct Tree {
    pub seed: [u8; 32],
    pub notes: Vec<Note>,
    /// empty[d] = root of an empty subtree of 2^d leaves, d = 0..=SUB
    pub empty: Vec<[Val; 4]>,
    /// top[0] = the 1,024 roots of the notes' subtrees (in note order), top[LOG_NOTES] = [ROOT]
    pub top: Vec<Vec<[Val; 4]>>,
}

pub fn tree_seed(id: u32) -> [u8; 32] {
    sha256(&[TREE_DOMAIN.as_bytes(), &id.to_le_bytes()])
}

impl Tree {
    pub fn build(id: u32) -> Tree {
        let seed = tree_seed(id);
        let mut empty = vec![[Val::ZERO; 4]];
        for d in 0..SUB {
            empty.push(compress(&empty[d], &empty[d]));
        }
        let mut notes = Vec::with_capacity(NOTES);
        let mut level = Vec::with_capacity(NOTES);
        for i in 0..NOTES as u32 {
            let ib = i.to_le_bytes();
            let nk = lanes(&sha256(&[&seed, b"nk", &ib]));
            let r = lanes(&sha256(&[&seed, b"r", &ib]));
            let pos = sha256(&[&seed, b"pos", &ib]);
            let low = u32::from_le_bytes(pos[0..4].try_into().unwrap()) as u64 & ((1 << SUB) - 1);
            let leaf_index = ((i as u64) << SUB) | low;
            let nf = trunc(&perm(cat(&nk, &iv_nf())));
            let leaf = compress(&nf, &r);
            // root of the note's subtree: every sibling on the way up is an empty subtree
            let mut node = leaf;
            for d in 0..SUB {
                node = if (low >> d) & 1 == 1 { compress(&empty[d], &node) } else { compress(&node, &empty[d]) };
            }
            level.push(node);
            notes.push(Note { leaf_index, nk, r, nf, leaf });
        }
        let mut top = vec![level];
        for l in 0..LOG_NOTES {
            let next = top[l].chunks(2).map(|c| compress(&c[0], &c[1])).collect();
            top.push(next);
        }
        Tree { seed, notes, empty, top }
    }

    pub fn root(&self) -> [Val; 4] {
        self.top[LOG_NOTES][0]
    }

    /// M1 witness of note `i`; CTX is all zero until the caller sets it.
    pub fn witness(&self, i: usize) -> Witness {
        assert!(i < NOTES, "note index must be < {NOTES}");
        let n = &self.notes[i];
        let mut sibs: Vec<[Val; 4]> = self.empty[0..SUB].to_vec();
        for l in 0..LOG_NOTES {
            sibs.push(self.top[l][(i >> l) ^ 1]);
        }
        Witness {
            leaf_index: n.leaf_index,
            nk: n.nk,
            r: n.r,
            bits: (0..DEPTH).map(|d| (n.leaf_index >> d) & 1).collect(),
            sibs,
            ctx: [Val::ZERO; 4],
        }
    }
}

/// The tree with this id, built once per process.
pub fn tree(id: u32) -> &'static Tree {
    static CACHE: OnceLock<Mutex<HashMap<u32, &'static Tree>>> = OnceLock::new();
    let mut m = CACHE.get_or_init(Default::default).lock().unwrap();
    *m.entry(id).or_insert_with(|| Box::leak(Box::new(Tree::build(id))))
}

/// CTX lanes from the 32-byte hash of the outputs' serialization (FORMAT.md "CTX serialization"):
/// CTX_k = little-endian integer of h[7k .. 7k+7).
pub fn ctx_lanes(h: &[u8; 32]) -> [Val; 4] {
    core::array::from_fn(|k| {
        let mut v = 0u64;
        for i in (0..7).rev() {
            v = (v << 8) | h[7 * k + i] as u64;
        }
        Val::from_u64(v)
    })
}

pub fn dec(x: &[Val]) -> Vec<String> {
    x.iter().map(|v| v.as_canonical_u64().to_string()).collect()
}
