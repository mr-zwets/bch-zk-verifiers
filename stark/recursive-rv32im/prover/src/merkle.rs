//! SHA-256 binary Merkle tree and level-by-level sorted pruned multiproof (CashVM K8-compatible).

use crate::sha256::{sha256, sha256_pair};

pub struct MerkleTree {
    pub height: usize,
    /// `layers[0]` = leaf hashes (len = 2^height), `layers[height]` = [root] (len = 1).
    pub layers: Vec<Vec<[u8; 32]>>,
}

impl MerkleTree {
    pub fn from_leaf_hashes(leaf_hashes: Vec<[u8; 32]>) -> Self {
        let n = leaf_hashes.len();
        assert!(n.is_power_of_two() && n >= 2);
        let height = n.trailing_zeros() as usize;
        let mut layers = Vec::with_capacity(height + 1);
        layers.push(leaf_hashes);

        #[cfg(not(target_arch = "wasm32"))]
        let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);
        for lvl in 0..height {
            let prev = &layers[lvl];
            let next_len = prev.len() / 2;
            let mut next = vec![[0u8; 32]; next_len];
            #[cfg(not(target_arch = "wasm32"))]
            let use_par = next_len >= 4096;
            #[cfg(target_arch = "wasm32")]
            let use_par = false;
            if use_par {
                #[cfg(not(target_arch = "wasm32"))]
                {
                    let chunk = (next_len + n_threads - 1) / n_threads;
                    std::thread::scope(|s| {
                        for (t_idx, out_chunk) in next.chunks_mut(chunk).enumerate() {
                            let start = t_idx * chunk;
                            s.spawn(move || {
                                for (k, dst) in out_chunk.iter_mut().enumerate() {
                                    let idx = start + k;
                                    *dst = sha256_pair(&prev[2 * idx], &prev[2 * idx + 1]);
                                }
                            });
                        }
                    });
                }
            } else {
                #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
                {
                    let mut idx = 0;
                    while idx + 4 <= next_len {
                        let out4 = crate::sha256::sha256_pair_4x(&prev[2 * idx..2 * idx + 8]);
                        next[idx] = out4[0];
                        next[idx + 1] = out4[1];
                        next[idx + 2] = out4[2];
                        next[idx + 3] = out4[3];
                        idx += 4;
                    }
                    while idx < next_len {
                        next[idx] = sha256_pair(&prev[2 * idx], &prev[2 * idx + 1]);
                        idx += 1;
                    }
                }
                #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
                {
                    for idx in 0..next_len {
                        next[idx] = sha256_pair(&prev[2 * idx], &prev[2 * idx + 1]);
                    }
                }
            }
            layers.push(next);
        }
        Self { height, layers }
    }

    pub fn root(&self) -> [u8; 32] {
        self.layers[self.height][0]
    }

    /// Generate a minimal pruned multiproof for `sorted_unique_indices`.
    /// Level-by-level scan: whenever (idx, idx+1) with even idx are both present, they merge without a sibling;
    /// otherwise push the missing sibling hash in exact scan order.
    pub fn open_pruned(&self, sorted_unique_indices: &[usize]) -> Vec<[u8; 32]> {
        let mut siblings = Vec::new();
        let mut cur: Vec<usize> = sorted_unique_indices.to_vec();
        for lvl in 0..self.height {
            let mut next = Vec::with_capacity(cur.len());
            let mut i = 0;
            while i < cur.len() {
                let idx = cur[i];
                if (idx & 1) == 0 && i + 1 < cur.len() && cur[i + 1] == idx + 1 {
                    next.push(idx >> 1);
                    i += 2;
                } else {
                    siblings.push(self.layers[lvl][idx ^ 1]);
                    next.push(idx >> 1);
                    i += 1;
                }
            }
            cur = next;
        }
        assert_eq!(cur, vec![0]);
        siblings
    }
}

/// Independent verifier for a level-by-level sorted pruned SHA-256 Merkle multiproof.
pub fn verify_pruned(
    height: usize,
    root: &[u8; 32],
    sorted_unique_leaves: &[(usize, [u8; 32])],
    siblings: &[[u8; 32]],
) -> bool {
    if sorted_unique_leaves.is_empty() {
        return false;
    }
    let max_idx = 1usize << height;
    for i in 0..sorted_unique_leaves.len() {
        if sorted_unique_leaves[i].0 >= max_idx {
            return false;
        }
        if i > 0 && sorted_unique_leaves[i].0 <= sorted_unique_leaves[i - 1].0 {
            return false;
        }
    }

    let mut cur: Vec<(usize, [u8; 32])> = sorted_unique_leaves.to_vec();
    let mut sib_pos = 0usize;

    for _lvl in 0..height {
        let mut next = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let (idx, h) = cur[i];
            if (idx & 1) == 0 && i + 1 < cur.len() && cur[i + 1].0 == idx + 1 {
                let parent = sha256_pair(&h, &cur[i + 1].1);
                next.push((idx >> 1, parent));
                i += 2;
            } else {
                if sib_pos >= siblings.len() {
                    return false;
                }
                let sib = siblings[sib_pos];
                sib_pos += 1;
                let parent = if (idx & 1) == 0 {
                    sha256_pair(&h, &sib)
                } else {
                    sha256_pair(&sib, &h)
                };
                next.push((idx >> 1, parent));
                i += 1;
            }
        }
        cur = next;
    }

    sib_pos == siblings.len() && cur.len() == 1 && cur[0].0 == 0 && cur[0].1 == *root
}

pub fn hash_leaf(data: &[u8]) -> [u8; 32] {
    sha256(data)
}

pub fn self_test() {
    let h = 10;
    let n = 1 << h;
    let leaves: Vec<[u8; 32]> = (0..n).map(|i| sha256(&(i as u32).to_le_bytes())).collect();
    let tree = MerkleTree::from_leaf_hashes(leaves.clone());
    let mut idxs = vec![0, 1, 2, 7, 15, 16, 100, 101, 511, 512, 1022, 1023];
    idxs.sort();
    idxs.dedup();
    let sibs = tree.open_pruned(&idxs);
    let pairs: Vec<(usize, [u8; 32])> = idxs.iter().map(|&i| (i, leaves[i])).collect();
    assert!(verify_pruned(h, &tree.root(), &pairs, &sibs));
    assert!(sibs.len() < idxs.len() * h);

    // Tamper one sibling
    let mut bad_sibs = sibs.clone();
    bad_sibs[0][0] ^= 1;
    assert!(!verify_pruned(h, &tree.root(), &pairs, &bad_sibs));
}
