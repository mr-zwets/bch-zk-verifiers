//! Memory-frugal SHA-256 binary Merkle tree (stores ONLY layers[2..=height] -> 128 MB for h=23!)
//! and level-by-level sorted pruned multiproof (100% CashVM MERKLE_PRUNED compatible).

use crate::sha256::{sha256, sha256_pair};

/// Ultra-compact Merkle tree storing ONLY `layers[2..=height]`:
///   - `h = 23`: 2^21 + 2^20 + ... + 1 = 2^22 digests = 128 MB (two trees simultaneously = 256 MB!)
///   - `h = 22`: 2^20 + 2^19 + ... + 1 = 2^21 digests =  64 MB (two trees simultaneously = 128 MB!)
/// Missing siblings at `lvl = 0` or `lvl = 1` are computed on-the-fly via `leaf_hash_fn` (<= 2*Q calls).
pub struct CompactMerkleTree {
    pub height: usize,
    /// `upper_layers[0]` = level 2 (len 2^{height-2}), ..., `upper_layers[height-2]` = [root].
    pub upper_layers: Vec<Vec<[u8; 32]>>,
}

impl CompactMerkleTree {
    pub fn from_level2_hashes(level2: Vec<[u8; 32]>, height: usize) -> Self {
        assert!(height >= 2);
        assert_eq!(level2.len(), 1usize << (height - 2));
        let mut upper_layers = Vec::with_capacity(height - 1);
        upper_layers.push(level2);

        #[cfg(not(target_arch = "wasm32"))]
        let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);

        for lvl in 0..(height - 2) {
            let prev = &upper_layers[lvl];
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
            upper_layers.push(next);
        }
        Self { height, upper_layers }
    }

    pub fn root(&self) -> [u8; 32] {
        self.upper_layers[self.height - 2][0]
    }

    /// Generate a minimal pruned multiproof for `sorted_unique_indices`.
    /// Level 0 & Level 1 missing siblings are computed on-the-fly via `leaf_hash_fn` (<= 3*Q leaf hashes!).
    pub fn open_pruned<FHash: FnMut(usize) -> [u8; 32]>(
        &self,
        sorted_unique_indices: &[usize],
        mut leaf_hash_fn: FHash,
    ) -> Vec<[u8; 32]> {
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
                    let sib_idx = idx ^ 1;
                    let sib = if lvl == 0 {
                        leaf_hash_fn(sib_idx)
                    } else if lvl == 1 {
                        let l = leaf_hash_fn(2 * sib_idx);
                        let r = leaf_hash_fn(2 * sib_idx + 1);
                        sha256_pair(&l, &r)
                    } else {
                        self.upper_layers[lvl - 2][sib_idx]
                    };
                    siblings.push(sib);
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
    let lvl2: Vec<[u8; 32]> = (0..(n / 4))
        .map(|i| {
            let h01 = sha256_pair(&leaves[4 * i], &leaves[4 * i + 1]);
            let h23 = sha256_pair(&leaves[4 * i + 2], &leaves[4 * i + 3]);
            sha256_pair(&h01, &h23)
        })
        .collect();
    let tree = CompactMerkleTree::from_level2_hashes(lvl2, h);
    let mut idxs = vec![0, 1, 2, 7, 15, 16, 100, 101, 511, 512, 1022, 1023];
    idxs.sort();
    idxs.dedup();
    let sibs = tree.open_pruned(&idxs, |j| leaves[j]);
    let pairs: Vec<(usize, [u8; 32])> = idxs.iter().map(|&i| (i, leaves[i])).collect();
    assert!(verify_pruned(h, &tree.root(), &pairs, &sibs));
    assert!(sibs.len() < idxs.len() * h);

    let mut bad_sibs = sibs.clone();
    bad_sibs[0][0] ^= 1;
    assert!(!verify_pruned(h, &tree.root(), &pairs, &bad_sibs));
}
