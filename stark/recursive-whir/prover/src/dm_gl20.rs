#![allow(dead_code)]
//! `4-ary DM-GL20` Poseidon2 over Goldilocks (`t = 20, r = 15, c = 5`, `R_F = 8, R_P = 22`, S-box `x^7`):
//! - 320-bit digests (`[F; 5]` = 40 bytes) and capacity (`159.21`-bit collision resistance).
//! - 4-ary Davies-Meyer compression (`compress4`) and add-into-rate leaf sponge (`hash_leaf`).
//! - Parallel 4-ary Merkle tree (`Merkle4Tree`, depth 9 = `4^9 = 2^18` leaves).
//! - Duplex Fiat-Shamir transcript (`Gl20Transcript`) with 24-thread parallel PoW grinder and
//!   optional permutation-trace recording for recursive outer AIR witness generation.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::field::{EF, EPSILON, F, P};
use crate::sha256::sha256;

pub const T: usize = 20;
pub const RATE: usize = 15;
pub const CAP: usize = 5;
pub const R_F_HALF: usize = 4;
pub const R_P: usize = 22;

pub type Digest5 = [F; 5];

pub const DOMAIN_LEAF: F = F(0x524543314c454146);
pub const TAG_POW: F = F(0x52454331504f5700);
pub const DOMAIN_FS_IN: [F; 4] = [
    F(0xade81d9677e8faab), F(0xd72d7dbaad12051a), F(0xb12a1231bc049858), F(0x5c37537dc8ef059d),
];

/// Invertible Plonky3-style small distinct diagonal for `M_I = diag(DIAG_20) + J_20`.
/// Verified full rank (no zero eigenvalues) via `1 + sum(1 / DIAG_20[i]) != 0 mod P`.
pub const DIAG_20: [F; 20] = [
    F(0xfffffffeffffffff), F(0x0000000000000001), F(0x0000000000000002), F(0x0000000000000004),
    F(0x0000000000000008), F(0x0000000000000010), F(0x0000000000000020), F(0x0000000000000040),
    F(0x0000000000000080), F(0x0000000000000100), F(0x0000000000000200), F(0x0000000000000400),
    F(0x0000000000000800), F(0x0000000000001000), F(0x0000000000002000), F(0x0000000000004000),
    F(0x0000000000008000), F(0x0000000000010000), F(0x0000000000020000), F(0x0000000000040000),
];

pub const RC_INIT: [[F; 20]; 4] = [
    [
        F(0x7ea8d6d9dd63cd3e), F(0x6b80fcffaedc0bca), F(0xc19b3dd6b8ed60ea), F(0x791610e11473d213),
        F(0xca0acbcfe0337f38), F(0x227c7fd32bdfee21), F(0x8e1a810cf0880c9c), F(0x3e4953755a32bd42),
        F(0xf529f499f28d1756), F(0x10a9372ac9812743), F(0xd5466df59e9c44a8), F(0x020c96be53f0a892),
        F(0x78b28ef9eda6af1e), F(0x28592b18d9d0a357), F(0xde2e2b2ed08be72b), F(0xc6faa3504c2d868f),
        F(0xe9c51e6b8ff445f8), F(0x3fd8a0cc324b62d8), F(0x3bbaf09191dd3da5), F(0xba64866c2fbadd28),
    ],
    [
        F(0xdfc5463df5f29a50), F(0x2ea5a1169835dcad), F(0x646622b1dbee0aaa), F(0x801a0a56edaae11b),
        F(0xfd7c7ec246298b0a), F(0xfb6f0681df39a229), F(0xe4b86a9da903d8c6), F(0xcfb5f71971ba24af),
        F(0x327be6dd723fb051), F(0xb184037703381b50), F(0x49c6a37dc38c40a1), F(0x7dee1ad4c7bcbc86),
        F(0x0cfd0146ea2fc605), F(0xdbfc976200c396a8), F(0xcd1b8418f6ab271a), F(0x13576b7f1a71cca3),
        F(0xa3843ce119e27180), F(0xe2a049673b84b721), F(0x37712e218d01c7d2), F(0x4d97a57dc00f0134),
    ],
    [
        F(0xb1032f38bd4f5cf7), F(0x22684cb14304a26a), F(0x43abbb9509a11da5), F(0xe57e288a0304f750),
        F(0xaebaf0fc26e54dfe), F(0xfbc1634532aecf70), F(0x24fbe83190f3a7cc), F(0x3df89fe27d708238),
        F(0x742753d82f17c323), F(0x4562ad0dcf8acf6b), F(0x5bf9e32b010ce742), F(0x756c3cd3f6c165e6),
        F(0xcda1b88297b28ee8), F(0xde3ed1dcea8356b7), F(0x9130ac71f5ad569f), F(0x77aa499b65986336),
        F(0x2afc23c8c132e512), F(0xcbb3927a814e9eb0), F(0x6b19feb25eb123f6), F(0x3f14bde9a8a0cb8e),
    ],
    [
        F(0x6e95c86846014632), F(0x8cf46fd5558a3c14), F(0x9bdffb1a7efd0041), F(0x75708bdd91eeb077),
        F(0x4d25cf4a12dbda53), F(0x10ec78f35c022288), F(0xb54875fb5e451ba0), F(0x2a32ae2da68c8256),
        F(0x67c93c54c1b58494), F(0x52681bccde9e852c), F(0x16498b8d18ef11db), F(0x8bd4409b8a3112f5),
        F(0x0585a984469a0ab6), F(0x4a47d942d3637216), F(0xa2ded02ac26e84bc), F(0xc482fb4529c3bc1a),
        F(0x63b08e3a1750a2d9), F(0xf9df25dbfd70dc01), F(0x14ce5673f22780c9), F(0x21b3a368c0f0320f),
    ],
];

pub const RC_INT: [F; 22] = [
    F(0xe97b233dccce171f), F(0xae8a98b6b124bf4f), F(0xade14982f219d963), F(0x6e36b3b98cd6c3fc),
    F(0x25671c11168d62cb), F(0x151187cbdae3333f), F(0x8e6568a6dfebaf2b), F(0x6665a31ae573abfd),
    F(0x604196323cf8f696), F(0x9e0d81c76acebd7d), F(0xce6717ea9fdf1779), F(0xc34345fdcb40c04b),
    F(0x9ed63a5b36bd3e10), F(0x53916864469383ff), F(0x0156cc072b3a0ad0), F(0xfe62ec3feb5512e6),
    F(0x2d9bf125fba8e953), F(0x027e6adb18f98861), F(0xa00f65d4861afd4b), F(0x5b5103e6bc0e8e02),
    F(0xa1a40a0cea18fdcc), F(0xd3aa1f77c3844173),
];

pub const RC_FINAL: [[F; 20]; 4] = [
    [
        F(0x05a510bd2a59c565), F(0x16ef1c63528d2072), F(0x35d92523bbc9ce7d), F(0x47b1ba11d3e1affd),
        F(0x4366a8b7084a9fb3), F(0x9c6ff519bdbd19e9), F(0xdf25df94232b9e9c), F(0xec3dff6f44492fe3),
        F(0xf91cac9cb5a7a891), F(0x535e3099f6bacf74), F(0xf6a3241d1421c015), F(0x4bdd465597450db1),
        F(0x47b0b10ebf6953d3), F(0x4e671077552678a2), F(0x8b5881c480f3fb39), F(0x92d567c9c9810cac),
        F(0x88e93248c64fde04), F(0x032810a2eabdee3a), F(0x8fa434af6fbce88a), F(0xec80f53ad9723251),
    ],
    [
        F(0xc7ec75dd4c6ace7a), F(0xd496a0e621abeb09), F(0xb13d50e8488dc954), F(0xd6e5a566d5414b2f),
        F(0x9818072a6b79810f), F(0xfa3f795dc0d418a3), F(0xffc4df797407e2d0), F(0x622ab5ef319ef966),
        F(0x095475ff0a0007a5), F(0x948c3ffaf65c5bd1), F(0x207b581fb4a2ddc6), F(0x9337670642c95eff),
        F(0x66dbadafe8373b4d), F(0x6db1c879460828b8), F(0x7303e41c9de945ec), F(0x9bcde9c42008f81c),
        F(0x9ab29d5c3cc7ec50), F(0x9fc81f6a247ab607), F(0xf4027f57bc89caaf), F(0x9020259e8bf0db93),
    ],
    [
        F(0x8a8746d5078b5fbb), F(0x33567b3dcbb47163), F(0x7ff18cec475b7542), F(0x66c014553d8417c4),
        F(0xc322a3f3222ace71), F(0x53aaeeec72aed2ae), F(0xc72ba4ab8a3f1b19), F(0x3e6f1a40a19e10f1),
        F(0x137d6ca65c4879d2), F(0xad4d9c27779b1502), F(0xb1307d238625e56b), F(0x19bfd5b4665fdd23),
        F(0xebdae1ea312db1ae), F(0x7045bc352eed2065), F(0x8792448b87375461), F(0x1a73806fb70a5640),
        F(0xa75084cdd7b8966f), F(0x6219a201e42d7154), F(0xdecb9868245fc235), F(0xce5cff392fbbb7f2),
    ],
    [
        F(0x43df13a1e76e82bb), F(0x003841990444c8bd), F(0xc9b7719267e1a084), F(0x91e28ed6f651a58d),
        F(0x6017404a19ca0673), F(0xcf6ddeccdc4d8ff5), F(0xebe52050a8b702b5), F(0x3fda078245ed419f),
        F(0xd9867199d0ab9422), F(0x6210ef49e94cef1d), F(0xc3ea5837774653dd), F(0xb97604f5fff2d4ff),
        F(0x9d409178e4a2c876), F(0xa1b926793394c316), F(0xa039a0db05c9dd4d), F(0xe0b01d18bfe5cb1d),
        F(0x44e61f1d02d1f388), F(0x7f02e991f2273af6), F(0x6652059e9b66ee54), F(0x2a55ee635f3e1c29),
    ],
];

/// Recorded single `DM-GL20` permutation call (used by Agent B to populate the 5-row outer AIR trace).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermRecord {
    pub input: [F; T],
    pub output: [F; T],
    pub is_dm: bool,
    pub dm_out: Option<Digest5>,
}

#[inline(always)]
pub fn sbox7(x: F) -> F {
    let x2 = x.square();
    let x4 = x2.square();
    let x3 = x2.mul(x);
    x4.mul(x3)
}

/// Apply Plonky3 `M4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]` to a 4-element chunk in-place.
#[inline(always)]
pub fn apply_m4(chunk: &mut [F; 4]) {
    let x0 = chunk[0];
    let x1 = chunk[1];
    let x2 = chunk[2];
    let x3 = chunk[3];
    let t01 = x0.add(x1);
    let t23 = x2.add(x3);
    let t0123 = t01.add(t23);
    let t01123 = t0123.add(x1);
    let t01233 = t0123.add(x3);
    chunk[3] = t01233.add(x0.add(x0));
    chunk[1] = t01123.add(x2.add(x2));
    chunk[0] = t01123.add(t01);
    chunk[2] = t01233.add(t23);
}

/// External linear layer `M_E`: 5× Plonky3 `M4` + 4-lane cross-chunk sum.
#[inline(always)]
pub fn apply_me(state: &mut [F; T]) {
    for g in 0..5 {
        let base = 4 * g;
        let mut c = [state[base], state[base + 1], state[base + 2], state[base + 3]];
        apply_m4(&mut c);
        state[base] = c[0];
        state[base + 1] = c[1];
        state[base + 2] = c[2];
        state[base + 3] = c[3];
    }
    let mut s = [F::ZERO; 4];
    for g in 0..5 {
        let base = 4 * g;
        s[0] = s[0].add(state[base]);
        s[1] = s[1].add(state[base + 1]);
        s[2] = s[2].add(state[base + 2]);
        s[3] = s[3].add(state[base + 3]);
    }
    for g in 0..5 {
        let base = 4 * g;
        state[base] = state[base].add(s[0]);
        state[base + 1] = state[base + 1].add(s[1]);
        state[base + 2] = state[base + 2].add(s[2]);
        state[base + 3] = state[base + 3].add(s[3]);
    }
}

#[inline(always)]
fn mul_pow2(x: F, k: u32) -> F {
    debug_assert!(k >= 1 && k <= 31);
    let lo = x.0 << k;
    let hi = x.0 >> (64 - k);
    let (mut res, carry) = lo.overflowing_add(hi * EPSILON);
    if carry {
        res = res.wrapping_add(EPSILON);
    }
    if res >= P {
        res -= P;
    }
    F(res)
}

/// Internal linear layer `M_I`: `state[i] = DIAG_20[i] * state[i] + sum_j state[j]`.
#[inline(always)]
pub fn apply_mi(state: &mut [F; T]) {
    let mut sum = state[0];
    for i in 1..T {
        sum = sum.add(state[i]);
    }
    // lane 0: DIAG_20[0] = P - 2 = -2 -> sum - 2 * state[0]
    let two_s0 = state[0].add(state[0]);
    state[0] = sum.sub(two_s0);
    // lane 1: DIAG_20[1] = 1 -> state[1] + sum
    state[1] = state[1].add(sum);
    // lanes 2..20: DIAG_20[i] = 2^(i-1)
    for i in 2..T {
        state[i] = mul_pow2(state[i], (i - 1) as u32).add(sum);
    }
}

/// Poseidon2 `GL20` permutation (`t = 20, R_F = 8, R_P = 22`, S-box `x^7`).
#[inline]
pub fn permute(state: &mut [F; T]) {
    // Initial external linear layer
    apply_me(state);

    // 4 initial full rounds
    for r in 0..R_F_HALF {
        let rc = &RC_INIT[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }

    // 22 partial rounds
    for r in 0..R_P {
        state[0] = sbox7(state[0].add(RC_INT[r]));
        apply_mi(state);
    }

    // 4 final full rounds
    for r in 0..R_F_HALF {
        let rc = &RC_FINAL[r];
        for i in 0..T {
            state[i] = sbox7(state[i].add(rc[i]));
        }
        apply_me(state);
    }
}

/// 4-ary Davies-Meyer compression: `out[i] = P_20(x)[i] + x[i]` for `i = 0..5`.
#[inline]
pub fn compress4(children: [Digest5; 4]) -> Digest5 {
    let mut x = [F::ZERO; T];
    for c in 0..4 {
        x[5 * c..5 * c + 5].copy_from_slice(&children[c]);
    }
    let mut s = x;
    permute(&mut s);
    [
        s[0].add(x[0]),
        s[1].add(x[1]),
        s[2].add(x[2]),
        s[3].add(x[3]),
        s[4].add(x[4]),
    ]
}

/// Traced 4-ary Davies-Meyer compression recording the exact `PermRecord`.
pub fn compress4_traced(children: [Digest5; 4]) -> (Digest5, PermRecord) {
    let mut x = [F::ZERO; T];
    for c in 0..4 {
        x[5 * c..5 * c + 5].copy_from_slice(&children[c]);
    }
    let mut s = x;
    permute(&mut s);
    let out = [
        s[0].add(x[0]),
        s[1].add(x[1]),
        s[2].add(x[2]),
        s[3].add(x[3]),
        s[4].add(x[4]),
    ];
    (
        out,
        PermRecord {
            input: x,
            output: s,
            is_dm: true,
            dm_out: Some(out),
        },
    )
}

/// Add-into-rate leaf sponge (`rate = 15, cap = 5`, `state[15..20] = [DOMAIN_LEAF, len, 0, 0, 0]`).
pub fn hash_leaf(elems: &[F]) -> Digest5 {
    let mut state = [F::ZERO; T];
    state[15] = DOMAIN_LEAF;
    state[16] = F(elems.len() as u64);
    if elems.is_empty() {
        permute(&mut state);
    } else {
        for chunk in elems.chunks(RATE) {
            for (i, &e) in chunk.iter().enumerate() {
                state[i] = state[i].add(e);
            }
            permute(&mut state);
        }
    }
    [state[0], state[1], state[2], state[3], state[4]]
}

/// Traced leaf sponge recording every `PermRecord`.
pub fn hash_leaf_traced(elems: &[F]) -> (Digest5, Vec<PermRecord>) {
    let mut state = [F::ZERO; T];
    state[15] = DOMAIN_LEAF;
    state[16] = F(elems.len() as u64);
    let mut recs = Vec::with_capacity((elems.len() + RATE - 1).max(1) / RATE);
    if elems.is_empty() {
        let inp = state;
        permute(&mut state);
        recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
    } else {
        for chunk in elems.chunks(RATE) {
            for (i, &e) in chunk.iter().enumerate() {
                state[i] = state[i].add(e);
            }
            let inp = state;
            permute(&mut state);
            recs.push(PermRecord { input: inp, output: state, is_dm: false, dm_out: None });
        }
    }
    ([state[0], state[1], state[2], state[3], state[4]], recs)
}

// ===================================================================== 4-ary DM-GL20 Merkle Tree

pub struct Merkle4Tree {
    pub depth: usize,
    /// `layers[0]` = `4^depth` leaf digests, `layers[depth]` = `[root]`.
    pub layers: Vec<Vec<Digest5>>,
}

impl Merkle4Tree {
    /// Build a 4-ary `DM-GL20` Merkle tree bottom-up across all available CPU threads.
    pub fn from_leaves(leaf_digests: Vec<Digest5>) -> Self {
        let n = leaf_digests.len();
        assert!(n >= 4 && n.is_power_of_two());
        let log2_n = n.trailing_zeros() as usize;
        assert!(log2_n % 2 == 0, "4-ary Merkle tree requires 4^depth leaves, got 2^{}", log2_n);
        let depth = log2_n / 2;

        let mut layers = Vec::with_capacity(depth + 1);
        layers.push(leaf_digests);

        let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(4);

        for lvl in 0..depth {
            let prev = &layers[lvl];
            let next_len = prev.len() / 4;
            let mut next = vec![[F::ZERO; 5]; next_len];
            if next_len >= 1024 {
                let chunk = (next_len + n_threads - 1) / n_threads;
                std::thread::scope(|s| {
                    for (t_idx, out_chunk) in next.chunks_mut(chunk).enumerate() {
                        let start = t_idx * chunk;
                        s.spawn(move || {
                            for (k, dst) in out_chunk.iter_mut().enumerate() {
                                let idx = start + k;
                                let b = 4 * idx;
                                *dst = compress4([prev[b], prev[b + 1], prev[b + 2], prev[b + 3]]);
                            }
                        });
                    }
                });
            } else {
                for idx in 0..next_len {
                    let b = 4 * idx;
                    next[idx] = compress4([prev[b], prev[b + 1], prev[b + 2], prev[b + 3]]);
                }
            }
            layers.push(next);
        }

        Self { depth, layers }
    }

    pub fn root(&self) -> Digest5 {
        self.layers[self.depth][0]
    }

    /// Open `leaf_idx`, returning `depth` levels of 3 sibling digests in ascending child-slot order
    /// (skipping self's slot `cur_idx & 3`).
    pub fn open(&self, leaf_idx: usize) -> Vec<[Digest5; 3]> {
        assert!(leaf_idx < self.layers[0].len());
        let mut sibs = Vec::with_capacity(self.depth);
        let mut idx = leaf_idx;
        for lvl in 0..self.depth {
            let slot = idx & 3;
            let group_base = idx & !3;
            let mut s3 = [[F::ZERO; 5]; 3];
            let mut k = 0;
            for c in 0..4 {
                if c != slot {
                    s3[k] = self.layers[lvl][group_base + c];
                    k += 1;
                }
            }
            sibs.push(s3);
            idx >>= 2;
        }
        sibs
    }

    /// Verify a 4-ary Merkle opening path against `root`.
    pub fn verify_path(
        root: Digest5,
        leaf_idx: usize,
        leaf_digest: Digest5,
        sibs: &[[Digest5; 3]],
    ) -> bool {
        let depth = sibs.len();
        if depth == 0 || depth > 31 || leaf_idx >= (1usize << (2 * depth)) {
            return false;
        }
        let mut cur = leaf_digest;
        let mut idx = leaf_idx;
        for lvl in 0..depth {
            let slot = idx & 3;
            let mut children = [[F::ZERO; 5]; 4];
            let mut k = 0;
            for c in 0..4 {
                if c == slot {
                    children[c] = cur;
                } else {
                    children[c] = sibs[lvl][k];
                    k += 1;
                }
            }
            cur = compress4(children);
            idx >>= 2;
        }
        cur == root
    }

    /// Traced 4-ary Merkle path verification returning `(ok, computed_root, perm_records)`.
    pub fn verify_path_traced(
        root: Digest5,
        leaf_idx: usize,
        leaf_digest: Digest5,
        sibs: &[[Digest5; 3]],
    ) -> (bool, Digest5, Vec<PermRecord>) {
        let depth = sibs.len();
        let mut recs = Vec::with_capacity(depth);
        if depth == 0 || depth > 31 || leaf_idx >= (1usize << (2 * depth)) {
            return (false, [F::ZERO; 5], recs);
        }
        let mut cur = leaf_digest;
        let mut idx = leaf_idx;
        for lvl in 0..depth {
            let slot = idx & 3;
            let mut children = [[F::ZERO; 5]; 4];
            let mut k = 0;
            for c in 0..4 {
                if c == slot {
                    children[c] = cur;
                } else {
                    children[c] = sibs[lvl][k];
                    k += 1;
                }
            }
            let (parent, rec) = compress4_traced(children);
            recs.push(rec);
            cur = parent;
            idx >>= 2;
        }
        (cur == root, cur, recs)
    }
}

// ===================================================================== Duplex GL20 Fiat-Shamir Transcript

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SpongeMode {
    Absorb(usize),
    Squeeze(usize),
}

#[derive(Clone, Debug)]
pub struct Gl20Transcript {
    pub state: [F; T],
    mode: SpongeMode,
    trace: Option<Vec<PermRecord>>,
}

impl Gl20Transcript {
    /// Initialize transcript by absorbing `DOMAIN_FS_IN` into lanes `0..4` and permuting once.
    pub fn init() -> Self {
        Self::init_with_trace(false)
    }

    pub fn init_with_trace(record_trace: bool) -> Self {
        let mut state = [F::ZERO; T];
        state[0..4].copy_from_slice(&DOMAIN_FS_IN);
        let inp = state;
        permute(&mut state);
        let trace = if record_trace {
            Some(vec![PermRecord { input: inp, output: state, is_dm: false, dm_out: None }])
        } else {
            None
        };
        Self { state, mode: SpongeMode::Absorb(0), trace }
    }

    pub fn take_trace(&mut self) -> Vec<PermRecord> {
        self.trace.take().unwrap_or_default()
    }

    #[inline(always)]
    fn run_perm(&mut self) {
        let inp = self.state;
        permute(&mut self.state);
        if let Some(ref mut tr) = self.trace {
            tr.push(PermRecord { input: inp, output: self.state, is_dm: false, dm_out: None });
        }
    }

    /// Add-into-rate duplex absorb.
    pub fn absorb(&mut self, elems: &[F]) {
        let mut pos = match self.mode {
            SpongeMode::Absorb(p) => p,
            SpongeMode::Squeeze(_) => 0,
        };
        for &e in elems {
            if pos == RATE {
                self.run_perm();
                pos = 0;
            }
            self.state[pos] = self.state[pos].add(e);
            pos += 1;
        }
        self.mode = SpongeMode::Absorb(pos);
    }

    #[inline]
    pub fn absorb_digest(&mut self, d: &Digest5) {
        self.absorb(d);
    }

    #[inline]
    pub fn absorb_ef(&mut self, v: EF) {
        self.absorb(&v.0);
    }

    pub fn absorb_efs(&mut self, vals: &[EF]) {
        let mut buf = Vec::with_capacity(vals.len() * 3);
        for &v in vals {
            buf.extend_from_slice(&v.0);
        }
        self.absorb(&buf);
    }

    /// Ensure at least `need` (`<= RATE`) squeezed lanes are ready, permuting if needed.
    #[inline]
    fn ensure_squeeze(&mut self, need: usize) -> usize {
        debug_assert!(need <= RATE);
        match self.mode {
            SpongeMode::Absorb(p) => {
                if p > 0 {
                    self.run_perm();
                }
                self.mode = SpongeMode::Squeeze(0);
                0
            }
            SpongeMode::Squeeze(q) => {
                if q + need > RATE {
                    self.run_perm();
                    self.mode = SpongeMode::Squeeze(0);
                    0
                } else {
                    q
                }
            }
        }
    }

    pub fn squeeze_f(&mut self) -> F {
        let q = self.ensure_squeeze(1);
        let v = self.state[q];
        self.mode = SpongeMode::Squeeze(q + 1);
        v
    }

    pub fn squeeze_ef(&mut self) -> EF {
        let q = self.ensure_squeeze(3);
        let v = EF([self.state[q], self.state[q + 1], self.state[q + 2]]);
        self.mode = SpongeMode::Squeeze(q + 3);
        v
    }

    /// Squeeze `count` raw (non-deduped, unsorted) query indices in `[0, 2^log_domain)`.
    /// Consumes 1 Goldilocks lane per index (`lane.0 & ((1u64 << log_domain) - 1)`).
    pub fn squeeze_indices_raw(&mut self, count: usize, log_domain: usize) -> Vec<usize> {
        assert!(log_domain > 0 && log_domain <= 30);
        let mask = (1u64 << log_domain) - 1;
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let lane = self.squeeze_f();
            out.push((lane.0 & mask) as usize);
        }
        out
    }

    /// Prepare the pre-nonce state after absorbing `TAG_POW` and locating the slot for `nonce`.
    fn prepare_pow_slot(&mut self) -> ([F; T], usize) {
        self.absorb(&[TAG_POW]);
        let mut pos = match self.mode {
            SpongeMode::Absorb(p) => p,
            SpongeMode::Squeeze(_) => unreachable!(),
        };
        if pos == RATE {
            self.run_perm();
            pos = 0;
        }
        (self.state, pos)
    }

    /// Verify a PoW nonce: absorb `[TAG_POW, F(nonce)]`, permute, require low `bits` of `state[0]` == 0.
    /// Leaves transcript in `Squeeze(1)` so `state[1..15]` remain available without a redundant permute.
    pub fn check_pow(&mut self, bits: u32, nonce: u64) -> bool {
        if bits == 0 {
            return true;
        }
        assert!(bits <= 32);
        if nonce >= P {
            return false;
        }
        self.absorb(&[TAG_POW, F(nonce)]);
        self.run_perm();
        self.mode = SpongeMode::Squeeze(1);
        let mask = (1u64 << bits) - 1;
        (self.state[0].0 & mask) == 0
    }

    /// Advance transcript with an arbitrary PoW nonce without checking the low-bit predicate (for defect proofs).
    pub fn advance_pow_unchecked(&mut self, nonce: u64) {
        self.absorb(&[TAG_POW, F(nonce)]);
        self.run_perm();
        self.mode = SpongeMode::Squeeze(1);
    }

    /// Parallel PoW grinder across all available CPU threads. Returns the winning nonce and advances transcript.
    pub fn grind_pow(&mut self, bits: u32) -> u64 {
        if bits == 0 {
            return 0;
        }
        assert!(bits <= 32);
        let mask = (1u64 << bits) - 1;

        // Clone without trace to locate pre-nonce state and slot
        let mut tmp = Self { state: self.state, mode: self.mode, trace: None };
        let (base_state, nonce_slot) = tmp.prepare_pow_slot();

        if bits <= 14 {
            let mut nonce = 0u64;
            loop {
                let mut s = base_state;
                s[nonce_slot] = s[nonce_slot].add(F(nonce));
                permute(&mut s);
                if (s[0].0 & mask) == 0 {
                    assert!(self.check_pow(bits, nonce));
                    return nonce;
                }
                nonce += 1;
            }
        }

        let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
        let found = AtomicBool::new(false);
        let best_nonce = AtomicU64::new(u64::MAX);
        let chunk_size: u64 = 1 << 14;
        let next_chunk = AtomicU64::new(0);

        std::thread::scope(|scope| {
            for _ in 0..n_threads {
                let found_ref = &found;
                let best_ref = &best_nonce;
                let next_ref = &next_chunk;
                scope.spawn(move || {
                    while !found_ref.load(Ordering::Relaxed) {
                        let start = next_ref.fetch_add(chunk_size, Ordering::Relaxed);
                        let end = start + chunk_size;
                        for nonce in start..end {
                            let mut s = base_state;
                            s[nonce_slot] = s[nonce_slot].add(F(nonce));
                            permute(&mut s);
                            if (s[0].0 & mask) == 0 {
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
        assert!(self.check_pow(bits, nonce), "grind_pow produced invalid nonce");
        nonce
    }
}

/// Regenerate round constants from SHA-256 and assert bit-exact match with pinned constants.
pub fn verify_pinned_constants() {
    let mut rcs = Vec::with_capacity(4 * T + R_P + 4 * T);
    let mut idx = 0u32;
    let mut buf = [0u8; 22];
    buf[0..18].copy_from_slice(b"rec1-dm-gl20-rc-v1");
    while rcs.len() < 4 * T + R_P + 4 * T {
        buf[18..22].copy_from_slice(&idx.to_le_bytes());
        idx += 1;
        let h = sha256(&buf);
        let v = u64::from_le_bytes(h[0..8].try_into().unwrap());
        if v < P {
            rcs.push(F(v));
        }
    }
    for r in 0..4 {
        for i in 0..T {
            assert_eq!(RC_INIT[r][i], rcs[r * T + i], "RC_INIT[{}][{}] mismatch", r, i);
        }
    }
    for r in 0..R_P {
        assert_eq!(RC_INT[r], rcs[4 * T + r], "RC_INT[{}] mismatch", r);
    }
    for r in 0..4 {
        for i in 0..T {
            assert_eq!(
                RC_FINAL[r][i],
                rcs[4 * T + R_P + r * T + i],
                "RC_FINAL[{}][{}] mismatch",
                r,
                i
            );
        }
    }
    let h_fs = sha256(b"rec1-g2a-inner-v1");
    for k in 0..4 {
        let v = u64::from_le_bytes(h_fs[8 * k..8 * k + 8].try_into().unwrap()) % P;
        assert_eq!(DOMAIN_FS_IN[k], F(v), "DOMAIN_FS_IN[{}] mismatch", k);
    }
}

/// Compute rank of a 20x20 matrix over Goldilocks `F_p` via Gaussian elimination.
fn matrix_rank_20(mut m: [[F; T]; T]) -> usize {
    let mut rank = 0;
    for col in 0..T {
        let mut pivot = None;
        for row in rank..T {
            if m[row][col].0 != 0 {
                pivot = Some(row);
                break;
            }
        }
        let Some(p) = pivot else { continue };
        m.swap(rank, p);
        let inv = m[rank][col].inv();
        for j in col..T {
            m[rank][j] = m[rank][j].mul(inv);
        }
        for row in 0..T {
            if row != rank && m[row][col].0 != 0 {
                let factor = m[row][col];
                for j in col..T {
                    m[row][j] = m[row][j].sub(factor.mul(m[rank][j]));
                }
            }
        }
        rank += 1;
    }
    rank
}

pub fn self_test() {
    verify_pinned_constants();

    // 0. Verify fast apply_mi matches reference DIAG_20[i] * state[i] + sum bit-for-bit
    let edge_vals = [0u64, 1, 2, EPSILON, P - 1, P - 2, 0xFFFF_FFFF_0000_0000, 0x8000_0000_0000_0000, 0x1234_5678_9abc_def0];
    for &v in &edge_vals {
        for k in 1..=18u32 {
            assert_eq!(mul_pow2(F(v), k), F(v).mul(F(1u64 << k)));
        }
    }
    let mut ref_in = [F::ZERO; T];
    for i in 0..T {
        ref_in[i] = F(edge_vals[i % edge_vals.len()]).add(F(i as u64 * 1234567));
    }
    let mut fast_out = ref_in;
    apply_mi(&mut fast_out);
    let mut sum_ref = F::ZERO;
    for i in 0..T { sum_ref = sum_ref.add(ref_in[i]); }
    for i in 0..T {
        assert_eq!(fast_out[i], ref_in[i].mul(DIAG_20[i]).add(sum_ref));
    }

    // 1. Check DIAG_20 distinctness, non-zero, Sherman-Morrison criterion, and full matrix rank of M_I and M_E
    for i in 0..T {
        assert_ne!(DIAG_20[i], F::ZERO, "DIAG_20[{}] is zero", i);
        for j in (i + 1)..T {
            assert_ne!(DIAG_20[i], DIAG_20[j], "DIAG_20 duplicate at {},{}", i, j);
        }
    }
    let mut inv_sum = F::ZERO;
    for &d in &DIAG_20 {
        inv_sum = inv_sum.add(d.inv());
    }
    assert_ne!(inv_sum.add(F::ONE), F::ZERO, "M_I has zero eigenvalue (1 + sum(1/d_i) == 0)!");

    let mut mat_mi = [[F::ZERO; T]; T];
    let mut mat_me = [[F::ZERO; T]; T];
    for col in 0..T {
        let mut e_i = [F::ZERO; T];
        e_i[col] = F::ONE;
        let mut out_mi = e_i;
        apply_mi(&mut out_mi);
        let mut out_me = e_i;
        apply_me(&mut out_me);
        for row in 0..T {
            mat_mi[row][col] = out_mi[row];
            mat_me[row][col] = out_me[row];
        }
    }
    assert_eq!(matrix_rank_20(mat_mi), T, "M_I is not full rank!");
    assert_eq!(matrix_rank_20(mat_me), T, "M_E is not full rank!");

    // 2. Permutation non-degeneracy / full diffusion on 1-lane perturbation
    let mut s0 = [F::ZERO; T];
    let mut s1 = [F::ZERO; T];
    s1[0] = F::ONE;
    permute(&mut s0);
    permute(&mut s1);
    for i in 0..T {
        assert_ne!(s0[i], s1[i], "DM-GL20 diffusion failed at lane {}", i);
        assert_ne!(s0[i], F::ZERO, "DM-GL20 zero output at lane {}", i);
    }

    // 3. compress4 and hash_leaf traced == untraced + exact perm counts
    let leaf34: Vec<F> = (0..34).map(|i| F(i as u64 + 1)).collect();
    let (h34, recs34) = hash_leaf_traced(&leaf34);
    assert_eq!(h34, hash_leaf(&leaf34));
    assert_eq!(recs34.len(), 3, "34-elem leaf should use 3 perms");

    let leaf50: Vec<F> = (0..50).map(|i| F(i as u64 + 100)).collect();
    let (h50, recs50) = hash_leaf_traced(&leaf50);
    assert_eq!(h50, hash_leaf(&leaf50));
    assert_eq!(recs50.len(), 4, "50-elem leaf should use 4 perms");

    let c_in = [h34, h50, [F(1), F(2), F(3), F(4), F(5)], [F(9), F(8), F(7), F(6), F(5)]];
    let (c_out, c_rec) = compress4_traced(c_in);
    assert_eq!(c_out, compress4(c_in));
    assert!(c_rec.is_dm && c_rec.dm_out == Some(c_out));

    // 4. 4-ary Merkle tree (depth 4 = 256 leaves): open/verify/traced/tamper
    let leaves: Vec<Digest5> = (0..256).map(|i| hash_leaf(&[F(i as u64), F(i as u64 * 7 + 3)])).collect();
    let tree = Merkle4Tree::from_leaves(leaves.clone());
    let root = tree.root();
    for &idx in &[0usize, 1, 2, 3, 4, 15, 63, 127, 254, 255] {
        let sibs = tree.open(idx);
        assert_eq!(sibs.len(), 4);
        assert!(Merkle4Tree::verify_path(root, idx, leaves[idx], &sibs));
        let (ok, r2, precs) = Merkle4Tree::verify_path_traced(root, idx, leaves[idx], &sibs);
        assert!(ok && r2 == root && precs.len() == 4);

        // Tamper leaf
        let mut bad_leaf = leaves[idx];
        bad_leaf[0] = bad_leaf[0].add(F::ONE);
        assert!(!Merkle4Tree::verify_path(root, idx, bad_leaf, &sibs));

        // Tamper sibling
        let mut bad_sibs = sibs.clone();
        bad_sibs[2][1][4] = bad_sibs[2][1][4].add(F::ONE);
        assert!(!Merkle4Tree::verify_path(root, idx, leaves[idx], &bad_sibs));

        // Wrong index
        assert!(!Merkle4Tree::verify_path(root, idx ^ 1, leaves[idx], &sibs));
    }

    // 5. Gl20Transcript determinism, boundary absorbs, indices, and PoW
    for len in [1usize, 14, 15, 16, 30, 31] {
        let mut tr1 = Gl20Transcript::init_with_trace(true);
        let mut tr2 = Gl20Transcript::init();
        let data: Vec<F> = (0..len).map(|i| F(i as u64 + 42)).collect();
        tr1.absorb(&data);
        tr2.absorb(&data);
        let e1 = tr1.squeeze_ef();
        let e2 = tr2.squeeze_ef();
        assert_eq!(e1, e2);
        let q1 = tr1.squeeze_indices_raw(23, 18);
        let q2 = tr2.squeeze_indices_raw(23, 18);
        assert_eq!(q1, q2);
        assert_eq!(q1.len(), 23);
        assert!(q1.iter().all(|&x| x < (1 << 18)));
        assert!(!tr1.take_trace().is_empty());
    }

    // PoW grind + verify + tamper fail
    let mut tr_p = Gl20Transcript::init();
    tr_p.absorb(&[F(123), F(456)]);
    let mut tr_v = tr_p.clone();
    let mut tr_bad = tr_p.clone();
    let nonce = tr_p.grind_pow(16);
    assert!(tr_v.check_pow(16, nonce));
    assert_eq!(tr_p.squeeze_ef(), tr_v.squeeze_ef());
    let bad_nonce = (0u64..).find(|&n| !tr_bad.clone().check_pow(16, n)).unwrap();
    assert!(!tr_bad.check_pow(16, bad_nonce));
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_dm_gl20_all_and_bench() {
        self_test();

        // Benchmark single-thread DM-GL20 perm throughput
        let iters = 200_000usize;
        let mut st = [F::ZERO; T];
        for i in 0..T {
            st[i] = F(i as u64 + 1);
        }
        let t0 = Instant::now();
        for _ in 0..iters {
            permute(&mut st);
            std::hint::black_box(&st);
        }
        let dt = t0.elapsed().as_secs_f64();
        let perms_per_sec = iters as f64 / dt;

        // Benchmark parallel PoW(20) grind vs 1-thread estimate
        let mut tr = Gl20Transcript::init();
        tr.absorb(&[F(0xdeadbeef), F(0xcafebabe)]);
        let t_pow = Instant::now();
        let nonce = tr.grind_pow(20);
        let dt_pow = t_pow.elapsed().as_secs_f64();

        // Benchmark depth-9 (4^9 = 262,144 leaves) 4-ary Merkle tree build
        let n_leaves = 1usize << 18;
        let leaves: Vec<Digest5> = (0..n_leaves)
            .map(|i| [F(i as u64), F(i as u64 ^ 0x5555), F(1), F(2), F(3)])
            .collect();
        let t_tree = Instant::now();
        let tree = Merkle4Tree::from_leaves(leaves);
        let dt_tree = t_tree.elapsed().as_secs_f64();
        let sibs = tree.open(123456);
        assert_eq!(sibs.len(), 9);
        assert!(Merkle4Tree::verify_path(
            tree.root(),
            123456,
            tree.layers[0][123456],
            &sibs
        ));

        eprintln!(
            "[DM-GL20] 1T perm={:.2} Mperm/s ({:.2} us/perm) | PoW(20) 24T={:.1} ms (nonce={}) | Merkle4(depth=9, 262k leaves)={:.1} ms",
            perms_per_sec / 1e6,
            (dt / iters as f64) * 1e6,
            dt_pow * 1000.0,
            nonce,
            dt_tree * 1000.0
        );
    }
}
