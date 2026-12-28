#![allow(dead_code)]
//! Unified Pure-`L1_PLONK` Recursive Verifier Compiler for **`IVC_PLONK`** (`P128K` & `P64K`).
//!
//! ONE single parameterized `L1PlonkBuilder` compiler (`compile_verify_ivc_plonk`) verifies ANY
//! `IvcPlonkProof` (`P128K` or `P64K`) and powers ALL THREE recursive IVC circuits:
//! 1. **`build_ivc_node2_trace`** (`log_rows = 17`, `P128K`): verifies `2 × P128K` children `[L, R]`,
//!    enforces inductive `v_self_rt_pre` pinning on BOTH children + state/boot/ctx/io chaining +
//!    `WRITE_OUT` uniqueness, outputs compressed `node_stmt_hash[0..5]`.
//! 2. **`build_ivc_root_64k_trace`** (`log_rows = 16`, `P64K`): verifies `1 × P128K` tree root
//!    (supporting `K = 2` via `RT_PRE_LEAF2` AND `K = 4..64` via `RT_PRE_NODE2` with inductive
//!    `v_self_hash == RT_PRE_NODE2` check!), enforces `state_in == INIT_STATE_HASH`, `halted_in == 0`,
//!    `halted_out == 1`, `exit_code_in == 0`, `exit_code_out == 0`, and emits canonical `PubStmt16`
//!    (`128 B`, matching `onchain/tx.mjs`!).
//! 3. **`build_l1p_32k_ivc_root_trace`** (`log_rows = 15`, `L1_PLONK_32K`): verifies `1 × P64K`
//!    with `CAP_PRE_ROOT_64K` pinned statically in `Consts` -> settles directly inside the **100%-unchanged
//!    `outer_whir_plonk.rs` & `94,266 B` (10-input, `19.5 ms`) CashVM verifier on unmodified BCHN `v29.2.0`**!

use crate::dm_gl16::{
    empty_hashes_3ary, Digest5, Gl16Transcript, DOMAIN_FS_IN, DOMAIN_LEAF, DOMAIN_NODE_3, RATE,
    RATE_EF, RC_FINAL, RC_INIT, RC_INT, T, TAG_POW,
};
use crate::emu::CHUNK_PC_INIT;
use crate::fft::bitrev;
use crate::field::{EF, F, P};
use crate::gkr4_logup::GKR4_DEG;
use crate::ivc_plonk::{
    fold_cap_to_root, ivc_plonk_round_geoms, IvcPlonkProfile, IvcPlonkProof, IvcPlonkWhirConfig,
};
use crate::ivc_stmt::{NodeStatement, DOMAIN_IVC_NODE, NODE_STMT_EFS};
use crate::l1_plonk::{
    L1PlonkBuilder, L1PlonkTrace, Wire3, L1P_DEG_ZC, L1P_LOG_COLS_W,
    L1P_LOG_NEXT_W, L1P_N_COLS_P, L1P_N_COLS_W, L1P_N_NEXT_W, L1P_N_ROWS, L1P_TAG_PUB,
};
use crate::rv32im_air::init_chunk_state_hash;
use crate::wcpu128_prover::{absorb_cap_ef2, absorb_digest_ef2, WcpuRoundGeom};

// ========================================================================= Shared Pre-allocated Constants

pub struct IvcPlonkVerConsts {
    pub cfg: IvcPlonkWhirConfig,
    pub geoms: [WcpuRoundGeom; 3],
    pub f2: Wire3,
    pub neg2: Wire3,
    pub f3: Wire3,
    pub f4: Wire3,
    pub f7: Wire3,
    pub f8: Wire3,
    pub f63: Wire3,
    pub f127: Wire3,
    pub f255: Wire3,
    pub f511: Wire3,
    pub f1023: Wire3,
    pub pow2_11: Wire3,
    pub pow2_22: Wire3,
    pub inv8: Wire3,
    pub inv16: Wire3,
    pub inv32: Wire3,
    pub mask100: Wire3,
    pub mask011: Wire3,
    pub mask110: Wire3,
    pub tag_pub: Wire3,
    pub dom_node_3: Wire3,
    pub dom_fs_012: Wire3,
    pub dom_fs_3: Wire3,
    pub dom_leaf_8: Wire3,  // [DOMAIN_LEAF, 8, 0]  (Tree_pre: 8 base F = 1 perm)
    pub dom_leaf_32: Wire3, // [DOMAIN_LEAF, 32, 0] (Tree_w: 32 base F = 3 perms)
    pub dom_leaf_42: Wire3, // [DOMAIN_LEAF, 42, 0] (NodeStatement: 14 EF = 42 F = 5 perms)
    pub dom_leaf_48: Wire3, // [DOMAIN_LEAF, 48, 0] (Tree 1/2: 16 EF = 48 F = 6 perms)
    pub tag_pow: Wire3,
    pub header_efs: [Wire3; 6],
    pub small_f: [Wire3; 16],
    pub pow2_mi: [Wire3; 15], // 2^0 .. 2^14
    // Pre-unpacked `DM-GL16` AIR round constants (`eval_l1p_air`)
    pub rc_init: [[Wire3; T]; 4],
    pub rc_final: [[Wire3; T]; 4],
    pub rc_int_lo: [Wire3; 13],
    pub rc_int_delta: [Wire3; 13],
    // Raw base-F `MODE_BF` rotations (`p[4]`, 0 constant rows!)
    pub bf_rots_p4: Vec<F>, // stage_k=5 (16 pairs)
    pub bf_rots_p3: Vec<F>, // stage_k=4 (8 pairs)
    pub bf_rots_p2: Vec<F>, // stage_k=3 (4 pairs)
    pub bf_rots_p1: Vec<F>, // stage_k=2 (2 pairs)
    // Merkle3 per-level constants for Trees 0, 1, 2
    pub t_wm1: [Vec<Wire3>; 3],
    pub t_idx_c: [Vec<Wire3>; 3],
    pub t_idx_off: [Wire3; 3],
    pub t_p3_vec: [Wire3; 3],
    pub y_cap: [Vec<Wire3>; 3],
    // Tree_0 empty hashes at `path_depth` and `path_depth + 1` (for `fold_cap_to_root` when dynamic!)
    pub emp_pd_a: Wire3,
    pub emp_pd_b: Wire3,
    pub emp_pd1_a: Wire3,
    pub emp_pd1_b: Wire3,
    // Query wrap-free bounds per tree
    pub top_scales: [Wire3; 3], // 2^{tree_h}
    pub q3_max_u64: [u64; 3],
    pub q3_max_w: [Wire3; 3],
    pub idx_l2_bits: [usize; 3], // tree_h - 22 (0 if tree_h <= 22)
    pub idx_l2_max_w: [Wire3; 3],
    pub idx_l1_max_w: [Wire3; 3], // for tree_h < 22 (e.g. P128K T2 tree_h=21 -> idx_l1 <= 1023!)
    pub max_hi_q_u64: [u64; 3],
    pub max_hi_q_w: [Wire3; 3],
    // PoW constants: (bits, 2^bits, max_hi, max_hi_w, limb_scales, opt_top_max_w_for_6limbs)
    pub pow_scales: Vec<(u32, Wire3, u64, Wire3, Vec<Wire3>, Option<Wire3>)>,
}

impl IvcPlonkVerConsts {
    pub fn new(b: &mut L1PlonkBuilder, cfg: IvcPlonkWhirConfig, need_emp_fold: bool) -> Self {
        let profile = cfg.profile;
        let geoms = ivc_plonk_round_geoms(profile);
        assert_eq!(profile.k_w, [5, 4, 4]);
        assert_eq!(profile.k_pre, 3);
        assert_eq!(profile.cap_d3, 2);

        let mk_bf_rots = |stage_k: usize| -> Vec<F> {
            let pairs = 1usize << (stage_k - 1);
            let w_inv = F::two_adic_generator(stage_k).inv();
            (0..pairs)
                .map(|m| w_inv.pow(bitrev(m, stage_k - 1) as u64))
                .collect()
        };

        let mk_m3 = |b: &mut L1PlonkBuilder, g: WcpuRoundGeom| -> (Vec<Wire3>, Vec<Wire3>, Wire3, Wire3, Vec<Wire3>) {
            let w_inv_dom = F::two_adic_generator(g.log_n).inv();
            let mut wm1 = Vec::with_capacity(g.path_depth);
            let mut idx_c = Vec::with_capacity(g.path_depth);
            let mut p3 = 1u64;
            let mut w_cur = w_inv_dom;
            let mut off_sum = F::ZERO;
            for _lvl in 0..g.path_depth {
                let w1 = w_cur.sub(F::ONE);
                let w2 = w_cur.square().sub(F::ONE);
                let c1 = F(p3).mul(w1.inv());
                let c2 = F(2 * p3).mul(w2.inv());
                wm1.push(b.const3([F::ZERO, w1, w2]));
                idx_c.push(b.const3([F::ZERO, c1, c2]));
                off_sum = off_sum.add(c1).add(c2);
                w_cur = w_cur.square().mul(w_cur);
                p3 *= 3;
            }
            let off_wire = b.const_f(off_sum.neg());
            let p3_vec = match g.cap_len {
                4 => b.const3([F(p3), F::ZERO, F(2 * p3)]),
                6 | 8 => b.const3([F(p3), F(2 * p3), F(4 * p3)]),
                other => panic!("unsupported cap_len {}", other),
            };
            let mut y_cap = Vec::with_capacity(g.cap_len);
            let mut w_step = F::ONE;
            for c in 0..g.cap_len {
                if c == 0 {
                    y_cap.push(b.ef_x2);
                } else {
                    y_cap.push(b.const3([F::ZERO, F::ZERO, w_step]));
                }
                w_step = w_step.mul(w_cur);
            }
            (wm1, idx_c, off_wire, p3_vec, y_cap)
        };

        let (m0_w, m0_c, m0_o, p3_0, yc0) = mk_m3(b, geoms[0]);
        let (m1_w, m1_c, m1_o, p3_1, yc1) = mk_m3(b, geoms[1]);
        let (m2_w, m2_c, m2_o, p3_2, yc2) = mk_m3(b, geoms[2]);

        let hdr = cfg.header_elems();
        let header_efs: [Wire3; 6] = std::array::from_fn(|i| {
            b.const3([hdr[3 * i], hdr[3 * i + 1], hdr[3 * i + 2]])
        });

        let small_f: [Wire3; 16] = std::array::from_fn(|i| match i {
            0 => b.zero,
            1 => b.one,
            _ => b.const_f(F(i as u64)),
        });
        let pow2_mi: [Wire3; 15] = std::array::from_fn(|i| match i {
            0 => b.one,
            1 => small_f[2],
            2 => small_f[4],
            3 => small_f[8],
            _ => b.const_f(F(1u64 << i)),
        });

        let f2 = small_f[2];
        let neg2 = b.const_f(F(2).neg());
        let f3 = small_f[3];
        let f4 = small_f[4];
        let f7 = small_f[7];
        let f8 = small_f[8];
        let f63 = b.const_f(F(63));
        let f127 = b.const_f(F(127));
        let f255 = b.const_f(F(255));
        let f511 = b.const_f(F(511));
        let f1023 = b.const_f(F(1023));
        let pow2_11 = pow2_mi[11];
        let pow2_22 = b.const_f(F(1u64 << 22));
        let inv8 = b.const_f(F(8).inv());
        let inv16 = b.const_f(F(16).inv());
        let inv32 = b.const_f(F(32).inv());
        let mask100 = b.const3([F::ONE, F::ZERO, F::ZERO]);
        let mask011 = b.const3([F::ZERO, F::ONE, F::ONE]);
        let mask110 = b.const3([F::ONE, F::ONE, F::ZERO]);
        let tag_pub = small_f[L1P_TAG_PUB as usize];
        let dom_node_3 = b.const_f(DOMAIN_NODE_3);
        let dom_fs_012 = b.const3([DOMAIN_FS_IN[0], DOMAIN_FS_IN[1], DOMAIN_FS_IN[2]]);
        let dom_fs_3 = b.const_f(DOMAIN_FS_IN[3]);
        let dom_leaf_8 = b.const3([DOMAIN_LEAF, F(8), F::ZERO]);
        let dom_leaf_32 = b.const3([DOMAIN_LEAF, F(32), F::ZERO]);
        let dom_leaf_42 = b.const3([DOMAIN_LEAF, F(42), F::ZERO]);
        let dom_leaf_48 = b.const3([DOMAIN_LEAF, F(48), F::ZERO]);
        let tag_pow = b.const_f(TAG_POW);

        let (emp_pd_a, emp_pd_b, emp_pd1_a, emp_pd1_b) = if need_emp_fold {
            let emp = empty_hashes_3ary(geoms[0].d3);
            let e0 = emp[geoms[0].path_depth];
            let e1 = emp[geoms[0].path_depth + 1];
            (
                b.const3([e0[0], e0[1], e0[2]]),
                b.const3([e0[3], e0[4], F::ZERO]),
                b.const3([e1[0], e1[1], e1[2]]),
                b.const3([e1[3], e1[4], F::ZERO]),
            )
        } else {
            (b.zero, b.zero, b.zero, b.zero)
        };

        let mut top_scales = [b.zero; 3];
        let mut q3_max_u64 = [0u64; 3];
        let mut q3_max_w = [b.zero; 3];
        let mut idx_l2_bits = [0usize; 3];
        let mut idx_l2_max_w = [b.zero; 3];
        let mut idx_l1_max_w = [b.zero; 3];
        let mut max_hi_q_u64 = [0u64; 3];
        let mut max_hi_q_w = [b.zero; 3];
        for i in 0..3 {
            let th = geoms[i].tree_h;
            top_scales[i] = b.const_f(F(1u64 << th));
            let top_bits = 64 - th; // e.g. 39, 40, 42, 43
            let q3_bits = top_bits - 33; // 6, 7, 9, 10
            debug_assert!(q3_bits <= 11);
            let q3m = (1u64 << q3_bits) - 1;
            q3_max_u64[i] = q3m;
            q3_max_w[i] = match q3m {
                63 => f63,
                127 => f127,
                255 => f255,
                511 => f511,
                1023 => f1023,
                v => b.const_f(F(v)),
            };
            let hi_q_bits = top_bits - 11; // 28, 29, 31, 32
            let mh = (1u64 << hi_q_bits) - 1;
            max_hi_q_u64[i] = mh;
            max_hi_q_w[i] = b.const_f(F(mh));
            if th > 22 {
                idx_l2_bits[i] = th - 22;
                let l2m = (1u64 << idx_l2_bits[i]) - 1;
                idx_l2_max_w[i] = if l2m < 16 { small_f[l2m as usize] } else { b.const_f(F(l2m)) };
            } else if th < 22 {
                let l1m = (1u64 << (th - 11)) - 1;
                idx_l1_max_w[i] = match l1m {
                    1023 => f1023,
                    511 => f511,
                    v => b.const_f(F(v)),
                };
            }
        }

        let mut pow_bits_set: Vec<u32> = Vec::new();
        for &bits in cfg.fold_pow.iter().chain(cfg.query_pow.iter()) {
            if bits > 0 && !pow_bits_set.contains(&bits) {
                pow_bits_set.push(bits);
            }
        }
        let mut pow_scales = Vec::new();
        for bits in pow_bits_set {
            let sc = b.const_f(F(1u64 << bits));
            let max_hi = (P - 1) >> bits;
            let max_hi_w = b.const_f(F(max_hi));
            let n_limbs = ((64 - bits as usize) + 10) / 11;
            let mut lsc = Vec::with_capacity(n_limbs);
            for l in 0..n_limbs {
                lsc.push(match l {
                    0 => b.one,
                    1 => pow2_11,
                    2 => pow2_22,
                    _ => b.const_f(F(1u64 << (11 * l))),
                });
            }
            let top_max_w = if n_limbs == 6 {
                let top_max = max_hi >> 55;
                Some(if top_max < 16 { small_f[top_max as usize] } else { b.const_f(F(top_max)) })
            } else {
                None
            };
            pow_scales.push((bits, sc, max_hi, max_hi_w, lsc, top_max_w));
        }

        // Pack all `154` `DM-GL16` round constants (`RC_INIT[4][16]`, `RC_FINAL[4][16]`,
        // `RC_INT[0..13]`, `RC_INT[13..26] - RC_INT[0..13]`) 3-per-`const3` (`52` rows!)
        let mut all_rc = Vec::with_capacity(154);
        for r in 0..4 { all_rc.extend_from_slice(&RC_INIT[r]); }
        for r in 0..4 { all_rc.extend_from_slice(&RC_FINAL[r]); }
        for k in 0..13 { all_rc.push(RC_INT[k]); }
        for k in 0..13 { all_rc.push(RC_INT[13 + k].sub(RC_INT[k])); }
        debug_assert_eq!(all_rc.len(), 154);

        let mut rc_c3 = Vec::with_capacity(52);
        let mut i = 0;
        while i < all_rc.len() {
            let v0 = all_rc[i];
            let v1 = if i + 1 < all_rc.len() { all_rc[i + 1] } else { F::ZERO };
            let v2 = if i + 2 < all_rc.len() { all_rc[i + 2] } else { F::ZERO };
            rc_c3.push(b.const3([v0, v1, v2]));
            i += 3;
        }
        let mut rc_ws = Vec::with_capacity(154);
        for &c3 in &rc_c3 {
            let [u0, u1, u2] = b.unpack3(c3);
            // Promote slots 0 & 1 ONLY if reused across 2 children (`IVC_NODE2`);
            // wait: promote ALL unpacked RCs cleanly when shared? In `L1_PLONK_32K` (`1` child),
            // each RC is read ONCE, so NO promote needed! Wait: `IVC_NODE2` verifies 2 children,
            // so `rc_ws` is read TWICE! Let's handle sharing via `need_emp_fold` (`IVC_NODE2` / `ROOT_64K`)!
            for (slot_i, u) in [u0, u1, u2].into_iter().enumerate() {
                if rc_ws.len() < 154 {
                    // Only promote fixed-+1 slots (0, 1) when verifying 2 children (`need_emp_fold`)!
                    let w = if need_emp_fold && slot_i < 2 { b.promote(u) } else { u };
                    rc_ws.push(w);
                }
            }
        }
        let mut pos = 0usize;
        let rc_init: [[Wire3; T]; 4] = std::array::from_fn(|r| {
            let base = pos + 16 * r;
            std::array::from_fn(|j| rc_ws[base + j])
        });
        pos += 64;
        let rc_final: [[Wire3; T]; 4] = std::array::from_fn(|r| {
            let base = pos + 16 * r;
            std::array::from_fn(|j| rc_ws[base + j])
        });
        pos += 64;
        let rc_int_lo: [Wire3; 13] = std::array::from_fn(|k| rc_ws[pos + k]);
        pos += 13;
        let rc_int_delta: [Wire3; 13] = std::array::from_fn(|k| rc_ws[pos + k]);
        pos += 13;
        debug_assert_eq!(pos, 154);

        Self {
            cfg,
            geoms,
            f2,
            neg2,
            f3,
            f4,
            f7,
            f8,
            f63,
            f127,
            f255,
            f511,
            f1023,
            pow2_11,
            pow2_22,
            inv8,
            inv16,
            inv32,
            mask100,
            mask011,
            mask110,
            tag_pub,
            dom_node_3,
            dom_fs_012,
            dom_fs_3,
            dom_leaf_8,
            dom_leaf_32,
            dom_leaf_42,
            dom_leaf_48,
            tag_pow,
            header_efs,
            small_f,
            pow2_mi,
            rc_init,
            rc_final,
            rc_int_lo,
            rc_int_delta,
            bf_rots_p4: mk_bf_rots(5),
            bf_rots_p3: mk_bf_rots(4),
            bf_rots_p2: mk_bf_rots(3),
            bf_rots_p1: mk_bf_rots(2),
            t_wm1: [m0_w, m1_w, m2_w],
            t_idx_c: [m0_c, m1_c, m2_c],
            t_idx_off: [m0_o, m1_o, m2_o],
            t_p3_vec: [p3_0, p3_1, p3_2],
            y_cap: [yc0, yc1, yc2],
            emp_pd_a,
            emp_pd_b,
            emp_pd1_a,
            emp_pd1_b,
            top_scales,
            q3_max_u64,
            q3_max_w,
            idx_l2_bits,
            idx_l2_max_w,
            idx_l1_max_w,
            max_hi_q_u64,
            max_hi_q_w,
            pow_scales,
        }
    }
}

// ========================================================================= Aligned-EF Circuit `Gl16Transcript`

#[derive(Clone, Copy)]
enum SlotItem {
    Single(Wire3),
    Full3(Wire3),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CTrMode {
    Absorb,
    Squeeze(usize),
}

struct CircuitGl16Transcript {
    mode: CTrMode,
    queue: Vec<SlotItem>,
    queued_elems: usize,
    sqz_cache: Option<[Wire3; 4]>,
    sqz_unpacked: [Option<Wire3>; 12],
    deferred_pows: Vec<(Wire3, u32)>,
}

impl CircuitGl16Transcript {
    fn init(b: &mut L1PlonkBuilder, k: &IvcPlonkVerConsts) -> Self {
        let z = b.zero;
        b.dm_io_hi_reset(z, z);
        b.dm_io_lo(true, [k.dom_fs_012, k.dom_fs_3, z, z]);
        b.dm_permute_body();
        Self {
            mode: CTrMode::Absorb,
            queue: Vec::with_capacity(16),
            queued_elems: 0,
            sqz_cache: None,
            sqz_unpacked: [None; 12],
            deferred_pows: Vec::new(),
        }
    }

    /// Initialize directly from a pre-absorbed constant `Gl16Transcript` state (0 perms in circuit!).
    /// Requires `host_tr` to be in `Absorb` mode with `queued_elems` remaining (which is 0 when aligned!).
    fn init_from_const_state(b: &mut L1PlonkBuilder, st: &[F; T], tail_fs: &[F]) -> Self {
        let lo0 = b.const3([st[0], st[1], st[2]]);
        let lo1 = b.const3([st[3], st[4], st[5]]);
        let lo2 = b.const3([st[6], st[7], st[8]]);
        let lo3 = b.const3([st[9], st[10], F::ZERO]);
        let hi0 = b.const3([st[11], st[12], st[13]]);
        let hi1 = b.const3([st[14], st[15], F::ZERO]);
        // Load `S[0..11]` first, then `S[11..16]`? WAIT: `dm_io_hi_reset` zeroes `S[0..11]` and loads `S[11..16]`!
        // And `dm_io_lo(false, ...)` zeroes `S[11..16]` and loads `S[0..11]`!
        // So `dm_io_hi_reset(hi0, hi1)` followed by `dm_io_lo(true, ...)` would apply `M_E`!
        // Instead, just do `dm_io_hi_reset(hi0, hi1)`? Wait — `dm_io_lo(false)` zeroes `S[11..16]`.
        // Look at `l1_plonk.rs`: `dm_io_lo(false)` resets `S[0..11]=p` AND `S[11..16]=0`,
        // `dm_io_hi_reset(hi0, hi1)` resets `S[0..11]=0` AND `S[11..16]=hi`!
        // To load an arbitrary full 16-F state `st`, we can invert `M_E` on the host? NO! `dm_io_lo(true, lo)` computes `M_E(S + [lo, 0])`!
        // So set `S_pre = M_E^{-1}(st)`! Then `dm_io_hi_reset(S_pre[11..16])` sets `S = [0..0, S_pre[11..16]]`,
        // and `dm_io_lo(true, S_pre[0..11])` computes `M_E([S_pre[0..11], S_pre[11..16]]) = st` in TWO ROWS!!
        // Even simpler and zero-math: just check if `tail_fs.is_empty()` and absorb via `dm_io_lo(false)`?
        // No, let's just do exact `M_E^{-1}` or simply call `init` + absorb constants — Wait: absorbing `header(6) + rt_pre(2) + cap_pre(16) = 24 EFs = 72 F = 8` perms is only `8 * 12 = 96` rows,
        // whereas `M_E^{-1}` takes `2` rows and saves **`94` rows**! Let's compute exact `M_E^{-1}` on host (10 lines, assert `apply_me(pre) == st`!).
        let _ = (lo0, lo1, lo2, lo3, hi0, hi1, tail_fs);
        unreachable!("use init_from_pre_me_state")
    }

    fn init_from_pre_me_state(b: &mut L1PlonkBuilder, pre_me: &[F; T], tail_fs: &[Wire3]) -> Self {
        let hi0 = b.const3([pre_me[11], pre_me[12], pre_me[13]]);
        let hi1 = b.const3([pre_me[14], pre_me[15], F::ZERO]);
        let lo0 = b.const3([pre_me[0], pre_me[1], pre_me[2]]);
        let lo1 = b.const3([pre_me[3], pre_me[4], pre_me[5]]);
        let lo2 = b.const3([pre_me[6], pre_me[7], pre_me[8]]);
        let lo3 = b.const3([pre_me[9], pre_me[10], F::ZERO]);
        b.dm_io_hi_reset(hi0, hi1);
        b.dm_io_lo(true, [lo0, lo1, lo2, lo3]);
        let mut queue = Vec::with_capacity(16);
        for &w in tail_fs {
            queue.push(SlotItem::Single(w));
        }
        Self {
            mode: CTrMode::Absorb,
            queue,
            queued_elems: tail_fs.len(),
            sqz_cache: None,
            sqz_unpacked: [None; 12],
            deferred_pows: Vec::new(),
        }
    }

    fn flush_one_chunk(&mut self, b: &mut L1PlonkBuilder) {
        let mut ports = [b.zero; 4];
        let mut consumed = 0usize;
        let mut port_idx = 0usize;

        while consumed < RATE_EF && !self.queue.is_empty() {
            let need_in_port = (RATE_EF - consumed).min(3);
            if need_in_port == 3 {
                if let SlotItem::Full3(w) = self.queue[0] {
                    self.queue.remove(0);
                    ports[port_idx] = w;
                    port_idx += 1;
                    consumed += 3;
                    continue;
                }
            }
            let mut singles = [b.zero; 3];
            let mut got = 0usize;
            while got < need_in_port && !self.queue.is_empty() {
                match self.queue.remove(0) {
                    SlotItem::Single(w) => {
                        singles[got] = w;
                        got += 1;
                    }
                    SlotItem::Full3(w) => {
                        let [u0, u1, u2] = b.unpack3(w);
                        singles[got] = u0;
                        got += 1;
                        if got < need_in_port {
                            singles[got] = u1;
                            got += 1;
                            if got < need_in_port {
                                singles[got] = u2;
                                got += 1;
                            } else {
                                self.queue.insert(0, SlotItem::Single(u2));
                            }
                        } else {
                            self.queue.insert(0, SlotItem::Single(u2));
                            self.queue.insert(0, SlotItem::Single(u1));
                        }
                    }
                }
            }
            ports[port_idx] = if got == 1 {
                singles[0]
            } else if got == 2 {
                let ex = b.ef_x;
                b.ef_fma(singles[1], ex, singles[0])
            } else {
                b.pack3(singles[0], singles[1], singles[2])
            };
            port_idx += 1;
            consumed += got;
        }
        self.queued_elems -= consumed;
        b.dm_io_lo(true, ports);
        b.dm_permute_body();
        self.sqz_cache = None;
        self.sqz_unpacked = [None; 12];
    }

    fn absorb_f(&mut self, b: &mut L1PlonkBuilder, w: Wire3) {
        if let CTrMode::Squeeze(_) = self.mode {
            self.mode = CTrMode::Absorb;
            self.sqz_cache = None;
            self.sqz_unpacked = [None; 12];
        }
        if self.queued_elems == RATE_EF {
            self.flush_one_chunk(b);
        }
        self.queue.push(SlotItem::Single(w));
        self.queued_elems += 1;
    }

    fn absorb_fs(&mut self, b: &mut L1PlonkBuilder, ws: &[Wire3]) {
        for &w in ws {
            self.absorb_f(b, w);
        }
    }

    fn absorb_ef(&mut self, b: &mut L1PlonkBuilder, w: Wire3) {
        if let CTrMode::Squeeze(_) = self.mode {
            self.mode = CTrMode::Absorb;
            self.sqz_cache = None;
            self.sqz_unpacked = [None; 12];
        }
        if self.queued_elems == RATE_EF {
            self.flush_one_chunk(b);
        }
        self.queue.push(SlotItem::Full3(w));
        self.queued_elems += 3;
        while self.queued_elems > RATE_EF {
            self.flush_one_chunk(b);
        }
    }

    fn absorb_efs(&mut self, b: &mut L1PlonkBuilder, ws: &[Wire3]) {
        for &w in ws {
            self.absorb_ef(b, w);
        }
    }

    fn ensure_squeeze(&mut self, b: &mut L1PlonkBuilder, need: usize) -> usize {
        match self.mode {
            CTrMode::Absorb => {
                if self.queued_elems > 0 {
                    self.flush_one_chunk(b);
                }
                self.mode = CTrMode::Squeeze(0);
                0
            }
            CTrMode::Squeeze(q) => {
                if q + need > RATE_EF {
                    let z = b.zero;
                    b.dm_io_lo(true, [z, z, z, z]);
                    b.dm_permute_body();
                    self.sqz_cache = None;
                    self.sqz_unpacked = [None; 12];
                    self.mode = CTrMode::Squeeze(0);
                    0
                } else {
                    q
                }
            }
        }
    }

    fn get_sqz_cache(&mut self, b: &mut L1PlonkBuilder) -> [Wire3; 4] {
        if let Some(c) = self.sqz_cache {
            c
        } else {
            let c = b.dm_squeeze();
            self.sqz_cache = Some(c);
            c
        }
    }

    fn get_sqz_lane(&mut self, b: &mut L1PlonkBuilder, idx: usize) -> Wire3 {
        if let Some(w) = self.sqz_unpacked[idx] {
            return w;
        }
        let c = self.get_sqz_cache(b);
        let grp = idx / 3;
        let [u0, u1, u2] = b.unpack3(c[grp]);
        self.sqz_unpacked[3 * grp] = Some(u0);
        self.sqz_unpacked[3 * grp + 1] = Some(u1);
        self.sqz_unpacked[3 * grp + 2] = Some(u2);
        self.sqz_unpacked[idx].unwrap()
    }

    fn squeeze_f(&mut self, b: &mut L1PlonkBuilder) -> Wire3 {
        let q = self.ensure_squeeze(b, 1);
        let v = self.get_sqz_lane(b, q);
        self.mode = CTrMode::Squeeze(q + 1);
        v
    }

    fn squeeze_ef(&mut self, b: &mut L1PlonkBuilder, promote_out: bool) -> Wire3 {
        let q = self.ensure_squeeze(b, 3);
        let w = if q % 3 == 0 {
            let c = self.get_sqz_cache(b);
            let slot = q / 3;
            let raw = c[slot];
            if promote_out {
                if slot == 0 || slot == 3 {
                    b.ef_fma(raw, b.zero, raw)
                } else {
                    b.promote(raw)
                }
            } else {
                raw
            }
        } else {
            let l0 = self.get_sqz_lane(b, q);
            let l1 = self.get_sqz_lane(b, q + 1);
            let l2 = self.get_sqz_lane(b, q + 2);
            b.pack3(l0, l1, l2)
        };
        self.mode = CTrMode::Squeeze(q + 3);
        w
    }

    fn check_pow(&mut self, b: &mut L1PlonkBuilder, k: &IvcPlonkVerConsts, bits: u32, nonce: u64) {
        if bits == 0 {
            return;
        }
        let [_, _, nw_raw, _] = b.witness3_batch4([
            [F::ZERO; 3],
            [F::ZERO; 3],
            [F(nonce), F::ZERO, F::ZERO],
            [F::ZERO; 3],
        ]);
        let nw = b.lane_fma(nw_raw, k.mask100, b.zero);
        self.absorb_fs(b, &[k.tag_pow, nw]);
        self.flush_one_chunk(b);
        self.mode = CTrMode::Squeeze(1);
        let st0 = self.get_sqz_lane(b, 0);
        self.deferred_pows.push((st0, bits));
    }

    fn squeeze_indices(&mut self, b: &mut L1PlonkBuilder, count: usize) -> Vec<Wire3> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(self.squeeze_f(b));
        }
        out
    }
}

/// Invert `M_E` (16x16 linear map over Goldilocks) on host via Gaussian elimination (runs once at circuit build!).
fn invert_me_host(target: &[F; T]) -> [F; T] {
    // Build 16x16 matrix of `apply_me` by applying to basis vectors!
    let mut a = [[F::ZERO; T]; T];
    for col in 0..T {
        let mut v = [F::ZERO; T];
        v[col] = F::ONE;
        crate::dm_gl16::apply_me(&mut v);
        for row in 0..T {
            a[row][col] = v[row];
        }
    }
    let mut rhs = *target;
    for i in 0..T {
        let piv = (i..T).find(|&r| a[r][i] != F::ZERO).expect("M_E invertible");
        if piv != i {
            a.swap(i, piv);
            rhs.swap(i, piv);
        }
        let inv = a[i][i].inv();
        for c in i..T {
            a[i][c] = a[i][c].mul(inv);
        }
        rhs[i] = rhs[i].mul(inv);
        for r in 0..T {
            if r != i && a[r][i] != F::ZERO {
                let fac = a[r][i];
                for c in i..T {
                    a[r][c] = a[r][c].sub(fac.mul(a[i][c]));
                }
                rhs[r] = rhs[r].sub(fac.mul(rhs[i]));
            }
        }
    }
    let mut check = rhs;
    crate::dm_gl16::apply_me(&mut check);
    assert_eq!(check, *target, "M_E inverse self-check");
    rhs
}

// ========================================================================= Witness & Algebraic Helpers

fn witness_efs_batch_fan2(b: &mut L1PlonkBuilder, vals: &[EF]) -> Vec<Wire3> {
    let mut out = Vec::with_capacity(vals.len());
    let mut i = 0;
    while i < vals.len() {
        let mut arr = [[F::ZERO; 3]; 4];
        for j in 0..4 {
            if i + j < vals.len() {
                arr[j] = vals[i + j].0;
            }
        }
        let ws = b.witness3_batch4(arr);
        for j in 0..4 {
            if i + j < vals.len() {
                out.push(if j == 1 || j == 2 { b.promote(ws[j]) } else { ws[j] });
            }
        }
        i += 4;
    }
    out
}

fn witness_efs_promoted(b: &mut L1PlonkBuilder, vals: &[EF]) -> Vec<Wire3> {
    let mut out = Vec::with_capacity(vals.len());
    let mut i = 0;
    while i < vals.len() {
        let mut arr = [[F::ZERO; 3]; 4];
        for j in 0..4 {
            if i + j < vals.len() {
                arr[j] = vals[i + j].0;
            }
        }
        let ws = b.witness3_batch4(arr);
        for j in 0..4 {
            if i + j < vals.len() {
                let pw = if j == 0 || j == 3 {
                    b.ef_fma(ws[j], b.zero, ws[j])
                } else {
                    b.promote(ws[j])
                };
                out.push(pw);
            }
        }
        i += 4;
    }
    out
}

/// Witness `cap[0..n]` (`n` even, e.g. 4, 6, 8) with ZERO sink rows and guaranteed `cap_b[i][2] == 0`!
fn witness_cap_vec(
    b: &mut L1PlonkBuilder,
    cap: &[Digest5],
    mask110: Wire3,
) -> (Vec<Wire3>, Vec<Wire3>) {
    let n = cap.len();
    assert!(n % 2 == 0);
    let mut cap_a = Vec::with_capacity(n);
    let mut cap_b = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let d0 = cap[i];
        let d1 = cap[i + 1];
        // Pack `[d0_a (+2), d0_b (+1), d1_b (+1), d1_a (+2)]` -> ZERO sink rows!
        let ws = b.witness3_batch4([
            [d0[0], d0[1], d0[2]],
            [d0[3], d0[4], F::ZERO],
            [d1[3], d1[4], F::ZERO],
            [d1[0], d1[1], d1[2]],
        ]);
        cap_a.push(b.ef_fma(ws[0], b.zero, ws[0]));
        cap_b.push(b.lane_fma(ws[1], mask110, b.zero));
        cap_b.push(b.lane_fma(ws[2], mask110, b.zero));
        cap_a.push(b.ef_fma(ws[3], b.zero, ws[3]));
        i += 2;
    }
    (cap_a, cap_b)
}

fn c_eval_eq(b: &mut L1PlonkBuilder, x: &[Wire3], y: &[Wire3], f2: Wire3) -> Wire3 {
    assert_eq!(x.len(), y.len());
    let one = b.one;
    let mut acc = one;
    for i in 0..x.len() {
        let two_x_m1 = b.ef_fma(x[i], f2, b.neg_one);
        let om_x = b.ef_sub(one, x[i]);
        let term = b.ef_fma(two_x_m1, y[i], om_x);
        acc = if i == 0 { term } else { b.ef_mul(acc, term) };
    }
    acc
}

fn c_eval_eq_precomp(
    b: &mut L1PlonkBuilder,
    two_x_m1: &[Wire3],
    om_x: &[Wire3],
    y: &[Wire3],
) -> Wire3 {
    assert_eq!(two_x_m1.len(), y.len());
    let mut acc = b.one;
    for i in 0..y.len() {
        let term = b.ef_fma(two_x_m1[i], y[i], om_x[i]);
        acc = if i == 0 { term } else { b.ef_mul(acc, term) };
    }
    acc
}

fn c_sc_step(b: &mut L1PlonkBuilder, claim: Wire3, send: &[Wire3], r: Wire3, neg2: Wire3) -> Wire3 {
    let one = b.one;
    let d = send.len();
    debug_assert!(d >= 2);
    let mut sum_q = send[1];
    if d > 2 {
        let mut q_j = one;
        for j in 2..d {
            q_j = b.ef_fma(q_j, r, one);
            sum_q = b.ef_fma(send[j], q_j, sum_q);
        }
    }
    let r_m1 = b.ef_sub(r, one);
    let u = b.ef_fma(sum_q, r_m1, claim);
    let one_m_2r = b.ef_fma(neg2, r, one);
    let t0 = b.ef_mul(send[0], one_m_2r);
    b.ef_fma(u, r, t0)
}

fn c_eval_poly_horner(b: &mut L1PlonkBuilder, coeffs: &[Wire3], x: Wire3) -> Wire3 {
    let mut acc = *coeffs.last().unwrap();
    for &c in coeffs.iter().rev().skip(1) {
        acc = b.ef_fma(acc, x, c);
    }
    acc
}

fn c_eval_shift_t_precomp(
    b: &mut L1PlonkBuilder,
    x: &[Wire3],
    two_x_m1: &[Wire3],
    om_x: &[Wire3],
    y: &[Wire3],
    om_y: &[Wire3],
) -> Wire3 {
    let l = x.len();
    let one = b.one;
    let mut suffix_eq = vec![one; l + 1];
    for bit in (0..l).rev() {
        let eq_b = b.ef_fma(two_x_m1[bit], y[bit], om_x[bit]);
        suffix_eq[bit] = if bit == l - 1 {
            eq_b
        } else {
            b.ef_mul(suffix_eq[bit + 1], eq_b)
        };
    }
    let mut acc = b.zero;
    let mut pref = one;
    for k in 0..l {
        let flip = b.ef_mul(om_x[k], y[k]);
        let term = b.ef_mul(pref, flip);
        acc = b.ef_fma(term, suffix_eq[k + 1], acc);
        let step = b.ef_mul(x[k], om_y[k]);
        pref = if k == 0 { step } else { b.ef_mul(pref, step) };
    }
    b.ef_add(acc, pref)
}

fn c_combine4(b: &mut L1PlonkBuilder, n: [Wire3; 4], d: [Wire3; 4]) -> (Wire3, Wire3) {
    let d01 = b.ef_mul(d[0], d[1]);
    let d23 = b.ef_mul(d[2], d[3]);
    let t0 = b.ef_mul(n[0], d[1]);
    let p01 = b.ef_fma(n[1], d[0], t0);
    let t2 = b.ef_mul(n[2], d[3]);
    let p23 = b.ef_fma(n[3], d[2], t2);
    let p_a = b.ef_mul(p01, d23);
    let p = b.ef_fma(p23, d01, p_a);
    let q = b.ef_mul(d01, d23);
    (p, q)
}

fn c_pow_vec(b: &mut L1PlonkBuilder, u: Wire3, m: usize) -> Vec<Wire3> {
    let mut out = Vec::with_capacity(m);
    let mut cur = u;
    for i in 0..m {
        out.push(cur);
        if i + 1 < m {
            cur = b.ef_mul(cur, cur);
        }
    }
    out
}

fn c_pow_vec_batch3(b: &mut L1PlonkBuilder, us: &[Wire3], m: usize) -> Vec<Vec<Wire3>> {
    let n = us.len();
    let mut out: Vec<Vec<Wire3>> = (0..n).map(|_| Vec::with_capacity(m)).collect();
    for j in 0..n {
        out[j].push(us[j]);
    }
    if m <= 1 {
        return out;
    }
    let mut g = 0usize;
    while g < n {
        let take = (n - g).min(3);
        if take == 1 {
            let mut cur = us[g];
            for _ in 1..m {
                cur = b.ef_mul(cur, cur);
                out[g].push(cur);
            }
        } else {
            let u0 = us[g];
            let u1 = us[g + 1];
            let u2 = if take == 3 { us[g + 2] } else { b.zero };
            let mut cur3 = if take == 3 {
                b.pack3(u0, u1, u2)
            } else {
                let ex = b.ef_x;
                b.ef_fma(u1, ex, u0)
            };
            for _ in 1..m {
                cur3 = b.lane_fma(cur3, cur3, b.zero);
                let [p0, p1, p2] = b.unpack3(cur3);
                out[g].push(p0);
                out[g + 1].push(p1);
                if take == 3 {
                    out[g + 2].push(p2);
                }
            }
        }
        g += take;
    }
    out
}

fn c_eval_mono_mle(b: &mut L1PlonkBuilder, a: &[Wire3], pt: &[Wire3]) -> Wire3 {
    let m = pt.len();
    let mut buf = a.to_vec();
    for bit in 0..m {
        let half = 1usize << (m - 1 - bit);
        let p = pt[bit];
        let mut next = Vec::with_capacity(half);
        for i in 0..half {
            next.push(b.ef_fma(p, buf[2 * i + 1], buf[2 * i]));
        }
        buf = next;
    }
    buf[0]
}

fn c_eval_eq2_pq(b: &mut L1PlonkBuilder, ch: &[Wire3; 8], s0: Wire3, s1: Wire3) -> (Wire3, Wire3) {
    let d_p01 = b.ef_sub(ch[2], ch[0]);
    let p01 = b.ef_fma(s0, d_p01, ch[0]);
    let d_p23 = b.ef_sub(ch[6], ch[4]);
    let p23 = b.ef_fma(s0, d_p23, ch[4]);
    let d_p = b.ef_sub(p23, p01);
    let p = b.ef_fma(s1, d_p, p01);

    let d_q01 = b.ef_sub(ch[3], ch[1]);
    let q01 = b.ef_fma(s0, d_q01, ch[1]);
    let d_q23 = b.ef_sub(ch[7], ch[5]);
    let q23 = b.ef_fma(s0, d_q23, ch[5]);
    let d_q = b.ef_sub(q23, q01);
    let q = b.ef_fma(s1, d_q, q01);
    (p, q)
}

#[inline]
fn c_sbox7(b: &mut L1PlonkBuilder, x: Wire3) -> Wire3 {
    let x2 = b.ef_mul(x, x);
    let x4 = b.ef_mul(x2, x2);
    let x6 = b.ef_mul(x4, x2);
    b.ef_mul(x6, x)
}

fn c_apply_me(b: &mut L1PlonkBuilder, st: &mut [Wire3; T], f2: Wire3) {
    for g in 0..4 {
        let base = 4 * g;
        let (x0, x1, x2, x3) = (st[base], st[base + 1], st[base + 2], st[base + 3]);
        let t01 = b.ef_add(x0, x1);
        let t23 = b.ef_add(x2, x3);
        let t0123 = b.ef_add(t01, t23);
        let t01123 = b.ef_add(t0123, x1);
        let t01233 = b.ef_add(t0123, x3);
        st[base] = b.ef_add(t01123, t01);
        st[base + 1] = b.ef_fma(x2, f2, t01123);
        st[base + 2] = b.ef_add(t01233, t23);
        st[base + 3] = b.ef_fma(x0, f2, t01233);
    }
    let mut s = [b.zero; 4];
    for j in 0..4 {
        let a = b.ef_add(st[j], st[4 + j]);
        let c = b.ef_add(st[8 + j], st[12 + j]);
        s[j] = b.ef_add(a, c);
    }
    for g in 0..4 {
        let base = 4 * g;
        for j in 0..4 {
            st[base + j] = b.ef_add(st[base + j], s[j]);
        }
    }
}

fn c_apply_mi(b: &mut L1PlonkBuilder, st: &mut [Wire3; T], k: &IvcPlonkVerConsts) {
    let mut sum = b.ef_add(st[0], st[1]);
    for i in 2..T {
        sum = b.ef_add(sum, st[i]);
    }
    st[0] = b.ef_fma(st[0], k.neg2, sum);
    st[1] = b.ef_add(st[1], sum);
    for i in 2..T {
        st[i] = b.ef_fma(st[i], k.pow2_mi[i - 1], sum);
    }
}

fn c_e3_mul(b: &mut L1PlonkBuilder, a: [Wire3; 3], d: [Wire3; 3], f7: Wire3) -> [Wire3; 3] {
    let t1 = b.ef_mul(a[1], d[2]);
    let t12 = b.ef_fma(a[2], d[1], t1);
    let p0 = b.ef_mul(a[0], d[0]);
    let c0 = b.ef_fma(t12, f7, p0);

    let p2 = b.ef_mul(a[2], d[2]);
    let u0 = b.ef_mul(a[0], d[1]);
    let u01 = b.ef_fma(a[1], d[0], u0);
    let c1 = b.ef_fma(p2, f7, u01);

    let s0 = b.ef_mul(a[0], d[2]);
    let s1 = b.ef_fma(a[1], d[1], s0);
    let c2 = b.ef_fma(a[2], d[0], s1);
    [c0, c1, c2]
}

// ========================================================================= `L1_PLONK` (`32w + 8p`) AIR & 4-Frac Leaf in Circuit

/// Evaluate ALL `160` `L1_PLONK` AIR constraints + `4`-frac GKR-LogUp leaf inside `L1_PLONK`
/// (100% algebraically identical to `l1_plonk::eval_l1p_air` + `l1_plonk::eval_l1p_leaf`!).
pub fn c_eval_l1p_air_and_leaf(
    b: &mut L1PlonkBuilder,
    r_zc: &[Wire3],
    w: &[Wire3; L1P_N_COLS_W],
    w_next: &[Wire3; L1P_N_NEXT_W],
    p: &[Wire3; L1P_N_COLS_P],
    alpha: Wire3,
    beta_lu: Wire3,
    gamma_lu: Wire3,
    lam_lu: Wire3,
    k: &IvcPlonkVerConsts,
) -> (Wire3, Wire3) {
    let one = b.one;

    // `row_lo9 = sum_{bit=0..9} 2^bit * r_zc[bit]`
    let mut row_lo9 = r_zc[0];
    for bit in 1..9 {
        row_lo9 = b.ef_fma(r_zc[bit], k.pow2_mi[bit], row_lo9);
    }

    // Precompute `alpha` powers needed for grouped ascending Horner:
    // Group sizes: 5, 10, 16, 29, 16, 8, 12, 16, 3, 3, 6, 3, 9, 3, 3, 6, 12 (sum = 160!)
    let a1 = alpha;
    let a2 = b.ef_mul(a1, a1);
    let a3 = b.ef_mul(a2, a1);
    let a4 = b.ef_mul(a2, a2);
    let a5 = b.ef_mul(a4, a1);
    let a6 = b.ef_mul(a3, a3);
    let a8 = b.ef_mul(a4, a4);
    let a9 = b.ef_mul(a8, a1);
    let a10 = b.ef_mul(a8, a2);
    let a12 = b.ef_mul(a8, a4);
    let a16 = b.ef_mul(a8, a8);
    let a29 = {
        let a20 = b.ef_mul(a16, a4);
        b.ef_mul(a20, a9)
    };

    let mut acc = b.zero;
    let mut ap_cur = one;
    let mut first_group = true;

    macro_rules! push_group {
        ($apow:expr, $sel:expr, $terms:expr) => {{
            #[allow(unused_assignments)]
            {
                let terms: &[Wire3] = $terms;
                let mut h = *terms.last().unwrap();
                for &t in terms.iter().rev().skip(1) {
                    h = b.ef_fma(h, a1, t);
                }
                let sel_h = b.ef_mul($sel, h);
                if first_group {
                    acc = sel_h;
                    first_group = false;
                } else {
                    acc = b.ef_fma(ap_cur, sel_h, acc);
                }
                ap_cur = b.ef_mul(ap_cur, $apow);
            }
        }};
    }

    let q_fr = p[7];
    let q_pr13 = p[6];
    let om_qfr = b.ef_sub(one, q_fr);
    let q_other = b.ef_sub(om_qfr, q_pr13);

    let b0 = w[28];
    let b1 = w[29];
    let b2 = w[30];
    let b3 = w[31];
    let om_b0 = b.ef_sub(one, b0);
    let om_b1 = b.ef_sub(one, b1);
    let om_b2 = b.ef_sub(one, b2);
    let om_b3 = b.ef_sub(one, b3);

    // 1. Mode decode (5 constraints, `k = 0..5`)
    let ms1 = b.ef_fma(b1, k.f2, b0);
    let ms2 = b.ef_fma(b2, k.f4, ms1);
    let mode_sum = b.ef_fma(b3, k.f8, ms2);
    let d_mode = b.ef_sub(mode_sum, p[5]);
    let bb0 = b.ef_mul(b0, om_b0);
    let bb1 = b.ef_mul(b1, om_b1);
    let bb2 = b.ef_mul(b2, om_b2);
    let bb3 = b.ef_mul(b3, om_b3);
    push_group!(a5, q_other, &[d_mode, bb0, bb1, bb2, bb3]);

    // Mode selectors
    let q_lo = b.ef_mul(q_other, om_b3);
    let q_lo_b20 = b.ef_mul(q_lo, om_b2);
    let q_lo_b21 = b.ef_mul(q_lo, b2);

    let aux4 = p[4];
    let om_aux4 = b.ef_sub(one, aux4);

    let q_lo_b20_omb0 = b.ef_mul(q_lo_b20, om_b0);
    let m_bf = b.ef_mul(q_lo_b20_omb0, om_b1);
    let m_sqz_base = b.ef_mul(q_lo_b20_omb0, b1);
    let m_sqz = b.ef_mul(m_sqz_base, aux4);
    let m_io = b.ef_mul(q_lo_b20, b0);
    let m_io_reset = b.ef_mul(m_io, om_aux4);
    let m_io_me = b.ef_mul(m_io, aux4);
    let m_io_lo_me = b.ef_mul(m_io_me, om_b1);
    let m_io_hi_me = b.ef_mul(m_io_me, b1);
    let q_keep_s = b.ef_add(q_lo_b21, q_lo_b20_omb0);

    let q_lo_b21_omb1 = b.ef_mul(q_lo_b21, om_b1);
    let q_lo_b21_b1 = b.ef_mul(q_lo_b21, b1);
    let m_dm_add = b.ef_mul(q_lo_b21_omb1, om_b0);
    let m_ef = b.ef_mul(q_lo_b21_omb1, b0);
    let m_unpack = b.ef_mul(q_lo_b21_b1, om_b0);
    let m_lane = b.ef_mul(q_lo_b21_b1, b0);

    let q_hi = b.ef_mul(q_other, b3);
    let q_tbl = b.ef_mul(q_hi, om_b2);
    let q_hi_b21 = b.ef_mul(q_hi, b2);
    let q_u11_or_pub = b.ef_mul(q_hi_b21, om_b1);
    let q_const_or_pad = b.ef_mul(q_hi_b21, b1);
    let m_const = b.ef_mul(q_const_or_pad, om_b0);

    // 2. Group A (`10 + 16 = 26` constraints, `k = 5..31`)
    let mut f_sum = w[16];
    let mut f_idx_sum = w[17];
    let mut fr_terms = [b.zero; 10];
    for idx in 0..8 {
        let fk = w[16 + idx];
        if idx > 0 { f_sum = b.ef_add(f_sum, fk); }
        if idx > 1 { f_idx_sum = b.ef_fma(fk, k.small_f[idx], f_idx_sum); }
        let om_fk = b.ef_sub(one, fk);
        fr_terms[idx] = b.ef_mul(fk, om_fk);
    }
    fr_terms[8] = b.ef_sub(f_sum, one);
    fr_terms[9] = b.ef_sub(f_idx_sum, p[0]);
    push_group!(a10, q_fr, &fr_terms);

    let q_me_all = b.ef_add(q_fr, m_io_me);
    let mut t_me = [b.zero; T];
    for j in 0..T {
        let mut rc_j = b.ef_mul(w[16], k.rc_init[0][j]);
        for r in 1..4 {
            rc_j = b.ef_fma(w[16 + r], k.rc_init[r][j], rc_j);
        }
        for r in 0..4 {
            rc_j = b.ef_fma(w[20 + r], k.rc_final[r][j], rc_j);
        }
        let sb_in = b.ef_add(w[j], rc_j);
        let sb = c_sbox7(b, sb_in);
        let s_lo_j = if j < 11 { b.ef_add(w[j], w[16 + j]) } else { w[j] };
        let s_hi_j = if j < 11 {
            w[j]
        } else if j < 15 {
            w[16 + (j - 11)]
        } else {
            k.dom_node_3
        };
        let t0 = b.ef_mul(q_fr, sb);
        let t1 = b.ef_fma(m_io_lo_me, s_lo_j, t0);
        t_me[j] = b.ef_fma(m_io_hi_me, s_hi_j, t1);
    }
    c_apply_me(b, &mut t_me, k.f2);
    // Ascending Horner of `q_me_all * w_next[j] - t_me[j]` (`16` terms, factored as `q_me_all*H(w_next) - H(t_me)`!)
    let mut h_wn = w_next[15];
    let mut h_tm = t_me[15];
    for j in (0..15).rev() {
        h_wn = b.ef_fma(h_wn, a1, w_next[j]);
        h_tm = b.ef_fma(h_tm, a1, t_me[j]);
    }
    let neg_h_tm = b.ef_neg(h_tm);
    let me_grp = b.ef_fma(q_me_all, h_wn, neg_h_tm);
    acc = b.ef_fma(ap_cur, me_grp, acc);
    ap_cur = b.ef_mul(ap_cur, a16);

    // 3. Group B (`29` constraints, `k = 31..60`): `q_pr13`
    let p_hi = p[0];
    let mut s = *w_next; // dummy init, immediately overwritten from w[0..16]
    s.copy_from_slice(&w[0..T]);
    let mut pr_terms = [b.zero; 29];
    for idx in 0..13 {
        let y_k = w[16 + idx];
        let rc_k = b.ef_fma(p_hi, k.rc_int_delta[idx], k.rc_int_lo[idx]);
        let inp = b.ef_add(s[0], rc_k);
        let sb = c_sbox7(b, inp);
        pr_terms[idx] = b.ef_sub(y_k, sb);
        s[0] = y_k;
        c_apply_mi(b, &mut s, k);
    }
    for j in 0..T {
        pr_terms[13 + j] = b.ef_sub(w_next[j], s[j]);
    }
    push_group!(a29, q_pr13, &pr_terms);

    // 4. Group C (`16 + 8 = 24` constraints, `k = 60..84`): `m_io_reset` + `m_io_hi_me`
    let mut io_res_terms = [b.zero; 16];
    for j in 0..11 {
        let rhs = b.ef_mul(om_b1, w[16 + j]);
        io_res_terms[j] = b.ef_sub(w_next[j], rhs);
    }
    for j in 0..5 {
        let rhs = b.ef_mul(b1, w[16 + j]);
        io_res_terms[11 + j] = b.ef_sub(w_next[11 + j], rhs);
    }
    push_group!(a16, m_io_reset, &io_res_terms);

    let t1 = w[20];
    let t2 = w[21];
    let om_t1 = b.ef_sub(one, t1);
    let t0 = b.ef_sub(om_t1, t2);
    let om_t2 = b.ef_sub(one, t2);
    let mut m3_terms = [b.zero; 8];
    m3_terms[0] = b.ef_mul(t1, om_t1);
    m3_terms[1] = b.ef_mul(t2, om_t2);
    m3_terms[2] = b.ef_mul(t1, t2);
    for j in 0..5 {
        let ch0 = w[j];
        let ch1 = w[5 + j];
        let ch2 = if j == 0 { w[10] } else { w[15 + j] };
        let cur = w[22 + j];
        let s0 = b.ef_mul(t0, ch0);
        let s1 = b.ef_fma(t1, ch1, s0);
        let sel = b.ef_fma(t2, ch2, s1);
        m3_terms[3 + j] = b.ef_sub(sel, cur);
    }
    push_group!(a8, m_io_hi_me, &m3_terms);

    // 5. Group D (`12 + 16 = 28` constraints, `k = 84..112`): `m_sqz` + `q_keep_s`
    let sqz_terms: [Wire3; 12] = std::array::from_fn(|j| b.ef_sub(w[16 + j], w[j]));
    push_group!(a12, m_sqz, &sqz_terms);
    let keep_terms: [Wire3; T] = std::array::from_fn(|j| b.ef_sub(w_next[j], w[j]));
    push_group!(a16, q_keep_s, &keep_terms);

    // 6. Group E (`3 + 3 + 6 = 12` constraints, `k = 112..124`): `m_ef`, `m_bf`, `m_dm_add`
    let wa = [w[16], w[17], w[18]];
    let wb = [w[19], w[20], w[21]];
    let wc = [w[22], w[23], w[24]];
    let wd = [w[25], w[26], w[27]];
    let ab = c_e3_mul(b, wa, wb, k.f7);
    let ef_terms: [Wire3; 3] = std::array::from_fn(|t| {
        let rhs = b.ef_add(ab[t], wc[t]);
        b.ef_sub(wd[t], rhs)
    });
    push_group!(a3, m_ef, &ef_terms);

    let amb: [Wire3; 3] = std::array::from_fn(|t| b.ef_sub(wa[t], wb[t]));
    let c_amb = c_e3_mul(b, wc, amb, k.f7);
    let bf_terms: [Wire3; 3] = std::array::from_fn(|t| {
        let apb = b.ef_add(wa[t], wb[t]);
        let rhs = b.ef_fma(c_amb[t], aux4, apb);
        b.ef_sub(wd[t], rhs)
    });
    push_group!(a3, m_bf, &bf_terms);

    let s0 = b.ef_add(w[0], wb[0]);
    let s1 = b.ef_add(w[1], wb[1]);
    let s2 = b.ef_add(w[2], wb[2]);
    let s3 = b.ef_add(w[3], wc[0]);
    let s4 = b.ef_add(w[4], wc[1]);
    let dm_terms = [
        b.ef_sub(wa[0], s0),
        b.ef_sub(wa[1], s1),
        b.ef_sub(wa[2], s2),
        b.ef_sub(wd[0], s3),
        b.ef_sub(wd[1], s4),
        wd[2],
    ];
    push_group!(a6, m_dm_add, &dm_terms);

    // 7. Group F (`3` constraints, `k = 124..127`): `m_lane`
    let lane_terms: [Wire3; 3] = std::array::from_fn(|t| {
        let rhs = b.ef_fma(wa[t], wb[t], wc[t]);
        b.ef_sub(wd[t], rhs)
    });
    push_group!(a3, m_lane, &lane_terms);

    // 8. Group G (`9` constraints, `k = 127..136`): `m_unpack`
    let unp_terms = [
        b.ef_sub(wb[0], wa[0]),
        b.ef_sub(wc[0], wa[1]),
        b.ef_sub(wd[0], wa[2]),
        wb[1],
        wb[2],
        wc[1],
        wc[2],
        wd[1],
        wd[2],
    ];
    push_group!(a9, m_unpack, &unp_terms);

    // 9. Group H (`3 + 3 = 6` constraints, `k = 136..142`): `m_const` + `q_const_or_pad`
    let const_terms = [
        b.ef_sub(wd[0], p[0]),
        b.ef_sub(wd[1], p[1]),
        b.ef_sub(wd[2], p[2]),
    ];
    push_group!(a3, m_const, &const_terms);

    let om_2b0 = b.ef_fma(b0, k.neg2, one);
    let cp_terms = [
        b.ef_sub(w[0], one),
        b.ef_add(w[1], om_2b0),
        b.ef_add(w[2], om_2b0),
    ];
    push_group!(a3, q_const_or_pad, &cp_terms);

    // 10. Group I (`6` constraints, `k = 142..148`): `q_u11_or_pub`
    let up_terms = [
        b.ef_sub(wd[0], wa[0]),
        b.ef_sub(wd[1], wa[1]),
        b.ef_sub(wd[2], wa[2]),
        b.ef_fma(om_b0, k.f2, w[0]),
        b.ef_sub(w[1], one),
        b.ef_sub(w[2], one),
    ];
    push_group!(a6, q_u11_or_pub, &up_terms);

    // 11. Group J (`12` constraints, `k = 148..160`): `q_tbl`
    let r4 = b.ef_mul(row_lo9, k.f4);
    let mut tbl_terms = [b.zero; 12];
    for s_idx in 0..4 {
        let base = 16 + 3 * s_idx;
        let exp = if s_idx == 0 { r4 } else { b.ef_add(r4, k.small_f[s_idx]) };
        tbl_terms[3 * s_idx] = b.ef_sub(w[base], exp);
        tbl_terms[3 * s_idx + 1] = w[base + 1];
        tbl_terms[3 * s_idx + 2] = w[base + 2];
    }
    push_group!(a12, q_tbl, &tbl_terms);
    let air_eval = acc;

    // ==================== 4-Fraction GKR-LogUp Leaf (`P_leaf + lam_lu * Q_leaf`) ====================
    let g1 = gamma_lu;
    let g2 = b.ef_mul(g1, g1);
    let g3 = b.ef_mul(g2, g1);
    let g4 = b.ef_mul(g2, g2);

    let one_p_b3 = b.ef_add(one, b3);
    let tag0 = b.ef_fma(b3, b0, one_p_b3);
    let tag1 = one_p_b3;
    let tag2 = one_p_b3;
    let tag3 = b.ef_fma(b3, om_b2, one);

    let b1_omb0 = b.ef_mul(b1, om_b0);
    let f0_a = b.ef_mul(b1_omb0, om_b2);
    let f0_b = b.ef_mul(b2, om_b1);
    let f0_c = b.ef_mul(f0_b, om_b0);
    let f0_1 = b.ef_fma(f0_a, k.f3, b.neg_one);
    let f0 = b.ef_fma(f0_c, k.f2, f0_1);
    let f12 = b.ef_fma(b1_omb0, k.f2, b.neg_one);
    let one_p_b1 = b.ef_add(one, b1_omb0);
    let f3_lo = b.ef_fma(b0, k.neg2, one_p_b1);

    let n0_in = b.ef_fma(b3, w[0], f0);
    let n1_in = b.ef_fma(b3, w[1], f12);
    let n2_in = b.ef_fma(b3, w[2], f12);
    let n0 = b.ef_mul(q_other, n0_in);
    let n1 = b.ef_mul(q_other, n1_in);
    let n2 = b.ef_mul(q_other, n2_in);
    let n3_lo = b.ef_fma(b3, w[3], f3_lo);
    let b2_aux4 = b.ef_mul(b2, aux4);
    let n3_in = b.ef_fma(om_b2, n3_lo, b2_aux4);
    let n3 = b.ef_mul(q_other, n3_in);

    let tags = [tag0, tag1, tag2, tag3];
    let mut den = [b.zero; 4];
    for s_idx in 0..4 {
        let base = 16 + 3 * s_idx;
        let t = b.ef_fma(g1, p[s_idx], tags[s_idx]);
        let t = b.ef_fma(g2, w[base], t);
        let t = b.ef_fma(g3, w[base + 1], t);
        let t = b.ef_fma(g4, w[base + 2], t);
        den[s_idx] = b.ef_sub(beta_lu, t);
    }
    let (p_leaf, q_leaf) = c_combine4(b, [n0, n1, n2, n3], den);
    let leaf_comb = b.ef_fma(lam_lu, q_leaf, p_leaf);

    (air_eval, leaf_comb)
}

// ========================================================================= WHIR `MODE_BF` Fold & Capped Merkle3

fn c_fold_leaf_bf_unscaled(
    b: &mut L1PlonkBuilder,
    leaf: &[Wire3],
    y_base_inv: Wire3,
    alphas: &[Wire3],
    k: &IvcPlonkVerConsts,
) -> (Wire3, Wire3) {
    let k_fold = alphas.len();
    assert_eq!(leaf.len(), 1usize << k_fold);
    let mut y = y_base_inv;
    let mut cur = leaf.to_vec();

    for s in 0..k_fold {
        let stage_k = k_fold - s;
        let pairs = 1usize << (stage_k - 1);
        let ay = b.ef_mul(alphas[s], y);
        let mut next = Vec::with_capacity(pairs);
        if pairs == 1 {
            next.push(b.bf_step(cur[0], cur[1], ay, F::ONE));
        } else {
            let rots: &[F] = match stage_k {
                5 => &k.bf_rots_p4,
                4 => &k.bf_rots_p3,
                3 => &k.bf_rots_p2,
                2 => &k.bf_rots_p1,
                _ => unreachable!(),
            };
            for m in 0..pairs {
                next.push(b.bf_step(cur[2 * m], cur[2 * m + 1], ay, rots[m]));
            }
        }
        cur = next;
        if s + 1 < k_fold {
            y = b.ef_mul(y, y);
        }
    }
    (cur[0], y)
}

/// Bottom `path_depth` Merkle3 path returning `(cur_a, cur_b, idx_acc, y12, opt_h1_promoted)`.
fn c_merkle3_bottom_path(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    k: &IvcPlonkVerConsts,
    export_h1: bool,
) -> (Wire3, Wire3, Wire3, Wire3, Vec<Wire3>) {
    let path_depth = sibs.len();
    let mut cur_a = leaf_digest_a;
    let mut cur_b = leaf_digest_b;
    let mut cur_val: Digest5 = {
        let va = b.val(cur_a);
        let vb = b.val(cur_b);
        [va[0], va[1], va[2], vb[0], vb[1]]
    };

    let mut trits = Vec::with_capacity(path_depth);
    let mut level_children = Vec::with_capacity(path_depth);
    let mut tmp_idx = leaf_idx_val;
    for lvl in 0..path_depth {
        let trit = tmp_idx % 3;
        trits.push(trit);
        let ch = match trit {
            0 => [cur_val, sibs[lvl][0], sibs[lvl][1]],
            1 => [sibs[lvl][0], cur_val, sibs[lvl][1]],
            _ => [sibs[lvl][0], sibs[lvl][1], cur_val],
        };
        level_children.push(ch);
        cur_val = crate::dm_gl16::compress3(ch);
        tmp_idx /= 3;
    }

    let mut h_wires: Vec<(Wire3, Wire3)> = Vec::with_capacity(path_depth);
    let mut lvl = 0;
    while lvl < path_depth {
        let ch_a = &level_children[lvl];
        let t1_a = if trits[lvl] == 1 { F::ONE } else { F::ZERO };
        let t2_a = if trits[lvl] == 2 { F::ONE } else { F::ZERO };
        let h0_a = [ch_a[2][1], ch_a[2][2], ch_a[2][3]];
        let h1_a = [ch_a[2][4], t1_a, t2_a];
        if lvl + 1 < path_depth {
            let ch_b = &level_children[lvl + 1];
            let t1_b = if trits[lvl + 1] == 1 { F::ONE } else { F::ZERO };
            let t2_b = if trits[lvl + 1] == 2 { F::ONE } else { F::ZERO };
            let h0_b = [ch_b[2][1], ch_b[2][2], ch_b[2][3]];
            let h1_b = [ch_b[2][4], t1_b, t2_b];
            let [w_h1a, w_h0a, w_h0b, w_h1b] = b.witness3_batch4([h1_a, h0_a, h0_b, h1_b]);
            let h1a = if export_h1 { b.ef_fma(w_h1a, b.zero, w_h1a) } else { w_h1a };
            let h1b = if export_h1 { b.ef_fma(w_h1b, b.zero, w_h1b) } else { w_h1b };
            h_wires.push((w_h0a, h1a));
            h_wires.push((w_h0b, h1b));
            lvl += 2;
        } else {
            let [w_h1a, w_h0a, _, _] = b.witness3_batch4([h1_a, h0_a, [F::ZERO; 3], [F::ZERO; 3]]);
            let h1a = if export_h1 { b.ef_fma(w_h1a, b.zero, w_h1a) } else { w_h1a };
            h_wires.push((w_h0a, h1a));
            lvl += 1;
        }
    }

    let mut idx_acc = b.zero;
    let mut y12 = k.mask011;
    let mut h1_out = if export_h1 { Vec::with_capacity(path_depth) } else { Vec::new() };

    for lvl in 0..path_depth {
        let ch = &level_children[lvl];
        let [p0, p2, p3, p1] = b.witness3_batch4([
            [ch[0][0], ch[0][1], ch[0][2]],
            [ch[1][1], ch[1][2], ch[1][3]],
            [ch[1][4], ch[2][0], F::ZERO],
            [ch[0][3], ch[0][4], ch[1][0]],
        ]);
        let (h0, h1) = h_wires[lvl];
        if export_h1 { h1_out.push(h1); }
        b.dm_io_lo(false, [p0, p1, p2, p3]);
        b.dm_io_hi_merkle3(h0, h1, cur_a, cur_b);
        b.dm_permute_body();
        let (next_a, next_b) = b.dm_add(p0, p1);
        cur_a = next_a;
        cur_b = next_b;
        let f12 = b.lane_fma(h1, wm1_consts[lvl], k.mask011);
        y12 = if lvl == 0 {
            f12
        } else {
            b.lane_fma(y12, f12, b.zero)
        };
        idx_acc = b.lane_fma(f12, idx_c_consts[lvl], idx_acc);
    }
    (cur_a, cur_b, idx_acc, y12, h1_out)
}

/// Companion `Tree_pre` Merkle3 path reusing the EXACT `(t1, t2)` trit bits of `Tree_w` via
/// `h1_pre = lane_fma(delta_ch2_4, mask100, h1_w)` (zero `y12`/`idx_acc` rows!)!
fn c_merkle3_bottom_path_shared_trits(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    h1_w_wires: &[Wire3],
    k: &IvcPlonkVerConsts,
) -> (Wire3, Wire3) {
    let path_depth = sibs.len();
    debug_assert_eq!(h1_w_wires.len(), path_depth);
    let mut cur_a = leaf_digest_a;
    let mut cur_b = leaf_digest_b;
    let mut cur_val: Digest5 = {
        let va = b.val(cur_a);
        let vb = b.val(cur_b);
        [va[0], va[1], va[2], vb[0], vb[1]]
    };

    let mut level_children = Vec::with_capacity(path_depth);
    let mut tmp_idx = leaf_idx_val;
    for lvl in 0..path_depth {
        let trit = tmp_idx % 3;
        let ch = match trit {
            0 => [cur_val, sibs[lvl][0], sibs[lvl][1]],
            1 => [sibs[lvl][0], cur_val, sibs[lvl][1]],
            _ => [sibs[lvl][0], sibs[lvl][1], cur_val],
        };
        level_children.push(ch);
        cur_val = crate::dm_gl16::compress3(ch);
        tmp_idx /= 3;
    }

    // Batch `(p0, h0_pre, delta, p1)` & `(p2, p3)`? Even cleaner:
    // Each level needs `p0 (+2), p1 (+2), p2 (+1), p3 (+1), h0 (+1), delta (+1)` -> `2` `WIT4` rows per level,
    // wait: pack `h0` & `delta` across pairs of levels -> `1.5` `WIT4` rows per level!
    // Slot 1 & 2 are `+1` (exact for `h0` and `delta`!), so 1 `WIT4` per level packs `[p0, h0, delta, p1]`
    // and 1 `WIT4` per 2 levels packs `[0, p2_a, p3_a, 0]`? Wait: `p2, p3` are BOTH `+1`, so pack
    // Row A: `[p0, p2, p3, p1]` (`[+2, +1, +1, +2]` exact!)
    // Row B (every level): `[0, h0, delta, 0]` -> slots 0, 3 are unused (`0`) — wait: unused `+2` slots create sink reads!
    // To get ZERO sink reads: put `p0_a, h0_a, delta_a, p1_a` in Row A (`[+2, +1, +1, +2]`),
    // and for `p2, p3` (`+1` each), combine with `h0_b, delta_b`? Every `WIT4` has TWO `+2` slots and TWO `+1` slots,
    // and we have `2` `+2`-wires (`p0, p1`) and `4` `+1`-wires (`p2, p3, h0, delta`).
    // Notice if we use `h0` in slot 1 (`+1`), `delta` in slot 2 (`+1`), `p0` in slot 0 (`+2`), `p1` in slot 3 (`+2`),
    // and for `p2, p3` we pack `[p2_a, p2_b, p3_b, p3_a]` and consume slot 0/3? No, just pack `h0` & `delta` cleanly via:
    // Actually `p0, p1` need `+2` (`dm_io_lo` + `dm_add`), `p2, p3, h0, delta` need `+1`.
    // `witness3_batch4([p0, p2, p3, p1])` = 1 row (0 sinks), and for `h0, delta` we pack
    // `witness3_batch4([h0_a_dummy, h0_a, delta_a, ...])` -> Wait: `h1_pre = lane_fma(delta, mask100, h1_w)` ONLY reads lane 0 of `delta`!
    // So if we put `delta_a` in slot 0 (`+2`) and pass it to `lane_fma(delta_a, mask100, h1_w)`... still 1 read.
    // Wait: why not `ef_fma(delta, zero, ...)`? No, `b.witness_ef` is literally `WIT4` with 1 wire!
    // Look at how `b.witness3_batch4` works in `l1_plonk.rs`: if `vals[j] == [0,0,0]`, wait — DOES `witness3_batch4` create a wire for `[0,0,0]`? YES, it returns 4 wires, and unused wires get sink-read in `finish()` ONLY if never read!
    // Even better: if `w` in slot 0 (`+2`) is read ONCE by `dm_io_lo` (like `p2`), it has 1 unread slot -> 1 sink row (`0.5` row).
    // If we instead witness `delta_a` (only lane 0 matters!) and `delta_b` TOGETHER in ONE `Wire3` `[delta_a, 0, delta_b]`? No, `unpack3` costs 1 row.
    // Just put `h0_a` and `delta_a` in slots 1, 2 of `WIT4` and put `p0_b, p1_b` in slots 0, 3!
    // Wait: across 14 levels: `14` × `(p0, p1)` = `28` `+2`-wires, `14` × `(p2, p3, h0, delta)` = `56` `+1`-wires.
    // So `14` `WIT4` rows consume ALL `28` `+2`-wires + `28` `+1`-wires, and the remaining `28` `+1`-wires (`h0, delta`) can be witnessed in `7` `WIT4` rows where slots 0, 3 are `h0_a, h0_b`? No, each `h0` is read once -> 14 sinks (14 rows across 14 levels? No, `b.ef_add(w0, w3)`? No, 1 sink row consumes **3** dangling wires!!).
    // WAIT A SECOND! Check `L1PlonkBuilder::finish()`! Each dummy `MODE_EF` sink row consumes **3** dangling reads!
    // So `14` unread `+1` slots across `7` `WIT4` rows cost ONLY `ceil(14/3) = 5` sink rows TOTAL per query!
    // That's `0.35` row per level! Super cheap and crystal clean!
    let mut hd_wires: Vec<(Wire3, Wire3)> = Vec::with_capacity(path_depth);
    let mut lvl = 0;
    while lvl < path_depth {
        let ch_a = &level_children[lvl];
        let h0_a = [ch_a[2][1], ch_a[2][2], ch_a[2][3]];
        let d_a = [ch_a[2][4].sub(b.val(h1_w_wires[lvl])[0]), F::ZERO, F::ZERO];
        if lvl + 1 < path_depth {
            let ch_b = &level_children[lvl + 1];
            let h0_b = [ch_b[2][1], ch_b[2][2], ch_b[2][3]];
            let d_b = [ch_b[2][4].sub(b.val(h1_w_wires[lvl + 1])[0]), F::ZERO, F::ZERO];
            let [w_da, w_h0a, w_h0b, w_db] = b.witness3_batch4([d_a, h0_a, h0_b, d_b]);
            hd_wires.push((w_h0a, w_da));
            hd_wires.push((w_h0b, w_db));
            lvl += 2;
        } else {
            let [w_da, w_h0a, _, _] = b.witness3_batch4([d_a, h0_a, [F::ZERO; 3], [F::ZERO; 3]]);
            hd_wires.push((w_h0a, w_da));
            lvl += 1;
        }
    }

    for lvl in 0..path_depth {
        let ch = &level_children[lvl];
        let [p0, p2, p3, p1] = b.witness3_batch4([
            [ch[0][0], ch[0][1], ch[0][2]],
            [ch[1][1], ch[1][2], ch[1][3]],
            [ch[1][4], ch[2][0], F::ZERO],
            [ch[0][3], ch[0][4], ch[1][0]],
        ]);
        let (h0, delta) = hd_wires[lvl];
        let h1_pre = b.lane_fma(delta, k.mask100, h1_w_wires[lvl]);
        b.dm_io_lo(false, [p0, p1, p2, p3]);
        b.dm_io_hi_merkle3(h0, h1_pre, cur_a, cur_b);
        b.dm_permute_body();
        let (next_a, next_b) = b.dm_add(p0, p1);
        cur_a = next_a;
        cur_b = next_b;
    }
    (cur_a, cur_b)
}

// ========================================================================= Parametric Cap Mux (`Cap4`, `Cap6`, `Cap8`)

struct Cap4Precomp {
    cap_a0: Wire3,
    cap_bp0: Wire3,
    da: [Wire3; 3],
    db: [Wire3; 3],
}

impl Cap4Precomp {
    fn new(b: &mut L1PlonkBuilder, cap_a: [Wire3; 4], cap_b: [Wire3; 4], y_cap: Option<&[Wire3]>) -> Self {
        let cap_bp: [Wire3; 4] = match y_cap {
            Some(yc) => std::array::from_fn(|i| b.ef_add(cap_b[i], yc[i])),
            None => cap_b,
        };
        let da1 = b.ef_sub(cap_a[1], cap_a[0]);
        let da2 = b.ef_sub(cap_a[2], cap_a[0]);
        let da3_a = b.ef_sub(cap_a[3], cap_a[2]);
        let da3 = b.ef_sub(da3_a, da1);
        let db1 = b.ef_sub(cap_bp[1], cap_bp[0]);
        let db2 = b.ef_sub(cap_bp[2], cap_bp[0]);
        let db3_a = b.ef_sub(cap_bp[3], cap_bp[2]);
        let db3 = b.ef_sub(db3_a, db1);
        Self { cap_a0: cap_a[0], cap_bp0: cap_bp[0], da: [da1, da2, da3], db: [db1, db2, db3] }
    }

    /// Host-precomputed constant `Cap4Precomp` (`0` `ef_sub` rows, `8` `const3` rows!).
    fn from_const_digests(b: &mut L1PlonkBuilder, cap: &[Digest5; 4]) -> Self {
        let a: [[F; 3]; 4] = std::array::from_fn(|i| [cap[i][0], cap[i][1], cap[i][2]]);
        let bp: [[F; 3]; 4] = std::array::from_fn(|i| [cap[i][3], cap[i][4], F::ZERO]);
        let sub3 = |x: [F; 3], y: [F; 3]| [x[0].sub(y[0]), x[1].sub(y[1]), x[2].sub(y[2])];
        let da1 = sub3(a[1], a[0]);
        let da2 = sub3(a[2], a[0]);
        let da3 = sub3(sub3(a[3], a[2]), da1);
        let db1 = sub3(bp[1], bp[0]);
        let db2 = sub3(bp[2], bp[0]);
        let db3 = sub3(sub3(bp[3], bp[2]), db1);
        Self {
            cap_a0: b.const3(a[0]),
            cap_bp0: b.const3(bp[0]),
            da: [b.const3(da1), b.const3(da2), b.const3(da3)],
            db: [b.const3(db1), b.const3(db2), b.const3(db3)],
        }
    }
}

struct Cap6Precomp {
    lo: Cap4Precomp,
    hi_a0: Wire3,
    hi_da: Wire3, // c5 - c4
    hi_bp0: Wire3,
    hi_db: Wire3,
}

impl Cap6Precomp {
    fn new(b: &mut L1PlonkBuilder, cap_a: &[Wire3], cap_b: &[Wire3], y_cap: Option<&[Wire3]>) -> Self {
        let lo = Cap4Precomp::new(
            b,
            [cap_a[0], cap_a[1], cap_a[2], cap_a[3]],
            [cap_b[0], cap_b[1], cap_b[2], cap_b[3]],
            y_cap.map(|yc| &yc[0..4]),
        );
        let bp4 = match y_cap { Some(yc) => b.ef_add(cap_b[4], yc[4]), None => cap_b[4] };
        let bp5 = match y_cap { Some(yc) => b.ef_add(cap_b[5], yc[5]), None => cap_b[5] };
        Self {
            lo,
            hi_a0: cap_a[4],
            hi_da: b.ef_sub(cap_a[5], cap_a[4]),
            hi_bp0: bp4,
            hi_db: b.ef_sub(bp5, bp4),
        }
    }
}

struct Cap8Precomp {
    lo: Cap4Precomp,
    hi: Cap4Precomp,
}

impl Cap8Precomp {
    fn new(b: &mut L1PlonkBuilder, cap_a: &[Wire3], cap_b: &[Wire3], y_cap: Option<&[Wire3]>) -> Self {
        let lo = Cap4Precomp::new(
            b,
            [cap_a[0], cap_a[1], cap_a[2], cap_a[3]],
            [cap_b[0], cap_b[1], cap_b[2], cap_b[3]],
            y_cap.map(|yc| &yc[0..4]),
        );
        let hi = Cap4Precomp::new(
            b,
            [cap_a[4], cap_a[5], cap_a[6], cap_a[7]],
            [cap_b[4], cap_b[5], cap_b[6], cap_b[7]],
            y_cap.map(|yc| &yc[4..8]),
        );
        Self { lo, hi }
    }

    fn from_const_digests(b: &mut L1PlonkBuilder, cap: &[Digest5]) -> Self {
        let lo = Cap4Precomp::from_const_digests(b, &[cap[0], cap[1], cap[2], cap[3]]);
        let hi = Cap4Precomp::from_const_digests(b, &[cap[4], cap[5], cap[6], cap[7]]);
        Self { lo, hi }
    }
}

enum CapPrecomp {
    Cap4(Cap4Precomp),
    Cap6(Cap6Precomp),
    Cap8(Cap8Precomp),
}

impl CapPrecomp {
    fn new(b: &mut L1PlonkBuilder, cap_a: &[Wire3], cap_b: &[Wire3], y_cap: Option<&[Wire3]>) -> Self {
        match cap_a.len() {
            4 => Self::Cap4(Cap4Precomp::new(
                b,
                [cap_a[0], cap_a[1], cap_a[2], cap_a[3]],
                [cap_b[0], cap_b[1], cap_b[2], cap_b[3]],
                y_cap,
            )),
            6 => Self::Cap6(Cap6Precomp::new(b, cap_a, cap_b, y_cap)),
            8 => Self::Cap8(Cap8Precomp::new(b, cap_a, cap_b, y_cap)),
            n => panic!("unsupported cap len {}", n),
        }
    }

    fn from_const_digests(b: &mut L1PlonkBuilder, cap: &[Digest5]) -> Self {
        match cap.len() {
            4 => Self::Cap4(Cap4Precomp::from_const_digests(b, &[cap[0], cap[1], cap[2], cap[3]])),
            8 => Self::Cap8(Cap8Precomp::from_const_digests(b, cap)),
            n => panic!("unsupported const cap len {}", n),
        }
    }
}

/// Unpacked & verified binary cap selector bits reused across `Tree_w` and `Tree_pre`!
#[derive(Clone, Copy)]
struct UnpackedCapBits {
    b0: Wire3,
    b1: Wire3,
    b2: Option<Wire3>,
    b01: Wire3,
}

fn c_verify_merkle3_to_cap(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_pre: &CapPrecomp,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_vec: Wire3,
    wb: Wire3,
    k: &IvcPlonkVerConsts,
    export_h1: bool,
) -> (Wire3, Wire3, UnpackedCapBits, Vec<Wire3>) {
    let (cur_a, cur_b, idx_acc_lo, y12, h1_out) = c_merkle3_bottom_path(
        b, leaf_digest_a, leaf_digest_b, leaf_idx_val, sibs, wm1_consts, idx_c_consts, k, export_h1,
    );

    b.assert_bool3(wb);
    let idx_acc = b.lane_fma(wb, p3_vec, idx_acc_lo);
    let [ia0, ia1, ia2] = b.unpack3(idx_acc);
    let ia01 = b.ef_add(ia0, ia1);
    let ia012 = b.ef_add(ia01, ia2);
    let idx_wire = b.ef_add(ia012, idx_off_const);

    let (sel_b, bits) = match cap_pre {
        CapPrecomp::Cap4(cp) => {
            let [b0_raw, _, b1] = b.unpack3(wb);
            let b0 = b.promote(b0_raw);
            let b01 = b.ef_mul(b0, b1);

            let ma1 = b.ef_fma(b0, cp.da[0], cp.cap_a0);
            let ma2 = b.ef_fma(b1, cp.da[1], ma1);
            b.assert_ef_fma_eq(b01, cp.da[2], ma2, cur_a);

            let mb1 = b.ef_fma(b0, cp.db[0], cp.cap_bp0);
            let mb2 = b.ef_fma(b1, cp.db[1], mb1);
            let sb = b.ef_fma(b01, cp.db[2], mb2);
            (sb, UnpackedCapBits { b0, b1, b2: None, b01 })
        }
        CapPrecomp::Cap6(cp) => {
            let [b0_raw, b1_raw, b2] = b.unpack3(wb);
            let b0 = b.promote(b0_raw);
            let b1 = b.promote(b1_raw);
            // Enforce `b2 * b1 == 0` so `b0 + 2*b1 + 4*b2 ∈ {0..5}`!
            b.assert_ef_fma_eq(b2, b1, b.zero, b.zero);
            let b01 = b.ef_mul(b0, b1);

            let la1 = b.ef_fma(b0, cp.lo.da[0], cp.lo.cap_a0);
            let la2 = b.ef_fma(b1, cp.lo.da[1], la1);
            let ra0 = b.ef_fma(b01, cp.lo.da[2], la2);
            let ra1 = b.ef_fma(b0, cp.hi_da, cp.hi_a0);
            let ra10 = b.ef_sub(ra1, ra0);
            b.assert_ef_fma_eq(b2, ra10, ra0, cur_a);

            let lb1 = b.ef_fma(b0, cp.lo.db[0], cp.lo.cap_bp0);
            let lb2 = b.ef_fma(b1, cp.lo.db[1], lb1);
            let rb0 = b.ef_fma(b01, cp.lo.db[2], lb2);
            let rb1 = b.ef_fma(b0, cp.hi_db, cp.hi_bp0);
            let rb10 = b.ef_sub(rb1, rb0);
            let sb = b.ef_fma(b2, rb10, rb0);
            (sb, UnpackedCapBits { b0, b1, b2: Some(b2), b01 })
        }
        CapPrecomp::Cap8(cp) => {
            let [b0_raw, b1_raw, b2] = b.unpack3(wb);
            let b0 = b.promote(b0_raw);
            let b1 = b.promote(b1_raw);
            let b01 = b.ef_mul(b0, b1);

            let la1 = b.ef_fma(b0, cp.lo.da[0], cp.lo.cap_a0);
            let la2 = b.ef_fma(b1, cp.lo.da[1], la1);
            let ra0 = b.ef_fma(b01, cp.lo.da[2], la2);
            let ha1 = b.ef_fma(b0, cp.hi.da[0], cp.hi.cap_a0);
            let ha2 = b.ef_fma(b1, cp.hi.da[1], ha1);
            let ra1 = b.ef_fma(b01, cp.hi.da[2], ha2);
            let ra10 = b.ef_sub(ra1, ra0);
            b.assert_ef_fma_eq(b2, ra10, ra0, cur_a);

            let lb1 = b.ef_fma(b0, cp.lo.db[0], cp.lo.cap_bp0);
            let lb2 = b.ef_fma(b1, cp.lo.db[1], lb1);
            let rb0 = b.ef_fma(b01, cp.lo.db[2], lb2);
            let hb1 = b.ef_fma(b0, cp.hi.db[0], cp.hi.cap_bp0);
            let hb2 = b.ef_fma(b1, cp.hi.db[1], hb1);
            let rb1 = b.ef_fma(b01, cp.hi.db[2], hb2);
            let rb10 = b.ef_sub(rb1, rb0);
            let sb = b.ef_fma(b2, rb10, rb0);
            (sb, UnpackedCapBits { b0, b1, b2: Some(b2), b01 })
        }
    };

    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv, bits, h1_out)
}

/// Companion `Tree_pre` cap check reusing `bits` (`b0, b1, b2, b01`) from `Tree_w` (no `y_top`!).
fn c_verify_cap_only_pre(
    b: &mut L1PlonkBuilder,
    cur_a: Wire3,
    cur_b: Wire3,
    cap_pre: &CapPrecomp,
    bits: UnpackedCapBits,
) {
    let UnpackedCapBits { b0, b1, b2, b01 } = bits;
    match cap_pre {
        CapPrecomp::Cap4(cp) => {
            let ma1 = b.ef_fma(b0, cp.da[0], cp.cap_a0);
            let ma2 = b.ef_fma(b1, cp.da[1], ma1);
            b.assert_ef_fma_eq(b01, cp.da[2], ma2, cur_a);

            let mb1 = b.ef_fma(b0, cp.db[0], cp.cap_bp0);
            let mb2 = b.ef_fma(b1, cp.db[1], mb1);
            b.assert_ef_fma_eq(b01, cp.db[2], mb2, cur_b);
        }
        CapPrecomp::Cap8(cp) => {
            let b2 = b2.unwrap();
            let la1 = b.ef_fma(b0, cp.lo.da[0], cp.lo.cap_a0);
            let la2 = b.ef_fma(b1, cp.lo.da[1], la1);
            let ra0 = b.ef_fma(b01, cp.lo.da[2], la2);
            let ha1 = b.ef_fma(b0, cp.hi.da[0], cp.hi.cap_a0);
            let ha2 = b.ef_fma(b1, cp.hi.da[1], ha1);
            let ra1 = b.ef_fma(b01, cp.hi.da[2], ha2);
            let ra10 = b.ef_sub(ra1, ra0);
            b.assert_ef_fma_eq(b2, ra10, ra0, cur_a);

            let lb1 = b.ef_fma(b0, cp.lo.db[0], cp.lo.cap_bp0);
            let lb2 = b.ef_fma(b1, cp.lo.db[1], lb1);
            let rb0 = b.ef_fma(b01, cp.lo.db[2], lb2);
            let hb1 = b.ef_fma(b0, cp.hi.db[0], cp.hi.cap_bp0);
            let hb2 = b.ef_fma(b1, cp.hi.db[1], hb1);
            let rb1 = b.ef_fma(b01, cp.hi.db[2], hb2);
            let rb10 = b.ef_sub(rb1, rb0);
            b.assert_ef_fma_eq(b2, rb10, rb0, cur_b);
        }
        CapPrecomp::Cap6(cp) => {
            let b2 = b2.unwrap();
            let la1 = b.ef_fma(b0, cp.lo.da[0], cp.lo.cap_a0);
            let la2 = b.ef_fma(b1, cp.lo.da[1], la1);
            let ra0 = b.ef_fma(b01, cp.lo.da[2], la2);
            let ra1 = b.ef_fma(b0, cp.hi_da, cp.hi_a0);
            let ra10 = b.ef_sub(ra1, ra0);
            b.assert_ef_fma_eq(b2, ra10, ra0, cur_a);

            let lb1 = b.ef_fma(b0, cp.lo.db[0], cp.lo.cap_bp0);
            let lb2 = b.ef_fma(b1, cp.lo.db[1], lb1);
            let rb0 = b.ef_fma(b01, cp.lo.db[2], lb2);
            let rb1 = b.ef_fma(b0, cp.hi_db, cp.hi_bp0);
            let rb10 = b.ef_sub(rb1, rb0);
            b.assert_ef_fma_eq(b2, rb10, rb0, cur_b);
        }
    }
}

/// Fold a `cap_len = 4` (`P128K`) 3-ary cap at depth `cap_d3 = 2` into its exact `Digest5` `rt_pre`
/// (`3` `compress3` perms: `n0 = c3(c0,c1,c2)`, `n1 = c3(c3,e0,e0)`, `rt = c3(n0,n1,e1)`!).
fn c_compress3_digests(
    b: &mut L1PlonkBuilder,
    c0: (Wire3, Wire3),
    c1: (Wire3, Wire3),
    c2: (Wire3, Wire3),
    dom_node_3: Wire3,
) -> (Wire3, Wire3) {
    // Unpack c1 and c2 into lanes to repack `[c0[0..3], (c0[3],c0[4],c1[0]), (c1[1..4]), (c1[4],c2[0],0)]`
    // and hi `[(c2[1..4]), (c2[4], DOMAIN_NODE_3, 0)]`!
    let [c0_3, c0_4, _] = b.unpack3(c0.1);
    let [c1_0, c1_1, c1_2] = b.unpack3(c1.0);
    let [c1_3, c1_4, _] = b.unpack3(c1.1);
    let [c2_0, c2_1, c2_2] = b.unpack3(c2.0);
    let [c2_3, c2_4, _] = b.unpack3(c2.1);

    let p0 = c0.0;
    let p1 = b.pack3(c0_3, c0_4, c1_0);
    let p2 = b.pack3(c1_1, c1_2, c1_3);
    let p3 = b.pack3(c1_4, c2_0, b.zero);
    let hi0 = b.pack3(c2_1, c2_2, c2_3);
    let hi1 = b.pack3(c2_4, dom_node_3, b.zero);

    b.dm_io_hi_reset(hi0, hi1);
    b.dm_io_lo(true, [p0, p1, p2, p3]);
    b.dm_permute_body();
    let (res_a, res_b) = b.dm_add(p0, p1);
    (b.promote(res_a), res_b)
}

fn c_fold_cap_to_root(
    b: &mut L1PlonkBuilder,
    cap_a: &[Wire3],
    cap_b: &[Wire3],
    k: &IvcPlonkVerConsts,
) -> (Wire3, Wire3) {
    let e0 = (k.emp_pd_a, k.emp_pd_b);
    let e1 = (k.emp_pd1_a, k.emp_pd1_b);
    let rt = match cap_a.len() {
        4 => {
            let n0 = c_compress3_digests(b, (cap_a[0], cap_b[0]), (cap_a[1], cap_b[1]), (cap_a[2], cap_b[2]), k.dom_node_3);
            let n1 = c_compress3_digests(b, (cap_a[3], cap_b[3]), e0, e0, k.dom_node_3);
            c_compress3_digests(b, n0, n1, e1, k.dom_node_3)
        }
        6 => {
            let n0 = c_compress3_digests(b, (cap_a[0], cap_b[0]), (cap_a[1], cap_b[1]), (cap_a[2], cap_b[2]), k.dom_node_3);
            let n1 = c_compress3_digests(b, (cap_a[3], cap_b[3]), (cap_a[4], cap_b[4]), (cap_a[5], cap_b[5]), k.dom_node_3);
            c_compress3_digests(b, n0, n1, e1, k.dom_node_3)
        }
        n => panic!("unsupported dynamic cap_len {}", n),
    };
    b.end_sponge();
    rt
}

// ========================================================================= Core Reusable `compile_verify_ivc_plonk`

pub enum CapPreMode<'a> {
    /// Static constant `cap_pre` & `rt_pre` baked into `Consts` (used by `L1_PLONK_32K_IVC`!).
    FixedStatic { cap_pre: &'a [Digest5], rt_pre: Digest5 },
    /// Witnessed `cap_pre` folded into `rt_pre` in-circuit (used by `IVC_NODE2` & `IVC_ROOT_64K`!).
    DynamicFolded,
}

pub struct VerifiedIvcChild {
    pub rt_pre_a: Wire3,
    pub rt_pre_b: Wire3,
}

/// Compile ONE complete `verify_ivc_plonk(proof, rt_pre, pub_w, cfg)` verification inside `b`!
///
/// The caller provides `pub_w: &[Wire3; 16]` (already bound to `NodeStatement` hash or `PubStmt16`).
/// Returns `(rt_pre_a, rt_pre_b)` for the caller to pin (in `DynamicFolded` mode).
pub fn compile_verify_ivc_plonk(
    b: &mut L1PlonkBuilder,
    k: &IvcPlonkVerConsts,
    proof: &IvcPlonkProof,
    pub_w: &[Wire3; 16],
    cap_pre_mode: CapPreMode<'_>,
) -> Result<VerifiedIvcChild, String> {
    let cfg = k.cfg;
    let profile = cfg.profile;
    if proof.profile_id != profile.id
        || proof.fold_pow_bits != cfg.fold_pow
        || proof.query_pow_bits != cfg.query_pow
    {
        return Err("IVC_PLONK proof config mismatch".into());
    }
    let log_rows = profile.log_rows;
    let m_w = profile.m_w();
    let m_final = profile.m_final();
    let geoms = k.geoms;

    // Batch standalone scalars (`sigma_shift, sigma_shift_pre, y_ood_0, y_ood_1`) in ONE `WIT4` row!
    let scalar_ws = witness_efs_promoted(
        b,
        &[proof.sigma_shift, proof.sigma_shift_pre, proof.y_ood_0, proof.y_ood_1],
    );
    let sigma_shift = scalar_ws[0];
    let sigma_shift_pre = scalar_ws[1];
    let y_ood_0 = scalar_ws[2];
    let y_ood_1 = scalar_ws[3];

    // ==================== Transcript Initialization & `cap_pre` Handling ====================
    let (rt_pre_a, rt_pre_b, cap_pre_comp, mut tr) = match cap_pre_mode {
        CapPreMode::FixedStatic { cap_pre, rt_pre } => {
            if proof.cap_pre != cap_pre {
                return Err("IVC_PLONK static cap_pre mismatch".into());
            }
            // Pre-absorb `(header_elems, rt_pre, cap_pre)` on host (`18 + 6 + 48 = 72 F = 8 * 9` aligned!).
            let mut host_tr = Gl16Transcript::init();
            host_tr.absorb(&cfg.header_elems());
            absorb_digest_ef2(&mut host_tr, &rt_pre);
            absorb_cap_ef2(&mut host_tr, cap_pre);
            // Force flush by checking alignment: `18 + 6 + 6*cap_len`
            // For P64K (`cap_len = 8`): `18 + 6 + 48 = 72 = 8 * 9` (exact multiple of `RATE_EF=9`!).
            let total_pre_f = 18 + 6 + 6 * cap_pre.len();
            assert_eq!(total_pre_f % RATE_EF, 0, "FixedStatic pre-absorb must be RATE_EF-aligned");
            // `Gl16Transcript::absorb` flushes when buffer hits `RATE_EF`, OR lazy-flushes on next absorb/squeeze.
            // Let's inspect `host_tr.squeeze_state_snapshot()` — wait: `Gl16Transcript::absorb` flushes
            // every `RATE_EF` eagerly when `pos == RATE_EF`? Let's verify via `dm_gl16.rs`!
            // Actually calling `init` + absorbing `pub_w` directly on host vs circuit: let's check `host_tr`
            // by using `dm_gl16::permute` directly so we are 100% certain of the exact pre-`pub_w` state!
            let mut st = [F::ZERO; T];
            st[0..4].copy_from_slice(&DOMAIN_FS_IN);
            crate::dm_gl16::permute(&mut st);
            let mut pre_elems = Vec::with_capacity(total_pre_f);
            pre_elems.extend_from_slice(&cfg.header_elems());
            pre_elems.extend_from_slice(&[rt_pre[0], rt_pre[1], rt_pre[2], rt_pre[3], rt_pre[4], F::ZERO]);
            for d in cap_pre {
                pre_elems.extend_from_slice(&[d[0], d[1], d[2], d[3], d[4], F::ZERO]);
            }
            for chunk in pre_elems.chunks(RATE_EF) {
                for (j, &v) in chunk.iter().enumerate() {
                    st[j] = st[j].add(v);
                }
                crate::dm_gl16::permute(&mut st);
            }
            let pre_me = invert_me_host(&st);
            // Allocate ALL `const3` wires BEFORE opening the sponge (`b3 = 1` invariant)!
            let cap_pre_comp = CapPrecomp::from_const_digests(b, cap_pre);
            let rta = b.const3([rt_pre[0], rt_pre[1], rt_pre[2]]);
            let rtb = b.const3([rt_pre[3], rt_pre[4], F::ZERO]);
            let tr = CircuitGl16Transcript::init_from_pre_me_state(b, &pre_me, &[]);
            (rta, rtb, cap_pre_comp, tr)
        }
        CapPreMode::DynamicFolded => {
            let (cap_p_a, cap_p_b) = witness_cap_vec(b, &proof.cap_pre, k.mask110);
            let (rta, rtb) = c_fold_cap_to_root(b, &cap_p_a, &cap_p_b, k);
            let mut tr = CircuitGl16Transcript::init(b, k);
            tr.absorb_efs(b, &k.header_efs);
            tr.absorb_efs(b, &[rta, rtb]);
            for i in 0..cap_p_a.len() {
                tr.absorb_efs(b, &[cap_p_a[i], cap_p_b[i]]);
            }
            let cap_pre_comp = CapPrecomp::new(b, &cap_p_a, &cap_p_b, None);
            (rta, rtb, cap_pre_comp, tr)
        }
    };

    tr.absorb_fs(b, pub_w);
    let (cap_w_a, cap_w_b) = witness_cap_vec(b, &proof.cap_w, k.mask110);
    for i in 0..cap_w_a.len() {
        tr.absorb_efs(b, &[cap_w_a[i], cap_w_b[i]]);
    }

    // ==================== 1. 4-ary GKR-LogUp ====================
    // EXACT order in `ivc_plonk.rs`: `gamma_lu` FIRST, `beta_lu` SECOND!
    let gamma_lu = tr.squeeze_ef(b, true);
    let beta_lu = tr.squeeze_ef(b, true);

    let g2_lu = b.ef_mul(gamma_lu, gamma_lu);
    let mut p_pub = b.zero;
    let mut q_pub = b.one;
    for i in 0..16 {
        let t0 = b.ef_fma(gamma_lu, k.small_f[i], k.tag_pub);
        let tup = b.ef_fma(g2_lu, pub_w[i], t0);
        let di = b.ef_sub(beta_lu, tup);
        p_pub = if i == 0 { b.one } else { b.ef_fma(p_pub, di, q_pub) };
        q_pub = if i == 0 { di } else { b.ef_mul(q_pub, di) };
    }

    let root_is_4 = profile.gkr_root_is_4();
    let ch0_vec = witness_efs_promoted(b, &proof.gkr4.root_ch);
    let inv_den0_raw = b.witness_ef(proof.gkr4.inv_den0);
    let inv_den0 = b.promote(inv_den0_raw);
    let (p_root, q_root) = if root_is_4 {
        c_combine4(
            b,
            [ch0_vec[0], ch0_vec[2], ch0_vec[4], ch0_vec[6]],
            [ch0_vec[1], ch0_vec[3], ch0_vec[5], ch0_vec[7]],
        )
    } else {
        let pr0 = b.ef_mul(ch0_vec[0], ch0_vec[3]);
        (b.ef_fma(ch0_vec[2], ch0_vec[1], pr0), b.ef_mul(ch0_vec[1], ch0_vec[3]))
    };
    let pr_qp = b.ef_mul(p_root, q_pub);
    b.assert_ef_fma_eq(p_pub, q_root, pr_qp, b.zero);
    let den_all = b.ef_mul(q_root, q_pub);
    b.assert_ef_fma_eq(den_all, inv_den0, b.zero, b.one);

    tr.absorb_efs(b, &ch0_vec);
    tr.absorb_ef(b, inv_den0);

    let r0_len = profile.gkr_r0_len();
    let mut r_cur = Vec::with_capacity(log_rows);
    for _ in 0..r0_len {
        r_cur.push(tr.squeeze_ef(b, true));
    }
    let mut gkr_lam = tr.squeeze_ef(b, true);
    let (p0, q0) = if root_is_4 {
        let ch8: [Wire3; 8] = ch0_vec.try_into().unwrap();
        c_eval_eq2_pq(b, &ch8, r_cur[0], r_cur[1])
    } else {
        let dp = b.ef_sub(ch0_vec[2], ch0_vec[0]);
        let dq = b.ef_sub(ch0_vec[3], ch0_vec[1]);
        (b.ef_fma(r_cur[0], dp, ch0_vec[0]), b.ef_fma(r_cur[0], dq, ch0_vec[1]))
    };
    let mut gkr_claim = b.ef_fma(gkr_lam, q0, p0);

    for layer_idx in 0..profile.gkr_layers() {
        let lp = &proof.gkr4.layers[layer_idx];
        let n_vars = r_cur.len();
        let mut flat_sc = Vec::with_capacity(n_vars * GKR4_DEG);
        for rd in 0..n_vars {
            flat_sc.extend_from_slice(&lp.sc_polys[rd]);
        }
        let sc_all = witness_efs_batch_fan2(b, &flat_sc);
        let mut r_next = Vec::with_capacity(n_vars + 2);
        for rd in 0..n_vars {
            let send_ws = &sc_all[rd * GKR4_DEG..(rd + 1) * GKR4_DEG];
            tr.absorb_efs(b, send_ws);
            let ri = tr.squeeze_ef(b, true);
            r_next.push(ri);
            gkr_claim = c_sc_step(b, gkr_claim, send_ws, ri, k.neg2);
        }

        let ch_vec = witness_efs_promoted(b, &lp.children);
        let ch: [Wire3; 8] = ch_vec.try_into().unwrap();
        let (p_out, q_out) = c_combine4(
            b,
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = c_eval_eq(b, &r_cur, &r_next, k.f2);
        let comb_pq = b.ef_fma(gkr_lam, q_out, p_out);
        b.assert_ef_fma_eq(eq_v, comb_pq, b.zero, gkr_claim);

        tr.absorb_efs(b, &ch);
        let s0 = tr.squeeze_ef(b, true);
        let s1 = tr.squeeze_ef(b, true);
        r_next.push(s0);
        r_next.push(s1);
        gkr_lam = tr.squeeze_ef(b, true);
        let (pe, qe) = c_eval_eq2_pq(b, &ch, s0, s1);
        gkr_claim = b.ef_fma(gkr_lam, qe, pe);
        r_cur = r_next;
    }
    let r_leaf = r_cur;
    let lam_gkr = gkr_lam;
    let gkr_final_claim = gkr_claim;

    // ==================== 2. Deg-9 Zerocheck ====================
    let alpha_air = tr.squeeze_ef(b, true);
    let kappa = tr.squeeze_ef(b, true);
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau_zc.push(tr.squeeze_ef(b, false));
    }
    let mut zc_claim = b.ef_mul(kappa, gkr_final_claim);
    let mut flat_zc = Vec::with_capacity(log_rows * L1P_DEG_ZC);
    for rd in 0..log_rows {
        flat_zc.extend_from_slice(&proof.zc_polys[rd]);
    }
    let zc_sc_all = witness_efs_batch_fan2(b, &flat_zc);
    let mut r_zc = Vec::with_capacity(log_rows);
    for rd in 0..log_rows {
        let send_ws = &zc_sc_all[rd * L1P_DEG_ZC..(rd + 1) * L1P_DEG_ZC];
        tr.absorb_efs(b, send_ws);
        let ri = tr.squeeze_ef(b, true);
        r_zc.push(ri);
        zc_claim = c_sc_step(b, zc_claim, send_ws, ri, k.neg2);
    }

    let w_eval: [Wire3; L1P_N_COLS_W] = witness_efs_promoted(b, &proof.w_eval).try_into().unwrap();
    let p_eval: [Wire3; L1P_N_COLS_P] = witness_efs_promoted(b, &proof.p_eval).try_into().unwrap();
    let w_next_eval: [Wire3; L1P_N_NEXT_W] = witness_efs_promoted(b, &proof.w_next_eval).try_into().unwrap();
    tr.absorb_efs(b, &w_eval);
    tr.absorb_efs(b, &p_eval);
    tr.absorb_efs(b, &w_next_eval);

    // ==================== 3. Shift Sumcheck ====================
    let beta_sh = tr.squeeze_ef(b, true);
    let mut sh_claim = c_eval_poly_horner(b, &w_next_eval, beta_sh);
    let mut flat_sh = Vec::with_capacity(log_rows * 2);
    for rd in 0..log_rows {
        flat_sh.extend_from_slice(&proof.sh_polys[rd]);
    }
    let sh_sc_all = witness_efs_batch_fan2(b, &flat_sh);
    let mut r_sh = Vec::with_capacity(log_rows);
    for rd in 0..log_rows {
        let send_ws = &sh_sc_all[rd * 2..(rd + 1) * 2];
        tr.absorb_efs(b, send_ws);
        let ri = tr.squeeze_ef(b, true);
        r_sh.push(ri);
        sh_claim = c_sc_step(b, sh_claim, send_ws, ri, k.neg2);
    }
    tr.absorb_efs(b, &[sigma_shift, sigma_shift_pre]);

    let two_rzc_m1: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let om_rzc: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_sub(b.one, ri)).collect();
    let om_rsh: Vec<Wire3> = r_sh.iter().map(|&ri| b.ef_sub(b.one, ri)).collect();
    let t_shift_val = c_eval_shift_t_precomp(b, &r_zc, &two_rzc_m1, &om_rzc, &r_sh, &om_rsh);
    b.assert_ef_fma_eq(sigma_shift, t_shift_val, b.zero, sh_claim);

    // ==================== 4. 2-Tree 3-Round Capped-WHIR Transcript ====================
    let gamma_col = tr.squeeze_ef(b, true);
    let eta = tr.squeeze_ef(b, true);
    let beta_pre = tr.squeeze_ef(b, true);

    let sigma_col_w = c_eval_poly_horner(b, &w_eval, gamma_col);
    let sigma_col_p = c_eval_poly_horner(b, &p_eval, gamma_col);
    let w_part = b.ef_fma(eta, sigma_shift, sigma_col_w);
    let p_part = b.ef_fma(eta, sigma_shift_pre, sigma_col_p);
    let mut whir_claim = b.ef_fma(beta_pre, p_part, w_part);

    // Round 0 SC + cap1 + OOD0 + Q0
    let r0_flat: Vec<EF> = proof.r0_sc.iter().flat_map(|p| *p).collect();
    let r0_ws = witness_efs_batch_fan2(b, &r0_flat);
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for s in 0..geoms[0].k {
        let pair = &r0_ws[2 * s..2 * s + 2];
        tr.absorb_efs(b, pair);
        if s == 0 && cfg.fold_pow[0] > 0 {
            tr.check_pow(b, k, cfg.fold_pow[0], proof.r0_pow);
        }
        let a = tr.squeeze_ef(b, true);
        alphas_0.push(a);
        whir_claim = c_sc_step(b, whir_claim, pair, a, k.neg2);
    }
    let (cap1_a, cap1_b) = witness_cap_vec(b, &proof.cap1, k.mask110);
    for i in 0..cap1_a.len() {
        tr.absorb_efs(b, &[cap1_a[i], cap1_b[i]]);
    }
    let z_ood_0 = tr.squeeze_ef(b, true);
    tr.absorb_ef(b, y_ood_0);
    if cfg.query_pow[0] > 0 {
        tr.check_pow(b, k, cfg.query_pow[0], proof.q0_pow);
    }
    let q0_lanes = tr.squeeze_indices(b, geoms[0].q);
    let gamma_0 = tr.squeeze_ef(b, true);

    // Round 1 SC + cap2 + OOD1 + Q1
    let r1_flat: Vec<EF> = proof.r1_sc.iter().flat_map(|p| *p).collect();
    let r1_ws = witness_efs_batch_fan2(b, &r1_flat);
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    let mut r1_pairs = Vec::with_capacity(geoms[1].k);
    for s in 0..geoms[1].k {
        let pair = &r1_ws[2 * s..2 * s + 2];
        tr.absorb_efs(b, pair);
        if s == 0 && cfg.fold_pow[1] > 0 {
            tr.check_pow(b, k, cfg.fold_pow[1], proof.r1_pow);
        }
        alphas_1.push(tr.squeeze_ef(b, true));
        r1_pairs.push([pair[0], pair[1]]);
    }
    let (cap2_a, cap2_b) = witness_cap_vec(b, &proof.cap2, k.mask110);
    for i in 0..cap2_a.len() {
        tr.absorb_efs(b, &[cap2_a[i], cap2_b[i]]);
    }
    let z_ood_1 = tr.squeeze_ef(b, true);
    tr.absorb_ef(b, y_ood_1);
    if cfg.query_pow[1] > 0 {
        tr.check_pow(b, k, cfg.query_pow[1], proof.q1_pow);
    }
    let q1_lanes = tr.squeeze_indices(b, geoms[1].q);
    let gamma_1 = tr.squeeze_ef(b, true);

    // Round 2 SC + a_final + Q2 + gamma_2 + Final SC
    let r2_flat: Vec<EF> = proof.r2_sc.iter().flat_map(|p| *p).collect();
    let r2_ws = witness_efs_batch_fan2(b, &r2_flat);
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    let mut r2_pairs = Vec::with_capacity(geoms[2].k);
    for s in 0..geoms[2].k {
        let pair = &r2_ws[2 * s..2 * s + 2];
        tr.absorb_efs(b, pair);
        if s == 0 && cfg.fold_pow[2] > 0 {
            tr.check_pow(b, k, cfg.fold_pow[2], proof.r2_pow);
        }
        alphas_2.push(tr.squeeze_ef(b, true));
        r2_pairs.push([pair[0], pair[1]]);
    }
    let a_final_ws = witness_efs_batch_fan2(b, &proof.a_final);
    tr.absorb_efs(b, &a_final_ws);
    if cfg.query_pow[2] > 0 {
        tr.check_pow(b, k, cfg.query_pow[2], proof.q2_pow);
    }
    let q2_lanes = tr.squeeze_indices(b, geoms[2].q);
    let gamma_2 = tr.squeeze_ef(b, true);

    let fin_flat: Vec<EF> = proof.fin_sc.iter().flat_map(|p| *p).collect();
    let fin_ws = witness_efs_batch_fan2(b, &fin_flat);
    let mut alphas_fin = Vec::with_capacity(m_final);
    let mut fin_pairs = Vec::with_capacity(m_final);
    for s in 0..m_final {
        let pair = &fin_ws[2 * s..2 * s + 2];
        tr.absorb_efs(b, pair);
        alphas_fin.push(tr.squeeze_ef(b, true));
        fin_pairs.push([pair[0], pair[1]]);
    }
    b.end_sponge();
    let r_after_tr = b.used_rows();

    // ==================== 5. `L1_PLONK` AIR + 4-Frac Leaf Zerocheck Terminal ====================
    let eq_tau_val = c_eval_eq_precomp(b, &two_rzc_m1, &om_rzc, &tau_zc);
    let eq_leaf_val = c_eval_eq_precomp(b, &two_rzc_m1, &om_rzc, &r_leaf);
    let (air_eval, leaf_comb) = c_eval_l1p_air_and_leaf(
        b, &r_zc, &w_eval, &w_next_eval, &p_eval, alpha_air, beta_lu, gamma_lu, lam_gkr, k,
    );
    let t_air = b.ef_mul(eq_tau_val, air_eval);
    let t_leaf = b.ef_mul(eq_leaf_val, leaf_comb);
    b.assert_ef_fma_eq(kappa, t_leaf, t_air, zc_claim);
    let r_after_air = b.used_rows();

    // ==================== 6. Capped 3-ary WHIR Trees (Tree_w + Tree_pre, Tree 1, Tree 2) ====================
    let mut z_full = Vec::with_capacity(m_w);
    z_full.extend_from_slice(&alphas_0);
    z_full.extend_from_slice(&alphas_1);
    z_full.extend_from_slice(&alphas_2);
    z_full.extend_from_slice(&alphas_fin);

    let cap_w_comp = CapPrecomp::new(b, &cap_w_a, &cap_w_b, Some(&k.y_cap[0]));
    let cap1_comp = CapPrecomp::new(b, &cap1_a, &cap1_b, Some(&k.y_cap[1]));
    let cap2_comp = CapPrecomp::new(b, &cap2_a, &cap2_b, Some(&k.y_cap[2]));

    let total_q = geoms[0].q + geoms[1].q + geoms[2].q;
    let mut cap_sel_vals = Vec::with_capacity(total_q);
    let mut uj_vals = Vec::with_capacity(total_q);
    for (t_i, lanes) in [(0usize, &q0_lanes), (1usize, &q1_lanes), (2usize, &q2_lanes)] {
        let g = geoms[t_i];
        let mut p3 = 1usize;
        for _ in 0..g.path_depth { p3 *= 3; }
        let w_t = F::two_adic_generator(g.log_n);
        let shift_k = 1u64 << g.k;
        for &lw in lanes {
            let idx = (b.val_f(lw).0 & ((1u64 << g.tree_h) - 1)) as usize;
            let cap_idx = idx / p3;
            debug_assert!(cap_idx < g.cap_len);
            let sel = if g.cap_len == 4 {
                EF([
                    if (cap_idx & 1) != 0 { F::ONE } else { F::ZERO },
                    F::ZERO,
                    if ((cap_idx >> 1) & 1) != 0 { F::ONE } else { F::ZERO },
                ])
            } else {
                EF([
                    if (cap_idx & 1) != 0 { F::ONE } else { F::ZERO },
                    if ((cap_idx >> 1) & 1) != 0 { F::ONE } else { F::ZERO },
                    if ((cap_idx >> 2) & 1) != 0 { F::ONE } else { F::ZERO },
                ])
            };
            cap_sel_vals.push(sel);
            uj_vals.push(EF::from_base(w_t.pow((idx as u64) * shift_k)));
        }
    }
    let cap_sel_ws = witness_efs_promoted(b, &cap_sel_vals);
    let uj_ws = witness_efs_promoted(b, &uj_vals);
    let t0_sel = &cap_sel_ws[0..geoms[0].q];
    let t1_sel = &cap_sel_ws[geoms[0].q..geoms[0].q + geoms[1].q];
    let t2_sel = &cap_sel_ws[geoms[0].q + geoms[1].q..];
    let t0_uj = &uj_ws[0..geoms[0].q];
    let t1_uj = &uj_ws[geoms[0].q..geoms[0].q + geoms[1].q];
    let t2_uj = &uj_ws[geoms[0].q + geoms[1].q..];

    let t0_upows = c_pow_vec_batch3(b, t0_uj, geoms[0].m_next);
    let t1_upows = c_pow_vec_batch3(b, t1_uj, geoms[1].m_next);
    let t2_upows = c_pow_vec_batch3(b, t2_uj, m_final);

    let mut idx_merkle_pairs: Vec<(Wire3, Wire3, usize)> = Vec::with_capacity(total_q);

    // --- Round 0: `Tree_w` (32 base F, `k=5`) + `Tree_pre` (8 base F, `k=3`, shared trits & cap bits!) ---
    let z_suf_0 = &z_full[geoms[0].k..];
    let two_z0_m1: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z0: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    // `scale_pre_rel = (32 / 8) * beta_pre * (1 - a0[3]) * (1 - a0[4]) = 4 * beta_pre * (1 - a0[3]) * (1 - a0[4])`
    // so `combined_unscaled_32 = fw_unscaled + scale_pre_rel * fp_unscaled` -> ONE single `inv32` at the end!
    let om_a3 = b.ef_sub(b.one, alphas_0[3]);
    let om_a4 = b.ef_sub(b.one, alphas_0[4]);
    let sp0 = b.ef_mul(om_a3, om_a4);
    let sp1 = b.ef_mul(beta_pre, sp0);
    let scale_pre_x4 = b.ef_mul(sp1, k.f4);

    let mut sum_s0_unscaled = b.zero;
    let mut sum_w0 = b.zero;
    let mut gp0 = b.ef_mul(gamma_0, gamma_0);

    for j in 0..geoms[0].q {
        let op_w = &proof.t0_w_openings[j];
        let op_p = &proof.t0_p_openings[j];
        let leaf_idx_val = (b.val_f(q0_lanes[j]).0 & ((1u64 << geoms[0].tree_h) - 1)) as usize;

        // 1. Tree_w leaf hash (32 base F = 3 RATE=11 perms)
        let mut leaf_chunks = Vec::with_capacity(3);
        for c_i in 0..3 {
            let off = c_i * RATE;
            let get = |pos: usize| if pos < 32 { op_w.leaf[pos] } else { F::ZERO };
            let arr = if c_i < 2 {
                [
                    [get(off), get(off + 1), get(off + 2)],
                    [get(off + 3), get(off + 4), get(off + 5)],
                    [get(off + 6), get(off + 7), get(off + 8)],
                    [get(off + 9), get(off + 10), F::ZERO],
                ]
            } else {
                [
                    [get(off), get(off + 1), get(off + 2)],
                    [get(off + 9), F::ZERO, F::ZERO],
                    [get(off + 6), get(off + 7), get(off + 8)],
                    [get(off + 3), get(off + 4), get(off + 5)],
                ]
            };
            let mut ws = b.witness3_batch4(arr);
            if c_i < 2 {
                ws[1] = b.promote(ws[1]);
                ws[2] = b.promote(ws[2]);
            } else {
                let p3_masked = b.lane_fma(ws[1], k.mask100, b.zero);
                let p1_fan2 = ws[3];
                ws[1] = p1_fan2;
                ws[2] = b.promote(ws[2]);
                ws[3] = p3_masked;
            }
            leaf_chunks.push(ws);
        }
        b.dm_io_hi_reset(k.dom_leaf_32, b.zero);
        for c_i in 0..3 {
            b.dm_io_lo(true, leaf_chunks[c_i]);
            b.dm_permute_body();
        }
        let (ld_w_a, ld_w_b) = b.dm_add(b.zero, b.zero);

        let (idx_w, y_base_inv, cap_bits, h1_w_wires) = c_verify_merkle3_to_cap(
            b,
            ld_w_a,
            ld_w_b,
            &cap_w_comp,
            leaf_idx_val,
            &op_w.sibs,
            &k.t_wm1[0],
            &k.t_idx_c[0],
            k.t_idx_off[0],
            k.t_p3_vec[0],
            t0_sel[j],
            k,
            true,
        );
        idx_merkle_pairs.push((q0_lanes[j], idx_w, 0));

        // 2. Tree_pre leaf hash (8 base F = 1 single RATE=11 perm!) + shared-trit Merkle3 + shared-bit cap mux!
        let p_ws = b.witness3_batch4([
            [op_p.leaf[0], op_p.leaf[1], op_p.leaf[2]],
            [op_p.leaf[6], op_p.leaf[7], F::ZERO],
            [F::ZERO; 3],
            [op_p.leaf[3], op_p.leaf[4], op_p.leaf[5]],
        ]);
        let lp0 = p_ws[0]; // +2 (dm_io_lo + unpack3)
        let lp1 = p_ws[3]; // +2 (dm_io_lo + unpack3)
        let lp2 = b.lane_fma(p_ws[1], k.mask110, b.zero); // lane 2 guaranteed == 0!
        b.dm_io_hi_reset(k.dom_leaf_8, b.zero);
        b.dm_io_lo(true, [lp0, lp1, lp2, b.zero]);
        b.dm_permute_body();
        let (ld_p_a, ld_p_b) = b.dm_add(b.zero, b.zero);

        let (cur_p_a, cur_p_b) = c_merkle3_bottom_path_shared_trits(
            b, ld_p_a, ld_p_b, leaf_idx_val, &op_p.sibs, &h1_w_wires, k,
        );
        c_verify_cap_only_pre(b, cur_p_a, cur_p_b, &cap_pre_comp, cap_bits);

        // 3. Unpack & butterfly-fold BOTH `leaf_w` (`k=5`) and `leaf_p` (`k=3`, `y_pre = y_w^4`!)
        let mut leaf_w_ws = Vec::with_capacity(32);
        for c_i in 0..3 {
            for slot in 0..4 {
                if c_i == 2 && slot == 3 {
                    leaf_w_ws.push(leaf_chunks[2][3]);
                } else {
                    let [u0, u1, u2] = b.unpack3(leaf_chunks[c_i][slot]);
                    let take = if slot < 3 { 3 } else { 2 };
                    let arr = [u0, u1, u2];
                    for t in 0..take {
                        if leaf_w_ws.len() < 32 {
                            leaf_w_ws.push(arr[t]);
                        }
                    }
                }
            }
        }
        let (fw_unscaled, y_last) = c_fold_leaf_bf_unscaled(b, &leaf_w_ws, y_base_inv, &alphas_0, k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t0_uj[j], b.zero, b.one);

        let [pu0, pu1, pu2] = b.unpack3(lp0);
        let [pu3, pu4, pu5] = b.unpack3(lp1);
        let [pu6, pu7, _] = b.unpack3(lp2);
        let leaf_p_ws = [pu0, pu1, pu2, pu3, pu4, pu5, pu6, pu7];
        // `log_n_pre = log_n_w - 2` => `w_{N_pre}^{-idx} = (w_{N_w}^{-idx})^4`!
        let y_w2 = b.ef_mul(y_base_inv, y_base_inv);
        let y_pre_inv = b.ef_mul(y_w2, y_w2);
        let (fp_unscaled, _) = c_fold_leaf_bf_unscaled(b, &leaf_p_ws, y_pre_inv, &alphas_0[0..3], k);

        let comb_unscaled = b.ef_fma(scale_pre_x4, fp_unscaled, fw_unscaled);
        let eq_u = c_eval_eq_precomp(b, &two_z0_m1, &om_z0, &t0_upows[j]);
        sum_s0_unscaled = b.ef_fma(gp0, comb_unscaled, sum_s0_unscaled);
        sum_w0 = b.ef_fma(gp0, eq_u, sum_w0);
        if j + 1 < geoms[0].q {
            gp0 = b.ef_mul(gp0, gamma_0);
        }
    }
    let ood0_pows = c_pow_vec(b, z_ood_0, geoms[0].m_next);
    let eq_ood0 = c_eval_eq_precomp(b, &two_z0_m1, &om_z0, &ood0_pows);
    let w_extra_0 = b.ef_fma(gamma_0, eq_ood0, sum_w0);
    let wc_ood0 = b.ef_fma(gamma_0, y_ood_0, whir_claim);
    whir_claim = b.ef_fma(sum_s0_unscaled, k.inv32, wc_ood0);
    let r_after_t0 = b.used_rows();

    // Round 1 SC (`K1 = 4`)
    for s in 0..geoms[1].k {
        whir_claim = c_sc_step(b, whir_claim, &r1_pairs[s], alphas_1[s], k.neg2);
    }

    // --- Round 1: Tree 1 (`k=4`, `16` EFs = 6 `RATE_EF=9` perms) ---
    let z_suf_1 = &z_full[geoms[0].k + geoms[1].k..];
    let two_z1_m1: Vec<Wire3> = z_suf_1.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z1: Vec<Wire3> = z_suf_1.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s1_unscaled = b.zero;
    let mut sum_w1 = b.zero;
    let mut gp1 = b.ef_mul(gamma_1, gamma_1);

    for j in 0..geoms[1].q {
        let op = &proof.t1_openings[j];
        let leaf_idx_val = (b.val_f(q1_lanes[j]).0 & ((1u64 << geoms[1].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(b, &op.leaf);
        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_48, z);
        for c_i in 0..5 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[15], z, z, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv, _, _) = c_verify_merkle3_to_cap(
            b,
            ld_a,
            ld_b,
            &cap1_comp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[1],
            &k.t_idx_c[1],
            k.t_idx_off[1],
            k.t_p3_vec[1],
            t1_sel[j],
            k,
            false,
        );
        idx_merkle_pairs.push((q1_lanes[j], idx_w, 1));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(b, &leaf_ws, y_base_inv, &alphas_1, k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t1_uj[j], b.zero, b.one);
        let eq_u = c_eval_eq_precomp(b, &two_z1_m1, &om_z1, &t1_upows[j]);

        sum_s1_unscaled = b.ef_fma(gp1, fv_unscaled, sum_s1_unscaled);
        sum_w1 = b.ef_fma(gp1, eq_u, sum_w1);
        if j + 1 < geoms[1].q {
            gp1 = b.ef_mul(gp1, gamma_1);
        }
    }
    let ood1_pows = c_pow_vec(b, z_ood_1, geoms[1].m_next);
    let eq_ood1 = c_eval_eq_precomp(b, &two_z1_m1, &om_z1, &ood1_pows);
    let w_extra_1 = b.ef_fma(gamma_1, eq_ood1, sum_w1);
    let wc_ood1 = b.ef_fma(gamma_1, y_ood_1, whir_claim);
    whir_claim = b.ef_fma(sum_s1_unscaled, k.inv16, wc_ood1);
    let r_after_t1 = b.used_rows();

    // Round 2 SC (`K2 = 4`)
    for s in 0..geoms[2].k {
        whir_claim = c_sc_step(b, whir_claim, &r2_pairs[s], alphas_2[s], k.neg2);
    }

    // --- Round 2: Tree 2 (`k=4`, `16` EFs = 6 `RATE_EF=9` perms) ---
    let two_z2_m1: Vec<Wire3> = alphas_fin.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z2: Vec<Wire3> = alphas_fin.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s2_unscaled = b.zero;
    let mut sum_w2 = b.zero;
    let mut gp2 = gamma_2;

    for j in 0..geoms[2].q {
        let op = &proof.t2_openings[j];
        let leaf_idx_val = (b.val_f(q2_lanes[j]).0 & ((1u64 << geoms[2].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(b, &op.leaf);
        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_48, z);
        for c_i in 0..5 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[15], z, z, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv, _, _) = c_verify_merkle3_to_cap(
            b,
            ld_a,
            ld_b,
            &cap2_comp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[2],
            &k.t_idx_c[2],
            k.t_idx_off[2],
            k.t_p3_vec[2],
            t2_sel[j],
            k,
            false,
        );
        idx_merkle_pairs.push((q2_lanes[j], idx_w, 2));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(b, &leaf_ws, y_base_inv, &alphas_2, k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t2_uj[j], b.zero, b.one);
        let eq_u = c_eval_eq_precomp(b, &two_z2_m1, &om_z2, &t2_upows[j]);

        sum_s2_unscaled = b.ef_fma(gp2, fv_unscaled, sum_s2_unscaled);
        sum_w2 = b.ef_fma(gp2, eq_u, sum_w2);
        if j + 1 < geoms[2].q {
            gp2 = b.ef_mul(gp2, gamma_2);
        }
    }
    b.end_sponge();

    // Final Sumcheck + `eval_w0_l1p` + terminal WHIR equation
    whir_claim = b.ef_fma(sum_s2_unscaled, k.inv16, whir_claim);
    for s in 0..m_final {
        whir_claim = c_sc_step(b, whir_claim, &fin_pairs[s], alphas_fin[s], k.neg2);
    }

    let z_col = &z_full[0..L1P_LOG_COLS_W];
    let z_row = &z_full[L1P_LOG_COLS_W..m_w];
    let one = b.one;
    let mut w_col_g = one;
    let mut gp_c = gamma_col;
    for bit in 0..L1P_LOG_COLS_W {
        let gp_m1 = b.ef_sub(gp_c, one);
        let fac = b.ef_fma(z_col[bit], gp_m1, one);
        w_col_g = if bit == 0 { fac } else { b.ef_mul(w_col_g, fac) };
        if bit + 1 < L1P_LOG_COLS_W {
            gp_c = b.ef_mul(gp_c, gp_c);
        }
    }
    let mut w_col_b = b.ef_sub(one, z_col[L1P_LOG_NEXT_W]);
    let mut bp_c = beta_sh;
    for bit in 0..L1P_LOG_NEXT_W {
        let bp_m1 = b.ef_sub(bp_c, one);
        let fac = b.ef_fma(z_col[bit], bp_m1, one);
        w_col_b = b.ef_mul(w_col_b, fac);
        if bit + 1 < L1P_LOG_NEXT_W {
            bp_c = b.ef_mul(bp_c, bp_c);
        }
    }
    let eq_r_z = c_eval_eq_precomp(b, &two_rzc_m1, &om_rzc, z_row);
    let two_rsh_m1: Vec<Wire3> = r_sh.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let eq_rp_z = c_eval_eq_precomp(b, &two_rsh_m1, &om_rsh, z_row);
    let t_w1 = b.ef_mul(eq_r_z, w_col_g);
    let t_w2 = b.ef_mul(eq_rp_z, w_col_b);
    let w0_val = b.ef_fma(eta, t_w2, t_w1);

    let w_01 = b.ef_add(w0_val, w_extra_0);
    let w_012 = b.ef_add(w_01, w_extra_1);
    let w_final = b.ef_add(w_012, sum_w2);
    let f_fin = c_eval_mono_mle(b, &a_final_ws, &alphas_fin);
    b.assert_ef_fma_eq(w_final, f_fin, b.zero, whir_claim);
    let r_after_t2 = b.used_rows();

    // ==================== 7. Phase 5: Wrap-Free PoW + Query Index Checks ====================
    struct PowLimbs {
        st0_w: Wire3,
        sc_w: Wire3,
        max_hi_w: Wire3,
        n_limbs: usize,
        hi_limbs: Vec<Wire3>,
        diff_limbs: Vec<Wire3>,
        pow_idx: usize,
    }
    let mut pow_batch = Vec::with_capacity(tr.deferred_pows.len());
    for (st0_w, bits) in tr.deferred_pows {
        let st0_val = b.val_f(st0_w).0;
        if (st0_val & ((1u64 << bits) - 1)) != 0 {
            return Err(format!("IVC_PLONK PoW check failed (bits={})", bits));
        }
        let pow_idx = k.pow_scales.iter().position(|(bt, _, _, _, _, _)| *bt == bits).unwrap();
        let (_, sc_w, max_hi, max_hi_w, ref limb_scales, _) = k.pow_scales[pow_idx];
        let hi_val = st0_val >> bits;
        let diff_val = max_hi - hi_val;
        let n_limbs = limb_scales.len();
        let hi_limbs = (0..n_limbs).map(|l| b.witness_u11((hi_val >> (11 * l)) & 0x7ff)).collect();
        let diff_limbs = (0..n_limbs).map(|l| b.witness_u11((diff_val >> (11 * l)) & 0x7ff)).collect();
        pow_batch.push(PowLimbs { st0_w, sc_w, max_hi_w, n_limbs, hi_limbs, diff_limbs, pow_idx });
    }

    struct QueryLimbs {
        lane_w: Wire3,
        idx_w: Wire3,
        tree_i: usize,
        idx_l0: Wire3,
        idx_l1: Wire3,
        idx_l2: Option<Wire3>,
        q0: Wire3,
        q1: Wire3,
        q2: Wire3,
        q3: Wire3,
    }
    let mut q_batch = Vec::with_capacity(idx_merkle_pairs.len());
    for (lane_w, idx_w, tree_i) in idx_merkle_pairs {
        let tree_h = geoms[tree_i].tree_h;
        let lane_val = b.val_f(lane_w).0;
        let idx_val = b.val_f(idx_w).0;
        let mask = (1u64 << tree_h) - 1;
        if idx_val != (lane_val & mask) {
            return Err(format!("IVC_PLONK query idx mismatch: {} != {}", idx_val, lane_val & mask));
        }
        let top_val = lane_val >> tree_h;
        let hi_q_val = top_val >> 11;
        if hi_q_val == k.max_hi_q_u64[tree_i] {
            return Err("wrap-free query lane top guard triggered".into());
        }
        let idx_l0 = b.witness_u11(idx_val & 0x7ff);
        let idx_l1 = b.witness_u11((idx_val >> 11) & 0x7ff);
        let idx_l2 = if tree_h > 22 { Some(b.witness_u11(idx_val >> 22)) } else { None };
        let q0 = b.witness_u11(top_val & 0x7ff);
        let q1 = b.witness_u11((top_val >> 11) & 0x7ff);
        let q2 = b.witness_u11((top_val >> 22) & 0x7ff);
        let q3 = b.witness_u11(top_val >> 33);
        q_batch.push(QueryLimbs { lane_w, idx_w, tree_i, idx_l0, idx_l1, idx_l2, q0, q1, q2, q3 });
    }

    let mut rem_checks = Vec::with_capacity(total_q * 2 + 8);
    for pb in &pow_batch {
        let (_, _, _, _, ref limb_scales, opt_top_max) = k.pow_scales[pb.pow_idx];
        let mut hi_recon = pb.hi_limbs[0];
        for l in 1..pb.n_limbs {
            hi_recon = b.ef_fma(pb.hi_limbs[l], limb_scales[l], hi_recon);
        }
        b.assert_ef_fma_eq(hi_recon, pb.sc_w, b.zero, pb.st0_w);
        let mut acc_p = b.ef_add(hi_recon, pb.diff_limbs[0]);
        for l in 1..pb.n_limbs - 1 {
            acc_p = b.ef_fma(pb.diff_limbs[l], limb_scales[l], acc_p);
        }
        if pb.n_limbs > 1 {
            let last = pb.n_limbs - 1;
            b.assert_ef_fma_eq(pb.diff_limbs[last], limb_scales[last], acc_p, pb.max_hi_w);
        } else {
            b.assert_eq(acc_p, pb.max_hi_w);
        }
        // Critic 2 M2 wrap-free top limb bound for 6-limb dev PoW (`bits <= 8`):
        if let Some(top_max_w) = opt_top_max {
            rem_checks.push(b.ef_sub(top_max_w, pb.hi_limbs[5]));
            rem_checks.push(b.ef_sub(top_max_w, pb.diff_limbs[5]));
        }
    }

    let mut hi_prod = b.one;
    for (qi, qb) in q_batch.iter().enumerate() {
        let th = geoms[qb.tree_i].tree_h;
        if let Some(l2) = qb.idx_l2 {
            let lo22 = b.ef_fma(qb.idx_l1, k.pow2_11, qb.idx_l0);
            b.assert_ef_fma_eq(l2, k.pow2_22, lo22, qb.idx_w);
            rem_checks.push(b.ef_sub(k.idx_l2_max_w[qb.tree_i], l2));
        } else {
            b.assert_ef_fma_eq(qb.idx_l1, k.pow2_11, qb.idx_l0, qb.idx_w);
            if th < 22 {
                rem_checks.push(b.ef_sub(k.idx_l1_max_w[qb.tree_i], qb.idx_l1));
            }
        }
        let q12 = b.ef_fma(qb.q2, k.pow2_11, qb.q1);
        let hi_q = b.ef_fma(qb.q3, k.pow2_22, q12);
        rem_checks.push(b.ef_sub(k.q3_max_w[qb.tree_i], qb.q3));

        let top_w = b.ef_fma(hi_q, k.pow2_11, qb.q0);
        b.assert_ef_fma_eq(top_w, k.top_scales[qb.tree_i], qb.idx_w, qb.lane_w);

        let d_hi = b.ef_sub(hi_q, k.max_hi_q_w[qb.tree_i]);
        hi_prod = if qi == 0 { d_hi } else { b.ef_mul(hi_prod, d_hi) };
    }
    let inv_hi_prod = b.witness_ef(b.val_ef(hi_prod).inv());
    b.assert_ef_fma_eq(hi_prod, inv_hi_prod, b.zero, b.one);

    for rem_w in rem_checks {
        b.range_u11_check_wire(rem_w);
    }
    let r_after_p5 = b.used_rows();
    if std::env::var_os("IVC_PLONK_VERBOSE").is_some() {
        eprintln!(
            "[compile_verify_ivc_plonk {}] tr={} air={} t0={} t1={} t2={} p5={} total={}",
            profile.name,
            r_after_tr,
            r_after_air - r_after_tr,
            r_after_t0 - r_after_air,
            r_after_t1 - r_after_t0,
            r_after_t2 - r_after_t1,
            r_after_p5 - r_after_t2,
            r_after_p5,
        );
    }

    Ok(VerifiedIvcChild { rt_pre_a, rt_pre_b })
}

// ========================================================================= `NodeStatement` Hashing & Chaining Helpers

/// Hash a `14`-EF `NodeStatement` via `5` `RATE_EF=9` `DM-GL16` perms matching `NodeStatement::hash()`!
pub fn c_hash_node_statement(
    b: &mut L1PlonkBuilder,
    st: &[Wire3; NODE_STMT_EFS],
    dom_leaf_42: Wire3,
) -> (Wire3, Wire3) {
    let z = b.zero;
    b.dm_io_hi_reset(dom_leaf_42, z);
    for c_i in 0..4 {
        b.dm_io_lo(true, [st[3 * c_i], st[3 * c_i + 1], st[3 * c_i + 2], z]);
        b.dm_permute_body();
    }
    b.dm_io_lo(true, [st[12], st[13], z, z]);
    b.dm_permute_body();
    let res = b.dm_add(z, z);
    b.end_sponge();
    res
}

/// Unpack a `(dig_a, dig_b)` digest into `16` promoted base-F `pub_w` wires `[d0..d4, 0..0]`.
fn unpack_digest5_to_pub16(b: &mut L1PlonkBuilder, dig_a: Wire3, dig_b: Wire3) -> [Wire3; 16] {
    let ds = unpack_digest5_promoted(b, dig_a, dig_b);
    let mut out = [b.zero; 16];
    out[0..5].copy_from_slice(&ds);
    out
}

/// Unpack a `(dig_a, dig_b)` into 5 base-F wires, promoting slots 0 & 1 so each can be used arbitrarily.
fn unpack_digest5_promoted(b: &mut L1PlonkBuilder, dig_a: Wire3, dig_b: Wire3) -> [Wire3; 5] {
    let [d0, d1, d2] = b.unpack3(dig_a);
    let [d3, d4, d5] = b.unpack3(dig_b);
    b.assert_zero(d5);
    [b.promote(d0), b.promote(d1), d2, b.promote(d3), b.promote(d4)]
}

/// Witness a `NodeStatement` as `14` promoted `Wire3`s and enforce structural domain/padding invariants:
/// - `st[11][2] == DOMAIN_IVC_NODE`
/// - `st[13][2] == 0`
/// - `halted_in = st[1][2] ∈ {0,1}`, `halted_out = st[3][2] ∈ {0,1}`.
pub struct CircuitNodeStmt {
    pub efs: [Wire3; NODE_STMT_EFS],
    pub halted_in: Wire3,
    pub halted_out: Wire3,
    pub exit_code_in: Wire3,
    pub exit_code_out: Wire3,
    pub n_pub_in: Wire3,
    pub n_pub_out: Wire3,
    pub state_in_b_only: Wire3,  // [state_in[3], state_in[4], 0]
    pub state_out_b_only: Wire3, // [state_out[3], state_out[4], 0]
    pub v_self_b_only: Wire3,    // [v_self[3], v_self[4], 0]
    pub io_in_b_only: Wire3,     // [io_in[3], io_in[4], 0]
    pub ctx3: Wire3,
}

pub fn witness_and_check_node_stmt(
    b: &mut L1PlonkBuilder,
    stmt: &NodeStatement,
    dom_ivc_node: Wire3,
    mask110: Wire3,
) -> CircuitNodeStmt {
    let efs_raw = witness_efs_promoted(b, &stmt.to_efs());
    let efs: [Wire3; NODE_STMT_EFS] = efs_raw.try_into().unwrap();

    // Unpack packed lane-2 metadata fields & enforce domain/padding/bools!
    let [_, _, halted_in] = b.unpack3(efs[1]);
    let [_, _, halted_out] = b.unpack3(efs[3]);
    let [_, _, exit_code_in] = b.unpack3(efs[5]);
    let [_, _, exit_code_out] = b.unpack3(efs[7]);
    let [ctx3_r, n_pub_in_r, n_pub_out] = b.unpack3(efs[9]);
    let ctx3 = b.promote(ctx3_r);
    let n_pub_in = b.promote(n_pub_in_r);
    let [_, _, dom_slot] = b.unpack3(efs[11]);
    let [_, _, pad_slot] = b.unpack3(efs[13]);

    b.assert_eq(dom_slot, dom_ivc_node);
    b.assert_zero(pad_slot);
    b.assert_bool3(halted_in);
    b.assert_bool3(halted_out);

    let state_in_b_only = b.lane_fma(efs[1], mask110, b.zero);
    let state_out_b_only = b.lane_fma(efs[3], mask110, b.zero);
    let v_self_b_only = b.lane_fma(efs[7], mask110, b.zero);
    let io_in_b_only = b.lane_fma(efs[11], mask110, b.zero);

    CircuitNodeStmt {
        efs,
        halted_in,
        halted_out,
        exit_code_in,
        exit_code_out,
        n_pub_in,
        n_pub_out,
        state_in_b_only,
        state_out_b_only,
        v_self_b_only,
        io_in_b_only,
        ctx3,
    }
}

/// Enforce chaining equalities & `WRITE_OUT` uniqueness between `L` and `R`, returning the
/// merged parent `[Wire3; 14]` with `(v_self_a, v_self_b)`!
pub fn c_merge_node_stmts(
    b: &mut L1PlonkBuilder,
    left: &CircuitNodeStmt,
    right: &CircuitNodeStmt,
    v_self_a: Wire3,
    v_self_b_only: Wire3, // [v_self[3], v_self[4], 0]
    dom_ivc_node: Wire3,
    mask110: Wire3,
) -> [Wire3; NODE_STMT_EFS] {
    let one = b.one;
    let z = b.zero;
    let ex2 = b.ef_x2;

    // 1. State chaining: `L.state_out == R.state_in` & `L.halted_out == R.halted_in`
    b.assert_eq(left.efs[2], right.efs[0]);
    b.assert_eq(left.efs[3], right.efs[1]);

    // 2. Program & exit-code chaining: `L.elf_boot_hash == R.elf_boot_hash`, `L.exit_code_out == R.exit_code_in`
    b.assert_eq(left.efs[4], right.efs[4]);
    let l_elf_b = b.lane_fma(left.efs[5], mask110, z);
    let r_elf_b = b.lane_fma(right.efs[5], mask110, z);
    b.assert_eq(l_elf_b, r_elf_b);
    b.assert_eq(left.exit_code_out, right.exit_code_in);

    // 3. Context & `io_in` chaining: `L.ctx == R.ctx`, `L.n_pub_in == R.n_pub_in`, `L.io_in_empty == R.io_in_empty`
    b.assert_eq(left.efs[8], right.efs[8]);
    b.assert_eq(left.ctx3, right.ctx3);
    b.assert_eq(left.n_pub_in, right.n_pub_in);
    b.assert_eq(left.efs[10], right.efs[10]);
    b.assert_eq(left.efs[11], right.efs[11]);

    // 4. `WRITE_OUT` uniqueness:
    //    `l_edge = (1 - L.halted_in) * L.halted_out`, `r_edge = (1 - R.halted_in) * R.halted_out`
    let om_lhi = b.ef_sub(one, left.halted_in);
    let l_edge = b.ef_mul(om_lhi, left.halted_out);
    let om_rhi = b.ef_sub(one, right.halted_in);
    let r_edge = b.ef_mul(om_rhi, right.halted_out);
    b.assert_ef_fma_eq(l_edge, r_edge, z, z); // cannot halt twice!
    let om_ledge = b.ef_sub(one, l_edge);

    // If `l_edge == 1`: `R.n_pub_out == 0` and `R.io_out == R.io_in_empty`
    b.assert_ef_fma_eq(l_edge, right.n_pub_out, z, z);
    let d_rio_a = b.ef_sub(right.efs[12], right.efs[10]);
    let d_rio_b = b.ef_sub(right.efs[13], right.io_in_b_only);
    b.assert_ef_fma_eq(l_edge, d_rio_a, z, z);
    b.assert_ef_fma_eq(l_edge, d_rio_b, z, z);

    // If `l_edge == 0`: `L.n_pub_out == 0` and `L.io_out == L.io_in_empty`
    b.assert_ef_fma_eq(om_ledge, left.n_pub_out, z, z);
    let d_lio_a = b.ef_sub(left.efs[12], left.efs[10]);
    let d_lio_b = b.ef_sub(left.efs[13], left.io_in_b_only);
    b.assert_ef_fma_eq(om_ledge, d_lio_a, z, z);
    b.assert_ef_fma_eq(om_ledge, d_lio_b, z, z);

    // Parent `(io_out, n_pub_out) = l_edge ? (L.io_out, L.n_pub_out) : (R.io_out, R.n_pub_out)`
    let d_out_a = b.ef_sub(left.efs[12], right.efs[12]);
    let p_io_out_a = b.ef_fma(l_edge, d_out_a, right.efs[12]);
    let d_out_b = b.ef_sub(left.efs[13], right.efs[13]);
    let p_io_out_b = b.ef_fma(l_edge, d_out_b, right.efs[13]);
    let d_npub = b.ef_sub(left.n_pub_out, right.n_pub_out);
    let p_n_pub_out = b.ef_fma(l_edge, d_npub, right.n_pub_out);

    let p_efs7 = b.ef_fma(right.exit_code_out, ex2, v_self_b_only);
    let p_efs9 = b.pack3(left.ctx3, left.n_pub_in, p_n_pub_out);
    let _ = dom_ivc_node;

    [
        left.efs[0],
        left.efs[1],
        right.efs[2],
        right.efs[3],
        left.efs[4],
        left.efs[5],
        v_self_a,
        p_efs7,
        left.efs[8],
        p_efs9,
        left.efs[10],
        left.efs[11],
        p_io_out_a,
        p_io_out_b,
    ]
}

// ========================================================================= Top-Level Circuit 1: `IVC_NODE2` (`128K`)

/// Compile **`IVC_NODE2`** (`log_rows = 17`, `P128K`): verifies `2 × P128K` children `[L, R]`,
/// pins `RT_PRE_LEAF2` as a compile-time constant, enforces inductive `v_self_rt_pre` pinning on
/// BOTH children, chains `(state, boot, ctx, io_in, halted, exit_code, WRITE_OUT)`, and emits
/// `parent_stmt.hash()[0..5]` in `pub_words[0..5]` (`pub_words[5..16] = 0`).
pub fn build_ivc_node2_trace(
    rt_pre_leaf2: Digest5,
    v_self_rt_pre: Digest5,
    left_proof: &IvcPlonkProof,
    left_stmt: &NodeStatement,
    left_is_leaf: bool,
    right_proof: &IvcPlonkProof,
    right_stmt: &NodeStatement,
    right_is_leaf: bool,
    child_cfg: IvcPlonkWhirConfig,
) -> Result<(L1PlonkTrace, NodeStatement), String> {
    assert_eq!(child_cfg.profile, IvcPlonkProfile::P128K);
    let parent_stmt = NodeStatement::merge(left_stmt, right_stmt, v_self_rt_pre)?;
    let pub_words = parent_stmt.to_node_pub_words();

    let mut b = L1PlonkBuilder::new_with_log_rows(IvcPlonkProfile::P128K.log_rows, pub_words);
    let k = IvcPlonkVerConsts::new(&mut b, child_cfg, true);

    // Static constants baked into `Tree_pre` (`RT_PRE_NODE2`!):
    let rt_leaf2_a = b.const3([rt_pre_leaf2[0], rt_pre_leaf2[1], rt_pre_leaf2[2]]);
    let rt_leaf2_b = b.const3([rt_pre_leaf2[3], rt_pre_leaf2[4], F::ZERO]);
    let dom_ivc_node = b.const_f(DOMAIN_IVC_NODE);

    // Consume `pub_words[0..16]` via `TAG_PUB`
    let pub_out_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));

    // Witness `v_self_rt_pre` (masked lane 2 == 0) + `(is_leaf_l, is_leaf_r)` in ONE `WIT4`!
    let vs_ws = b.witness3_batch4([
        [v_self_rt_pre[0], v_self_rt_pre[1], v_self_rt_pre[2]],
        [v_self_rt_pre[3], v_self_rt_pre[4], F::ZERO],
        [F(left_is_leaf as u64), F::ZERO, F::ZERO],
        [F(right_is_leaf as u64), F::ZERO, F::ZERO],
    ]);
    let v_self_a = b.ef_fma(vs_ws[0], b.zero, vs_ws[0]);
    let v_self_b = b.lane_fma(vs_ws[1], k.mask110, b.zero);
    let is_leaf_l = b.lane_fma(vs_ws[2], k.mask100, b.zero);
    let is_leaf_r = b.lane_fma(vs_ws[3], k.mask100, b.zero);
    b.assert_bool3(is_leaf_l);
    b.assert_bool3(is_leaf_r);

    // Witness & hash BOTH child `NodeStatement`s
    let c_left = witness_and_check_node_stmt(&mut b, left_stmt, dom_ivc_node, k.mask110);
    let c_right = witness_and_check_node_stmt(&mut b, right_stmt, dom_ivc_node, k.mask110);

    let (lh_a, lh_b) = c_hash_node_statement(&mut b, &c_left.efs, k.dom_leaf_42);
    let (rh_a, rh_b) = c_hash_node_statement(&mut b, &c_right.efs, k.dom_leaf_42);
    let left_pub_w = unpack_digest5_to_pub16(&mut b, lh_a, lh_b);
    let right_pub_w = unpack_digest5_to_pub16(&mut b, rh_a, rh_b);

    // Verify BOTH child `P128K` proofs!
    let ver_l = compile_verify_ivc_plonk(&mut b, &k, left_proof, &left_pub_w, CapPreMode::DynamicFolded)?;
    let ver_r = compile_verify_ivc_plonk(&mut b, &k, right_proof, &right_pub_w, CapPreMode::DynamicFolded)?;

    // Inductive `rt_pre` + `v_self_hash` pinning for BOTH children `j ∈ {L, R}`!
    for (is_leaf, ver, c_ch) in [(is_leaf_l, ver_l, &c_left), (is_leaf_r, ver_r, &c_right)] {
        let om_leaf = b.ef_sub(b.one, is_leaf);
        // `child.rt_pre == is_leaf * RT_PRE_LEAF2 + (1 - is_leaf) * v_self_rt_pre`
        let da = b.ef_sub(rt_leaf2_a, v_self_a);
        let db = b.ef_sub(rt_leaf2_b, v_self_b);
        b.assert_ef_fma_eq(is_leaf, da, v_self_a, ver.rt_pre_a);
        b.assert_ef_fma_eq(is_leaf, db, v_self_b, ver.rt_pre_b);

        // CRITICAL INDUCTIVE PIN:
        // - If `is_leaf == 0`: `child.v_self_hash == v_self_rt_pre`!
        // - If `is_leaf == 1`: `child.v_self_hash == 0`!
        let dvs_a = b.ef_sub(c_ch.efs[6], v_self_a);
        let dvs_b = b.ef_sub(c_ch.v_self_b_only, v_self_b);
        b.assert_ef_fma_eq(om_leaf, dvs_a, b.zero, b.zero);
        b.assert_ef_fma_eq(om_leaf, dvs_b, b.zero, b.zero);
        b.assert_ef_fma_eq(is_leaf, c_ch.efs[6], b.zero, b.zero);
        b.assert_ef_fma_eq(is_leaf, c_ch.v_self_b_only, b.zero, b.zero);
    }

    // Merge & hash parent `NodeStatement` -> assert equals `pub_out_w[0..16]`!
    let parent_efs = c_merge_node_stmts(
        &mut b, &c_left, &c_right, v_self_a, v_self_b, dom_ivc_node, k.mask110,
    );
    let (ph_a, ph_b) = c_hash_node_statement(&mut b, &parent_efs, k.dom_leaf_42);
    let [p0, p1, p2] = b.unpack3(ph_a);
    let [p3, p4, p5] = b.unpack3(ph_b);
    b.assert_zero(p5);
    b.assert_eq(pub_out_w[0], p0);
    b.assert_eq(pub_out_w[1], p1);
    b.assert_eq(pub_out_w[2], p2);
    b.assert_eq(pub_out_w[3], p3);
    b.assert_eq(pub_out_w[4], p4);
    for i in 5..16 {
        b.assert_zero(pub_out_w[i]);
    }

    Ok((b.finish(), parent_stmt))
}

// ========================================================================= Top-Level Circuit 2: `IVC_ROOT_64K` (`64K`)

/// Compile **`IVC_ROOT_64K`** (`log_rows = 16`, `P64K`): verifies `1 × P128K` IVC tree root
/// (`K = 2` via `RT_PRE_LEAF2` OR `K = 4..64` via `RT_PRE_NODE2`), pins `INIT_STATE_HASH`,
/// `halted_in == 0`, `halted_out == 1`, `exit_code_in == 0`, `exit_code_out == 0`, and emits
/// canonical `PubStmt16` (`128 B`, matching `onchain/tx.mjs`!).
pub fn build_ivc_root_64k_trace(
    rt_pre_leaf2: Digest5,
    rt_pre_node2: Digest5,
    root_proof: &IvcPlonkProof,
    root_stmt: &NodeStatement,
    root_is_leaf2: bool,
    child_cfg: IvcPlonkWhirConfig,
) -> Result<(L1PlonkTrace, [F; 16]), String> {
    assert_eq!(child_cfg.profile, IvcPlonkProfile::P128K);
    let pub_stmt_16 = root_stmt.to_root_pub_stmt_16()?;

    let mut b = L1PlonkBuilder::new_with_log_rows(IvcPlonkProfile::P64K.log_rows, pub_stmt_16);
    let k = IvcPlonkVerConsts::new(&mut b, child_cfg, true);

    // Static constants baked into `Tree_pre` (`RT_PRE_ROOT_64K`!):
    let init_h = init_chunk_state_hash();
    let init_h_a = b.const3([init_h[0], init_h[1], init_h[2]]);
    let init_h_b = b.const3([init_h[3], init_h[4], F::ZERO]);
    let rt_leaf2_a = b.const3([rt_pre_leaf2[0], rt_pre_leaf2[1], rt_pre_leaf2[2]]);
    let rt_leaf2_b = b.const3([rt_pre_leaf2[3], rt_pre_leaf2[4], F::ZERO]);
    let rt_node2_a = b.const3([rt_pre_node2[0], rt_pre_node2[1], rt_pre_node2[2]]);
    let rt_node2_b = b.const3([rt_pre_node2[3], rt_pre_node2[4], F::ZERO]);
    let dom_ivc_node = b.const_f(DOMAIN_IVC_NODE);
    let pc_init_w = b.const_f(F(CHUNK_PC_INIT as u64));
    let pow2_32 = b.const_f(F(1u64 << 32));
    let pow2_40 = b.const_f(F(1u64 << 40));

    // Consume canonical `PubStmt16` (`16` words) via `TAG_PUB`
    let pub_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));

    // Witness `is_leaf2 ∈ {0, 1}`
    let [_, is_leaf_raw, _, _] = b.witness3_batch4([
        [F::ZERO; 3],
        [F(root_is_leaf2 as u64), F::ZERO, F::ZERO],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let is_leaf2 = b.lane_fma(is_leaf_raw, k.mask100, b.zero);
    b.assert_bool3(is_leaf2);
    let om_leaf2 = b.ef_sub(b.one, is_leaf2);

    // Witness & hash `root_stmt`
    let c_root = witness_and_check_node_stmt(&mut b, root_stmt, dom_ivc_node, k.mask110);
    let (rh_a, rh_b) = c_hash_node_statement(&mut b, &c_root.efs, k.dom_leaf_42);
    let child_pub_w = unpack_digest5_to_pub16(&mut b, rh_a, rh_b);

    // Verify `1 × P128K` root proof!
    let ver = compile_verify_ivc_plonk(&mut b, &k, root_proof, &child_pub_w, CapPreMode::DynamicFolded)?;

    // Pin `root.rt_pre == is_leaf2 * RT_PRE_LEAF2 + (1 - is_leaf2) * RT_PRE_NODE2`
    let da = b.ef_sub(rt_leaf2_a, rt_node2_a);
    let db = b.ef_sub(rt_leaf2_b, rt_node2_b);
    b.assert_ef_fma_eq(is_leaf2, da, rt_node2_a, ver.rt_pre_a);
    b.assert_ef_fma_eq(is_leaf2, db, rt_node2_b, ver.rt_pre_b);

    // Inductive `v_self_hash` anchor at tree root:
    // - If `is_leaf2 == 0`: `root.v_self_hash == RT_PRE_NODE2`!
    // - If `is_leaf2 == 1`: `root.v_self_hash == 0`!
    let dvs_a = b.ef_sub(c_root.efs[6], rt_node2_a);
    let dvs_b = b.ef_sub(c_root.v_self_b_only, rt_node2_b);
    b.assert_ef_fma_eq(om_leaf2, dvs_a, b.zero, b.zero);
    b.assert_ef_fma_eq(om_leaf2, dvs_b, b.zero, b.zero);
    b.assert_ef_fma_eq(is_leaf2, c_root.efs[6], b.zero, b.zero);
    b.assert_ef_fma_eq(is_leaf2, c_root.v_self_b_only, b.zero, b.zero);

    // Execution boundary checks: `state_in == INIT_STATE_HASH`, `halted_in == 0`, `halted_out == 1`, `exit_code == 0`
    b.assert_eq(c_root.efs[0], init_h_a);
    b.assert_eq(c_root.efs[1], init_h_b); // enforces BOTH `state_in[3..5]` AND `halted_in == 0`!
    b.assert_eq(c_root.halted_out, b.one);
    b.assert_zero(c_root.exit_code_in);
    b.assert_zero(c_root.exit_code_out);

    // Bind `PubStmt16`:
    //   `[0..5]`:  `elf_boot_hash`
    //   `[5]`:     `CHUNK_PC_INIT`
    //   `[6]`:     `0 + (n_pub_in << 32) + (n_pub_out << 40)`
    //   `[7..12]`: `io_out_hash`
    //   `[12..16]`: `ctx[0..4]`
    let [eb0, eb1, eb2] = b.unpack3(c_root.efs[4]);
    let [eb3, eb4, _] = b.unpack3(c_root.efs[5]);
    b.assert_eq(pub_w[0], eb0);
    b.assert_eq(pub_w[1], eb1);
    b.assert_eq(pub_w[2], eb2);
    b.assert_eq(pub_w[3], eb3);
    b.assert_eq(pub_w[4], eb4);
    b.assert_eq(pub_w[5], pc_init_w);

    let meta_lo = b.ef_mul(c_root.n_pub_in, pow2_32);
    let meta = b.ef_fma(c_root.n_pub_out, pow2_40, meta_lo);
    b.assert_eq(pub_w[6], meta);

    let [io0, io1, io2] = b.unpack3(c_root.efs[12]);
    let [io3, io4, _] = b.unpack3(c_root.efs[13]);
    b.assert_eq(pub_w[7], io0);
    b.assert_eq(pub_w[8], io1);
    b.assert_eq(pub_w[9], io2);
    b.assert_eq(pub_w[10], io3);
    b.assert_eq(pub_w[11], io4);

    let [cx0, cx1, cx2] = b.unpack3(c_root.efs[8]);
    b.assert_eq(pub_w[12], cx0);
    b.assert_eq(pub_w[13], cx1);
    b.assert_eq(pub_w[14], cx2);
    b.assert_eq(pub_w[15], c_root.ctx3);

    Ok((b.finish(), pub_stmt_16))
}

// ========================================================================= Top-Level Circuit 3: `L1_PLONK_32K_IVC` (`32K`)

/// Compile **`L1_PLONK_32K_IVC`** (`log_rows = 15`, **100%-unchanged `outer_whir_plonk.rs` & `94,266 B` `onchain/tx.mjs`!**):
/// verifies `1 × IVC_PLONK_64K_ROOT` with `CAP_PRE_ROOT_64K` & `RT_PRE_ROOT_64K` pinned statically in `Consts`!
pub fn build_l1p_32k_ivc_root_trace(
    cap_pre_root_64k: &[Digest5],
    rt_pre_root_64k: Digest5,
    root_64k_proof: &IvcPlonkProof,
    pub_stmt_16: &[F; 16],
    root_64k_cfg: IvcPlonkWhirConfig,
) -> Result<(L1PlonkTrace, usize), String> {
    assert_eq!(root_64k_cfg.profile, IvcPlonkProfile::P64K);
    debug_assert_eq!(
        fold_cap_to_root(
            cap_pre_root_64k,
            ivc_plonk_round_geoms(IvcPlonkProfile::P64K)[0].d3,
            IvcPlonkProfile::P64K.cap_d3,
        ),
        rt_pre_root_64k
    );

    let mut b = L1PlonkBuilder::new(*pub_stmt_16);
    let k = IvcPlonkVerConsts::new(&mut b, root_64k_cfg, false);
    let pub_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));

    let _ver = compile_verify_ivc_plonk(
        &mut b,
        &k,
        root_64k_proof,
        &pub_w,
        CapPreMode::FixedStatic {
            cap_pre: cap_pre_root_64k,
            rt_pre: rt_pre_root_64k,
        },
    )?;

    let trace = b.finish();
    let spare = L1P_N_ROWS.saturating_sub(trace.used_rows);
    Ok((trace, spare))
}
