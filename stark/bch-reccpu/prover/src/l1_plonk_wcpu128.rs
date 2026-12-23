#![allow(dead_code)]
//! Direct **`WCPU-128(4K)` (`4,096 × 128`, `m0 = 19`) -> 100%-Unchanged On-Chain `L1_PLONK_32K` (`32,768 × 32w + 8p`)**
//! Circuit Compiler.
//!
//! - Uses existing `L1PlonkBuilder` (`l1_plonk.rs`) with **ZERO edits** to `l1_plonk.rs`, `outer_whir_plonk.rs`,
//!   or `onchain/tx.mjs`!
//! - Binds `rom_hash` statically into `Consts` (`Tree_pre` / `RT_PRE`) and consumes canonical `PubStmt16` (`16` words)
//!   via `TAG_PUB` LogUp!
//! - **Static-Topology Invariant:** `p_rows` (`RT_PRE`) is 100% bit-for-bit identical across different witness runs
//!   of the same `WCPU-128(4K)` ROM!
//! - **Shared 2-Row `DM-GL16` AIR Evaluation:** Evaluates `PR0..12` (`13` S-boxes + `13` `M_I`) and `FR1..3`
//!   (`48` S-boxes + `3` `M_E`) ONCE across `PERM_A` & `PERM_B`, plus shared `M_E` on `FR0`, with grouped Horner
//!   selector factoring!
//! - **Exact Non-Empty `cap_d3 = 2` Caps (`cap_len = [4, 6, 4]` — Critic 1 M3):** Absorbs every cap digest in full,
//!   enforces ALL `d3` trits (bottom `path_depth` + top cap index) in `idx_w`, `y_base_inv` (packed into `cap_b[2]`),
//!   and the 1D (`cap_len=4`) / 2D (`cap_len=6`) `EF_FMA` cap mux!
//! - Total rows strictly `<= 31,768 / 32,768` (`>= 1,000` spare rows)!

use crate::dm_gl16::{
    Digest5, DOMAIN_FS_IN, DOMAIN_LEAF, DOMAIN_NODE_3, RATE, RATE_EF, RC_FINAL, RC_INIT, RC_INT,
    T, TAG_POW,
};
use crate::fft::bitrev;
use crate::field::{EF, F, P};
use crate::gkr4_logup::GKR4_DEG;
use crate::l1_plonk::{L1PlonkBuilder, L1PlonkTrace, Wire3};
use crate::wcpu128_isa::{
    bf8_stage_consts, Wcpu128Profile, COL_AUX_B1, COL_AUX_B2, COL_C_ALU, COL_C_BF,
    COL_C_DM, COL_F1_A, COL_F1_TS, COL_F1_V0, COL_F1_V1, COL_F1_V2, COL_F2_A, COL_F2_TS, COL_F2_V0,
    COL_F2_V1, COL_F2_V2, COL_F3_A, COL_F3_TS, COL_F3_V0, COL_F3_V1, COL_F3_V2, COL_IDX, COL_IMM,
    COL_INC_PTR, COL_INSTR_PACK, COL_IS_PERM_A, COL_IS_PERM_B, COL_IS_PERM_B_DM, COL_LC, COL_M0,
    COL_M1, COL_M2, COL_M3, COL_M3_T0, COL_M3_T1, COL_MEM_LD, COL_MEM_ST, COL_OP_S0, COL_OP_S1,
    COL_PC, COL_PR_IN, COL_PTR0, COL_PTR1, COL_RB0, COL_RB1, COL_SCR, COL_T0, COL_T1, COL_T2,
    COL_TAG_F12, COL_U11_B0, COL_U11_B1, COL_U11_B2, COL_USE_PTR1, COL_Y, DEG_ZC, DOMAIN_WCPU_ROM,
    LOG_COLS, LOG_NEXT, N_COLS, N_NEXT, TAG_PUB,
};
use crate::wcpu128_prover::{wcpu_round_geoms, Wcpu128Proof, Wcpu128WhirConfig};

// ========================================================================= Pre-allocated Constants

struct Consts {
    f2: Wire3,
    neg2: Wire3,
    f3: Wire3,
    neg3: Wire3,
    f4: Wire3,
    f7: Wire3,
    f8: Wire3,
    f16: Wire3,
    f32: Wire3,
    f63: Wire3,
    f64: Wire3,
    f127: Wire3,
    f128: Wire3,
    f256: Wire3,
    f511: Wire3,
    f512: Wire3,
    f767: Wire3,
    f1023: Wire3,
    f1024: Wire3,
    f2048: Wire3,
    f4096: Wire3,
    f8192: Wire3,
    pow2_11: Wire3,
    pow2_21: Wire3,
    pow2_22: Wire3,
    pow2_24: Wire3,
    pow2_25: Wire3,
    max_hi_q: [Wire3; 3], // 2^28-1, 2^29-1, 2^32-1 for wrap-free top39/40/43 guard!
    inv16: Wire3,
    inv32: Wire3,
    mask100: Wire3,
    mask011: Wire3,
    mask110: Wire3,
    tag_pub: Wire3,
    dom_wcpu_rom: Wire3,
    dom_node_3: Wire3,
    dom_leaf: Wire3,
    dom_fs_012: Wire3,
    dom_fs_3: Wire3,
    dom_fs_f: [Wire3; 4],
    dom_leaf_32: Wire3, // [DOMAIN_LEAF, 32, 0]
    dom_leaf_48: Wire3, // [DOMAIN_LEAF, 48, 0]
    tag_pow: Wire3,
    bf8_c0: [Wire3; 4],
    bf8_c1_1: Wire3,
    header_efs: [Wire3; 6], // 18 F packed into 6 aligned EF Wire3s!
    rom_hash_a: Wire3,      // [rom[0], rom[1], rom[2]]
    rom_hash_b: Wire3,      // [rom[3], rom[4], 0]
    small_f: [Wire3; 16],
    pow2_mi: [Wire3; 15], // 2^0 .. 2^14 for M_I & clk!
    // Packed round constants (3 base-F per `const3` -> unpacked in one contiguous `MODE_UNPACK` block!)
    rc_init0: [Wire3; 16],
    rc_final0: [Wire3; 16],
    rc_init_123: [[Wire3; 16]; 3],
    rc_delta_123: [[Wire3; 16]; 3],
    rc_int_lo: [Wire3; 13],
    rc_int_delta: [Wire3; 13],
    // Raw base-F `MODE_BF` rotations passed directly in `p[4]` (`0` constant rows!)
    bf_rots_p4: Vec<F>, // stage_k=5 (16 pairs)
    bf_rots_p3: Vec<F>, // stage_k=4 (8 pairs)
    bf_rots_p2: Vec<F>, // stage_k=3 (4 pairs)
    bf_rots_p1: Vec<F>, // stage_k=2 (2 pairs)
    // Merkle3 per-level constants for Trees 0, 1, 2 (`path_depth = 14, 14, 12`)
    t_wm1: [Vec<Wire3>; 3],
    t_idx_c: [Vec<Wire3>; 3],
    t_idx_off: [Wire3; 3],
    t_p3_vec: [Wire3; 3], // `[p3, 2*p3, 4*p3]` (cap8) or `[p3, 2*p3, 0]` (cap4)
    // Packed `[0, 0, y_cap[i]]` (`y_cap[0] = b.ef_x2`) for Trees 0 (8), 1 (4), 2 (4)
    y_cap0: [Wire3; 8],
    y_cap1: [Wire3; 4],
    y_cap2: [Wire3; 4],
    // PoW constants
    pow_scales: Vec<(u32, Wire3, u64, Wire3, Vec<Wire3>)>,
}

impl Consts {
    fn new(b: &mut L1PlonkBuilder, rom_hash: &Digest5, cfg: &Wcpu128WhirConfig) -> Self {
        assert_eq!(cfg.profile, Wcpu128Profile::W8K);
        let geoms = wcpu_round_geoms(cfg.profile);
        debug_assert_eq!(geoms[0].cap_len, 8);
        debug_assert_eq!(geoms[1].cap_len, 4);
        debug_assert_eq!(geoms[2].cap_len, 4);

        let mk_bf_rots = |stage_k: usize| -> Vec<F> {
            let pairs = 1usize << (stage_k - 1);
            let w_inv = F::two_adic_generator(stage_k).inv();
            (0..pairs)
                .map(|m| w_inv.pow(bitrev(m, stage_k - 1) as u64))
                .collect()
        };

        let mk_m3 = |b: &mut L1PlonkBuilder,
                     log_n: usize,
                     path_depth: usize,
                     cap_len: usize|
         -> (Vec<Wire3>, Vec<Wire3>, Wire3, Wire3, Vec<Wire3>) {
            let w_inv_dom = F::two_adic_generator(log_n).inv();
            let mut wm1 = Vec::with_capacity(path_depth);
            let mut idx_c = Vec::with_capacity(path_depth);
            let mut p3 = 1u64;
            let mut w_cur = w_inv_dom;
            let mut off_sum = F::ZERO;
            for _lvl in 0..path_depth {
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
            let p3_vec = if cap_len == 8 {
                b.const3([F(p3), F(2 * p3), F(4 * p3)])
            } else {
                // `Cap4` packs `[b0, 0, b1]` so `b1` comes out of `unpack3` slot 2 with arbitrary fanout!
                b.const3([F(p3), F::ZERO, F(2 * p3)])
            };
            let mut y_cap = Vec::with_capacity(cap_len);
            let mut w_step = F::ONE;
            for c in 0..cap_len {
                if c == 0 {
                    y_cap.push(b.ef_x2);
                } else {
                    y_cap.push(b.const3([F::ZERO, F::ZERO, w_step]));
                }
                w_step = w_step.mul(w_cur);
            }
            (wm1, idx_c, off_wire, p3_vec, y_cap)
        };

        let (m0_w, m0_c, m0_o, p3_0, yc0) =
            mk_m3(b, geoms[0].log_n, geoms[0].path_depth, geoms[0].cap_len);
        let (m1_w, m1_c, m1_o, p3_1, yc1) =
            mk_m3(b, geoms[1].log_n, geoms[1].path_depth, geoms[1].cap_len);
        let (m2_w, m2_c, m2_o, p3_2, yc2) =
            mk_m3(b, geoms[2].log_n, geoms[2].path_depth, geoms[2].cap_len);

        let hdr = cfg.header_elems();
        let header_efs: [Wire3; 6] = std::array::from_fn(|i| {
            b.const3([hdr[3 * i], hdr[3 * i + 1], hdr[3 * i + 2]])
        });
        let rom_hash_a = b.const3([rom_hash[0], rom_hash[1], rom_hash[2]]);
        let rom_hash_b = b.const3([rom_hash[3], rom_hash[4], F::ZERO]);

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
        let neg3 = b.const_f(F(3).neg());
        let f4 = small_f[4];
        let f7 = small_f[7];
        let f8 = small_f[8];
        let f16 = pow2_mi[4];
        let f32 = pow2_mi[5];
        let f63 = b.const_f(F(63));
        let f64 = pow2_mi[6];
        let f127 = b.const_f(F(127));
        let f128 = pow2_mi[7];
        let f256 = pow2_mi[8];
        let f511 = b.const_f(F(511));
        let f512 = pow2_mi[9];
        let f767 = b.const_f(F(767));
        let f1023 = b.const_f(F(1023));
        let f1024 = pow2_mi[10];
        let f2048 = pow2_mi[11];
        let f4096 = pow2_mi[12];
        let f8192 = pow2_mi[13];
        let pow2_11 = f2048;
        let pow2_21 = b.const_f(F(1u64 << 21));
        let pow2_22 = b.const_f(F(1u64 << 22));
        let pow2_24 = b.const_f(F(1u64 << 24));
        let pow2_25 = b.const_f(F(1u64 << 25));
        let max_hi_q = [
            b.const_f(F((1u64 << 28) - 1)),
            b.const_f(F((1u64 << 29) - 1)),
            b.const_f(F((1u64 << 32) - 1)),
        ];
        let inv16 = b.const_f(F(16).inv());
        let inv32 = b.const_f(F(32).inv());
        let mask100 = b.const3([F::ONE, F::ZERO, F::ZERO]);
        let mask011 = b.const3([F::ZERO, F::ONE, F::ONE]);
        let mask110 = b.const3([F::ONE, F::ONE, F::ZERO]);
        let tag_pub = small_f[TAG_PUB.0 as usize];
        let dom_wcpu_rom = b.const_f(DOMAIN_WCPU_ROM);
        let dom_node_3 = b.const_f(DOMAIN_NODE_3);
        let dom_leaf = b.const_f(DOMAIN_LEAF);
        let dom_fs_012 = b.const3([DOMAIN_FS_IN[0], DOMAIN_FS_IN[1], DOMAIN_FS_IN[2]]);
        let dom_fs_3 = b.const_f(DOMAIN_FS_IN[3]);
        let dom_leaf_32 = b.const3([DOMAIN_LEAF, F(32), F::ZERO]);
        let dom_leaf_48 = b.const3([DOMAIN_LEAF, F(48), F::ZERO]);
        let tag_pow = b.const_f(TAG_POW);
        let (bf8_c0_vals, _bf8_c1_1_val) = bf8_stage_consts();
        // Pack `bf8_c0[1..4]` (3 values!) in ONE `const3` and unpack right after `all_rc`!
        let bf8_c0_packed = b.const3([bf8_c0_vals[1], bf8_c0_vals[2], bf8_c0_vals[3]]);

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
            pow_scales.push((bits, sc, max_hi, max_hi_w, lsc));
        }

        // Pre-allocate all `154` single-use `DM-GL16` round constants packed 3-per-`const3`
        // BEFORE any `unpack3` (ZERO `break_s_chain_for_b3` rows!).
        let mut all_rc = Vec::with_capacity(154);
        all_rc.extend_from_slice(&RC_INIT[0]);
        all_rc.extend_from_slice(&RC_FINAL[0]);
        for r in 1..4 {
            all_rc.extend_from_slice(&RC_INIT[r]);
        }
        for r in 1..4 {
            for j in 0..16 {
                all_rc.push(RC_FINAL[r][j].sub(RC_INIT[r][j]));
            }
        }
        for k in 0..13 {
            all_rc.push(RC_INT[k]);
        }
        for k in 0..13 {
            all_rc.push(RC_INT[13 + k].sub(RC_INT[k]));
        }
        let mut rc_c3 = Vec::with_capacity((all_rc.len() + 2) / 3);
        let mut i = 0;
        while i < all_rc.len() {
            let v0 = all_rc[i];
            let v1 = if i + 1 < all_rc.len() { all_rc[i + 1] } else { F::ZERO };
            let v2 = if i + 2 < all_rc.len() { all_rc[i + 2] } else { F::ZERO };
            rc_c3.push(b.const3([v0, v1, v2]));
            i += 3;
        }

        // Unpack all `rc_c3` + `dom_fs_012` + `bf8_c0_packed` in ONE contiguous `MODE_UNPACK` block!
        let mut rc_ws = Vec::with_capacity(all_rc.len());
        for &c3 in &rc_c3 {
            let [u0, u1, u2] = b.unpack3(c3);
            for u in [u0, u1, u2] {
                if rc_ws.len() < all_rc.len() {
                    rc_ws.push(u);
                }
            }
        }
        let [dfs0, dfs1, dfs2] = b.unpack3(dom_fs_012);
        let dom_fs_f = [dfs0, dfs1, dfs2, dom_fs_3];
        let [bc1_raw, bc2_raw, bc3] = b.unpack3(bf8_c0_packed);
        let bc1 = b.promote(bc1_raw); // used in stage 0 (j=1) AND stage 1 (bf8_c1_1 == bf8_c0[1] == w_5^8!)
        let bf8_c0 = [b.one, bc1, bc2_raw, bc3];
        let bf8_c1_1 = bc1;
        let mut p = 0usize;
        let rc_init0: [Wire3; 16] = std::array::from_fn(|j| rc_ws[p + j]);
        p += 16;
        let rc_final0: [Wire3; 16] = std::array::from_fn(|j| rc_ws[p + j]);
        p += 16;
        let rc_init_123: [[Wire3; 16]; 3] = std::array::from_fn(|r| {
            let base = p + 16 * r;
            std::array::from_fn(|j| rc_ws[base + j])
        });
        p += 48;
        let rc_delta_123: [[Wire3; 16]; 3] = std::array::from_fn(|r| {
            let base = p + 16 * r;
            std::array::from_fn(|j| rc_ws[base + j])
        });
        p += 48;
        let rc_int_lo: [Wire3; 13] = std::array::from_fn(|k| rc_ws[p + k]);
        p += 13;
        let rc_int_delta: [Wire3; 13] = std::array::from_fn(|k| rc_ws[p + k]);
        p += 13;
        debug_assert_eq!(p, all_rc.len());

        Self {
            f2,
            neg2,
            f3,
            neg3,
            f4,
            f7,
            f8,
            f16,
            f32,
            f63,
            f64,
            f127,
            f128,
            f256,
            f511,
            f512,
            f767,
            f1023,
            f1024,
            f2048,
            f4096,
            f8192,
            pow2_11,
            pow2_21,
            pow2_22,
            pow2_24,
            pow2_25,
            max_hi_q,
            inv16,
            inv32,
            mask100,
            mask011,
            mask110,
            tag_pub,
            dom_wcpu_rom,
            dom_node_3,
            dom_leaf,
            dom_fs_012,
            dom_fs_3,
            dom_fs_f,
            dom_leaf_32,
            dom_leaf_48,
            tag_pow,
            bf8_c0,
            bf8_c1_1,
            header_efs,
            rom_hash_a,
            rom_hash_b,
            small_f,
            pow2_mi,
            rc_init0,
            rc_final0,
            rc_init_123,
            rc_delta_123,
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
            y_cap0: yc0.try_into().unwrap(),
            y_cap1: yc1.try_into().unwrap(),
            y_cap2: yc2.try_into().unwrap(),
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
    fn init(b: &mut L1PlonkBuilder, k: &Consts) -> Self {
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
                // `dm_squeeze` slots 0 & 3 have fixed fanout `+2`! Using `ef_fma(raw, 0, raw)`
                // consumes BOTH slots in 1 row (`0` sink rows)!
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

    fn check_pow(&mut self, b: &mut L1PlonkBuilder, k: &Consts, bits: u32, nonce: u64) {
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
                // Consume BOTH `+2` slots on `WIT4` slots 0 & 3 via `ef_fma(w, 0, w)` -> ZERO sink rows!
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

/// Witness an exact `N`-digest cap (`N ∈ {4, 8}`), guaranteeing lane 2 of every `cap_b[i]` is `0`,
/// returning `(cap_a, cap_b)` (all promoted for multi-use in transcript + cap mux, ZERO sinks!).
fn witness_cap_n<const N: usize>(
    b: &mut L1PlonkBuilder,
    cap: &[Digest5],
    mask110: Wire3,
) -> ([Wire3; N], [Wire3; N]) {
    assert_eq!(cap.len(), N);
    let mut cap_a = [b.zero; N];
    let mut cap_b = [b.zero; N];
    let mut vals = Vec::with_capacity(2 * N);
    for d in cap {
        vals.push(EF([d[0], d[1], d[2]]));
        vals.push(EF([d[3], d[4], F::ZERO]));
    }
    let mut i = 0;
    let mut idx = 0;
    while i < 2 * N {
        let mut arr = [[F::ZERO; 3]; 4];
        for j in 0..4 {
            if i + j < 2 * N {
                arr[j] = vals[i + j].0;
            }
        }
        let ws = b.witness3_batch4(arr);
        for j in 0..4 {
            if i + j < 2 * N {
                let d_idx = idx / 2;
                if (idx & 1) == 0 {
                    cap_a[d_idx] = if j == 0 || j == 3 {
                        b.ef_fma(ws[j], b.zero, ws[j])
                    } else {
                        b.promote(ws[j])
                    };
                } else {
                    cap_b[d_idx] = if j == 0 || j == 3 {
                        b.lane_fma(ws[j], mask110, b.zero) // note: 1 slot left if j==3; put cap_b in slots 1,2!
                    } else {
                        b.lane_fma(ws[j], mask110, b.zero)
                    };
                }
                idx += 1;
            }
        }
        i += 4;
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

/// 5-row sumcheck step (`2*(d-2) + 5` rows, reading every `send[j]` ONLY ONCE!).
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

fn c_horner_fwd(b: &mut L1PlonkBuilder, terms: &[Wire3], alpha: Wire3) -> Wire3 {
    let mut h = terms[0];
    for &t in &terms[1..] {
        h = b.ef_fma(h, alpha, t);
    }
    h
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

/// 3-wide `MODE_LANE` base-field power vector `[u_j, u_j^2, u_j^4, ..., u_j^{2^{m-1}}]` for a slice of
/// base-field `u_j` wires (`3` queries squared per single `lane_fma` row!).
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

// ========================================================================= `WCPU-128` AIR & 4-Frac Leaf in Circuit

#[inline]
fn c_sbox7(b: &mut L1PlonkBuilder, x: Wire3) -> Wire3 {
    let x2 = b.ef_mul(x, x);
    let x4 = b.ef_mul(x2, x2);
    let x6 = b.ef_mul(x4, x2);
    b.ef_mul(x6, x)
}

/// Exact `M_E` in circuit (`64` `MODE_EF` rows!).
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

/// Exact `M_I` in circuit (`31` `MODE_EF` rows!).
fn c_apply_mi(b: &mut L1PlonkBuilder, st: &mut [Wire3; T], k: &Consts) {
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

/// Schoolbook cubic extension multiplication in `F_{p^3}[Y]/(Y^3 - 7)`: ONLY `11` `L1_PLONK` rows (vs `19` Karatsuba)!
fn c_e3_mul(b: &mut L1PlonkBuilder, a: [Wire3; 3], d: [Wire3; 3], f7: Wire3) -> [Wire3; 3] {
    // c0 = a0*d0 + 7*(a1*d2 + a2*d1) (4 rows)
    let t1 = b.ef_mul(a[1], d[2]);
    let t12 = b.ef_fma(a[2], d[1], t1);
    let p0 = b.ef_mul(a[0], d[0]);
    let c0 = b.ef_fma(t12, f7, p0);

    // c1 = a0*d1 + a1*d0 + 7*(a2*d2) (4 rows)
    let p2 = b.ef_mul(a[2], d[2]);
    let u0 = b.ef_mul(a[0], d[1]);
    let u01 = b.ef_fma(a[1], d[0], u0);
    let c1 = b.ef_fma(p2, f7, u01);

    // c2 = a0*d2 + a1*d1 + a2*d0 (3 rows)
    let s0 = b.ef_mul(a[0], d[2]);
    let s1 = b.ef_fma(a[1], d[1], s0);
    let c2 = b.ef_fma(a[2], d[0], s1);
    [c0, c1, c2]
}

struct CircuitWcpuInd {
    clk: Wire3,
    r0: Wire3,
    r1: Wire3,
    is_u10: Wire3,
    is_ram: Wire3,
    is_boot: Wire3,
    is_exec_win: Wire3,
    eq_boot_start: Wire3,
    eq_exec_start: Wire3,
}

fn c_eval_wcpu_row_indicators(
    b: &mut L1PlonkBuilder,
    r_zc: &[Wire3],
    om_rzc: &[Wire3],
    k: &Consts,
) -> CircuitWcpuInd {
    let l = r_zc.len(); // 13 (W8K: RAM=256..384, BOOT=384..640, EXEC=640..8192)
    let one = b.one;
    let mut lo7_0 = om_rzc[0];
    let mut clk = r_zc[0];
    for bit in 1..7 {
        lo7_0 = b.ef_mul(lo7_0, om_rzc[bit]);
        clk = b.ef_fma(r_zc[bit], k.pow2_mi[bit], clk);
    }
    for bit in 7..l {
        clk = b.ef_fma(r_zc[bit], k.pow2_mi[bit], clk);
    }
    let hi11 = b.ef_mul(om_rzc[11], om_rzc[12]);
    let hi10 = b.ef_mul(om_rzc[10], hi11);

    let r7 = r_zc[7];
    let r8 = r_zc[8];
    let r9 = r_zc[9];
    let om7 = om_rzc[7];
    let om8 = om_rzc[8];
    let om9 = om_rzc[9];

    let om9_hi10 = b.ef_mul(om9, hi10);
    let is_u10 = b.ef_mul(om8, om9_hi10);
    let r8_om9_hi10 = b.ef_mul(r8, om9_hi10);
    let is_ram = b.ef_mul(om7, r8_om9_hi10);
    let boot_lo = b.ef_mul(r7, r8_om9_hi10);
    let r7_r8 = b.ef_mul(r7, r8);
    let r9_hi10 = b.ef_mul(r9, hi10);
    let top_128 = b.ef_mul(r7_r8, r9_hi10);
    let u_r = b.ef_add(is_u10, is_ram);
    let u_r_t = b.ef_add(u_r, top_128);
    let is_boot = b.ef_sub(hi10, u_r_t);
    let om_hi10 = b.ef_sub(one, hi10);
    let is_exec_win = b.ef_add(om_hi10, top_128);
    let eq_boot_start = b.ef_mul(lo7_0, boot_lo);
    let eq_exec_start = b.ef_mul(lo7_0, top_128);

    CircuitWcpuInd {
        clk,
        r0: r_zc[0],
        r1: r_zc[1],
        is_u10,
        is_ram,
        is_boot,
        is_exec_win,
        eq_boot_start,
        eq_exec_start,
    }
}

/// Evaluate ALL `259` `WCPU-128` AIR constraints + `4`-frac GKR-LogUp leaf inside `L1_PLONK`
/// (100% algebraically identical to `wcpu128_air.rs::eval_wcpu128_air_detailed` + `eval_wcpu128_leaf`,
/// with grouped Horner selector factoring!).
fn c_eval_wcpu128_air_and_leaf(
    b: &mut L1PlonkBuilder,
    r_zc: &[Wire3],
    om_rzc: &[Wire3],
    col: &[Wire3; N_COLS],
    nxt: &[Wire3; N_NEXT],
    alpha_air: Wire3,
    beta_lu: Wire3,
    gamma_lu: Wire3,
    lam_lu: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let one = b.one;
    let ind = c_eval_wcpu_row_indicators(b, r_zc, om_rzc, k);
    let clk = ind.clk;
    let r0 = ind.r0;
    let r1 = ind.r1;
    let is_u10 = ind.is_u10;
    let is_ram = ind.is_ram;
    let is_boot = ind.is_boot;
    let is_exec_win = ind.is_exec_win;
    let eq_boot_start = ind.eq_boot_start;
    let eq_exec_start = ind.eq_exec_start;

    // Precompute `alpha_air` powers for grouped Horner selector factoring!
    let a1 = alpha_air;
    let a2 = b.ef_mul(a1, a1);
    let a3 = b.ef_mul(a2, a1);
    let a4 = b.ef_mul(a2, a2);
    let a5 = b.ef_mul(a4, a1);
    let a6 = b.ef_mul(a3, a3);
    let a8 = b.ef_mul(a4, a4);
    let a9 = b.ef_mul(a8, a1);
    let a10 = b.ef_mul(a8, a2);
    let a11 = b.ef_mul(a10, a1);
    let a13 = b.ef_mul(a10, a3);
    let a16 = b.ef_mul(a8, a8);
    let a22 = b.ef_mul(a16, a6);
    let a31 = b.ef_mul(a22, a9);

    let mut acc: Option<Wire3> = None;
    macro_rules! push {
        ($v:expr) => {{
            let val = $v;
            acc = Some(match acc {
                None => val,
                Some(prev) => b.ef_fma(prev, a1, val),
            });
        }};
    }
    macro_rules! push_group {
        ($apow:expr, $sel:expr, $terms:expr) => {{
            let h = c_horner_fwd(b, $terms, a1);
            let shifted = b.ef_mul(acc.unwrap(), $apow);
            acc = Some(b.ef_fma($sel, h, shifted));
        }};
    }

    let is_perm_a = col[COL_IS_PERM_A];
    let is_perm_b = col[COL_IS_PERM_B];
    let is_perm_b_dm = col[COL_IS_PERM_B_DM];
    let is_perm_b_any = b.ef_add(is_perm_b, is_perm_b_dm);
    let is_perm_all = b.ef_add(is_perm_a, is_perm_b_any);

    let c_alu = col[COL_C_ALU];
    let c_bf = col[COL_C_BF];
    let c_dm = col[COL_C_DM];
    let c_ab = b.ef_add(c_alu, c_bf);
    let c_sum = b.ef_add(c_ab, c_dm);

    let om_pb = b.ef_sub(one, is_perm_b_any);
    let is_exec_cpu = b.ef_mul(is_exec_win, om_pb);
    let c_sys = b.ef_sub(is_exec_cpu, c_sum);

    let om_r0 = om_rzc[0];
    let om_r1 = om_rzc[1];
    let boot_emit = b.ef_mul(is_boot, om_r1);
    let boot_emit0 = b.ef_mul(boot_emit, om_r0);
    let boot_emit1 = b.ef_mul(boot_emit, r0);
    let boot_perm = b.ef_mul(is_boot, r1);
    let boot_perm_a = b.ef_mul(boot_perm, om_r0);
    let boot_perm_b = b.ef_mul(boot_perm, r0);

    let s0 = col[COL_OP_S0];
    let s1 = col[COL_OP_S1];
    let rb0 = col[COL_RB0];
    let rb1 = col[COL_RB1];
    let imm = col[COL_IMM];
    let mem_ld = col[COL_MEM_LD];
    let mem_st = col[COL_MEM_ST];
    let use_ptr1 = col[COL_USE_PTR1];
    let inc_ptr = col[COL_INC_PTR];
    let m3_t0 = col[COL_M3_T0];
    let m3_t1 = col[COL_M3_T1];
    let is_mem = b.ef_add(mem_ld, mem_st);

    let sub11 = b.ef_mul(s0, s1);
    let sub10 = b.ef_sub(s0, sub11);
    let sub01 = b.ef_sub(s1, sub11);
    let s0_p_s1 = b.ef_add(s0, s1);
    let om_s01 = b.ef_sub(one, s0_p_s1);
    let sub00 = b.ef_add(om_s01, sub11);

    let cbf_s00 = b.ef_mul(c_bf, sub00);
    let op_bf_any = b.ef_mul(c_bf, sub10);
    let op_bf_hi = b.ef_mul(op_bf_any, rb1);
    let op_bf = b.ef_sub(op_bf_any, op_bf_hi);
    let op_sc2 = b.ef_mul(op_bf_hi, rb0);
    let op_mle = b.ef_sub(op_bf_hi, op_sc2);
    let op_rot_any = b.ef_mul(c_bf, sub01);
    let op_upow = b.ef_mul(op_rot_any, rb1);
    let op_rot = b.ef_sub(op_rot_any, op_upow);
    let op_set_r0_any = b.ef_mul(c_bf, sub11);
    let op_set_r0_hi = b.ef_mul(op_set_r0_any, rb1);
    let op_set_r0_lo = b.ef_sub(op_set_r0_any, op_set_r0_hi);
    let op_adv = b.ef_mul(op_set_r0_lo, rb0);
    let op_set_r0_imm = b.ef_sub(op_set_r0_lo, op_adv);
    let op_bf8 = b.ef_mul(op_set_r0_hi, rb0);
    let op_abs11 = b.ef_sub(op_set_r0_hi, op_bf8);

    let cbf_s00_rb1 = b.ef_mul(cbf_s00, rb1);
    let op_bf_buf = b.ef_mul(cbf_s00_rb1, rb0);
    let op_pop2_any = b.ef_add(op_bf_buf, op_mle);
    let op_assert_z = b.ef_sub(cbf_s00_rb1, op_bf_buf);

    let op_perm = b.ef_mul(c_dm, sub00);
    let op_perm_dm = b.ef_mul(op_perm, rb0);
    let op_dm_abs_any = b.ef_mul(c_dm, sub10);
    let op_buf_any = b.ef_mul(op_dm_abs_any, rb1);
    let op_dm_abs_lo = b.ef_sub(op_dm_abs_any, op_buf_any);
    let op_m3_start = b.ef_mul(op_dm_abs_lo, rb0);
    let op_dm_abs = b.ef_sub(op_dm_abs_lo, op_m3_start);
    let op_buf_pop = b.ef_mul(op_buf_any, rb0);
    let op_buf_push = b.ef_sub(op_buf_any, op_buf_pop);
    let op_m3 = b.ef_mul(c_dm, sub01);
    let op_set_sc = b.ef_mul(c_dm, sub11);
    let op_spg = b.ef_mul(op_set_sc, use_ptr1);
    let op_set_sc_reg = b.ef_sub(op_set_sc, op_spg);

    let spg_rb1 = b.ef_mul(op_spg, rb1);
    let spg_rb0 = b.ef_mul(op_spg, rb0);
    let spg_sqz = b.ef_mul(spg_rb1, rb0);
    let spg_zero = b.ef_sub(spg_rb1, spg_sqz);
    let spg_fs = b.ef_sub(spg_rb0, spg_sqz);
    let spg_leaf_a = b.ef_sub(op_spg, spg_rb0);
    let spg_leaf = b.ef_sub(spg_leaf_a, spg_zero);
    let op_spg_reset = b.ef_sub(op_spg, spg_sqz);

    let op_range = b.ef_mul(c_sys, sub00);
    let op_range_u33 = b.ef_mul(op_range, rb0);
    let op_pub = b.ef_mul(c_sys, sub10);
    let op_loop = b.ef_mul(c_sys, sub01);
    let op_halt = b.ef_mul(c_sys, sub11);

    let om_up1 = b.ef_sub(one, use_ptr1);
    let abs_c3 = b.ef_mul(use_ptr1, inc_ptr);
    let abs_c1 = b.ef_sub(use_ptr1, abs_c3);
    let abs_c2 = b.ef_sub(inc_ptr, abs_c3);
    let up_p_inc = b.ef_add(use_ptr1, inc_ptr);
    let om_up_inc = b.ef_sub(one, up_p_inc);
    let abs_c0 = b.ef_add(om_up_inc, abs_c3);
    let om_c3 = b.ef_sub(one, abs_c3);
    let abs_m12 = b.ef_mul(op_abs11, om_c3);
    let c1_p_c2 = b.ef_add(abs_c1, abs_c2);
    let abs_m3 = b.ef_mul(op_abs11, c1_p_c2);
    let bf_buf_m3 = b.ef_mul(op_pop2_any, om_up1);

    let bool_err = |b: &mut L1PlonkBuilder, x: Wire3| -> Wire3 {
        let xm1 = b.ef_sub(x, one);
        b.ef_mul(x, xm1)
    };

    // ==================== Group 1: Global Perm-Flag & Class-Flag Invariants (20 constraints) ====================
    push!(bool_err(b, is_perm_a));
    push!(bool_err(b, is_perm_b));
    push!(bool_err(b, is_perm_b_dm));
    push!(bool_err(b, is_perm_all));

    let is_tbl_any = b.ef_add(is_u10, is_ram);
    push!(b.ef_mul(is_tbl_any, is_perm_all));
    let d_bpa = b.ef_sub(is_perm_a, boot_perm_a);
    let d_bpb = b.ef_sub(is_perm_b, boot_perm_b);
    push_group!(a3, is_boot, &[d_bpa, d_bpb, is_perm_b_dm]);
    let pa_m_p = b.ef_sub(is_perm_a, op_perm);
    let pa_m_pm3 = b.ef_sub(pa_m_p, op_m3);
    push!(b.ef_mul(is_exec_cpu, pa_m_pm3));

    let enter_b_dm = b.ef_add(op_m3, op_perm_dm);
    let enter_b_std = b.ef_sub(is_perm_a, enter_b_dm);
    let boot_or_exec = b.ef_add(is_boot, is_exec_win);
    let d_nb = b.ef_sub(nxt[COL_IS_PERM_B], enter_b_std);
    let d_nbd = b.ef_sub(nxt[COL_IS_PERM_B_DM], enter_b_dm);
    push_group!(a2, boot_or_exec, &[d_nb, d_nbd]);

    for cf in [c_alu, c_bf, c_dm, c_sum] {
        push!(bool_err(b, cf));
    }
    let om_ec = b.ef_sub(one, is_exec_cpu);
    push!(b.ef_mul(om_ec, c_sum));

    let zero_m_all = b.ef_add(boot_perm, is_perm_b_any);
    push_group!(
        a4,
        zero_m_all,
        &[col[COL_M0], col[COL_M1], col[COL_M2], col[COL_M3]]
    );

    // ==================== Group 2: Shared 2-Row DM-GL16 Permutation (109 constraints, factored!) ====================
    // 2a. Shared 13 Partial Rounds (`PR0..12`)
    let mut pr_st: [Wire3; T] = std::array::from_fn(|j| col[COL_PR_IN + j]);
    let mut pr_diffs = [b.zero; 13];
    for idx in 0..13 {
        let rc_k = b.ef_fma(is_perm_b_any, k.rc_int_delta[idx], k.rc_int_lo[idx]);
        let inp = b.ef_add(pr_st[0], rc_k);
        let sb = c_sbox7(b, inp);
        pr_diffs[idx] = b.ef_sub(col[COL_Y + idx], sb);
        pr_st[0] = col[COL_Y + idx];
        c_apply_mi(b, &mut pr_st, k);
    }
    push_group!(a13, is_perm_all, &pr_diffs);

    // Un-interleaved `PR_IN == S` (16) then `nxt == pr_st` (16), factored!
    let prin_diffs: [Wire3; T] = std::array::from_fn(|j| b.ef_sub(col[COL_PR_IN + j], col[j]));
    push_group!(a16, is_perm_b_any, &prin_diffs);
    let nxt_diffs: [Wire3; T] = std::array::from_fn(|j| b.ef_sub(nxt[j], pr_st[j]));
    push_group!(a16, is_perm_a, &nxt_diffs);

    // 2b. `FR0` (shared `M_E`!, factored `is_perm_all * H(T0) - H(t_me0)`)
    let mut me_s: [Wire3; T] = std::array::from_fn(|j| col[j]);
    c_apply_me(b, &mut me_s, k.f2);
    let mut t_me0 = [b.zero; T];
    for j in 0..T {
        let in_a = b.ef_add(me_s[j], k.rc_init0[j]);
        let sb_a = c_sbox7(b, in_a);
        let in_b = b.ef_add(pr_st[j], k.rc_final0[j]);
        let sb_b = c_sbox7(b, in_b);
        let pa_sba = b.ef_mul(is_perm_a, sb_a);
        t_me0[j] = b.ef_fma(is_perm_b_any, sb_b, pa_sba);
    }
    c_apply_me(b, &mut t_me0, k.f2);
    let h_t0 = c_horner_fwd(b, &col[COL_T0..COL_T0 + T], a1);
    let h_me0 = c_horner_fwd(b, &t_me0, a1);
    let acc_fr0 = b.ef_mul(acc.unwrap(), a16);
    let acc_fr0 = b.ef_sub(acc_fr0, h_me0);
    acc = Some(b.ef_fma(is_perm_all, h_t0, acc_fr0));

    // 2c. Shared `FR1` (`T0 -> T1`)
    let mut t_me1 = [b.zero; T];
    for j in 0..T {
        let rc = b.ef_fma(is_perm_b_any, k.rc_delta_123[0][j], k.rc_init_123[0][j]);
        let inp = b.ef_add(col[COL_T0 + j], rc);
        t_me1[j] = c_sbox7(b, inp);
    }
    c_apply_me(b, &mut t_me1, k.f2);
    let d_fr1: [Wire3; T] = std::array::from_fn(|j| b.ef_sub(col[COL_T1 + j], t_me1[j]));
    push_group!(a16, is_perm_all, &d_fr1);

    // 2d. Shared `FR2` (`T1 -> T2`)
    let mut t_me2 = [b.zero; T];
    for j in 0..T {
        let rc = b.ef_fma(is_perm_b_any, k.rc_delta_123[1][j], k.rc_init_123[1][j]);
        let inp = b.ef_add(col[COL_T1 + j], rc);
        t_me2[j] = c_sbox7(b, inp);
    }
    c_apply_me(b, &mut t_me2, k.f2);
    let d_fr2: [Wire3; T] = std::array::from_fn(|j| b.ef_sub(col[COL_T2 + j], t_me2[j]));
    push_group!(a16, is_perm_all, &d_fr2);

    // 2e. Shared `FR3` (`T2 -> fr_out` + DM feed-forward on `IS_PERM_B_DM`, factored `[0..5]` & `[5..16]`!)
    let mut t_me3 = [b.zero; T];
    for j in 0..T {
        let rc = b.ef_fma(is_perm_b_any, k.rc_delta_123[2][j], k.rc_init_123[2][j]);
        let inp = b.ef_add(col[COL_T2 + j], rc);
        t_me3[j] = c_sbox7(b, inp);
    }
    c_apply_me(b, &mut t_me3, k.f2);
    let gate_ab = b.ef_add(is_perm_a, is_perm_b);
    let dm_diffs: [Wire3; 5] = std::array::from_fn(|j| b.ef_sub(nxt[16 + j], col[16 + j]));
    let h_prin05 = c_horner_fwd(b, &col[COL_PR_IN..COL_PR_IN + 5], a1);
    let h_nxt05 = c_horner_fwd(b, &nxt[0..5], a1);
    let h_dm05 = c_horner_fwd(b, &dm_diffs, a1);
    let h_me05 = c_horner_fwd(b, &t_me3[0..5], a1);
    let mut a_cur = b.ef_mul(acc.unwrap(), a5);
    a_cur = b.ef_fma(is_perm_a, h_prin05, a_cur);
    a_cur = b.ef_fma(is_perm_b, h_nxt05, a_cur);
    a_cur = b.ef_fma(is_perm_b_dm, h_dm05, a_cur);
    let rhs05 = b.ef_mul(is_perm_all, h_me05);
    a_cur = b.ef_sub(a_cur, rhs05);

    let h_prin5 = c_horner_fwd(b, &col[COL_PR_IN + 5..COL_PR_IN + T], a1);
    let h_nxt5 = c_horner_fwd(b, &nxt[5..T], a1);
    let h_me5 = c_horner_fwd(b, &t_me3[5..T], a1);
    a_cur = b.ef_mul(a_cur, a11);
    a_cur = b.ef_fma(is_perm_a, h_prin5, a_cur);
    a_cur = b.ef_fma(is_perm_b, h_nxt5, a_cur);
    let rhs5 = b.ef_mul(gate_ab, h_me5);
    acc = Some(b.ef_sub(a_cur, rhs5));

    // ==================== Group 3: `T_U10`, `T_RAM`, `BOOT`, `EXEC_START`, `TAG_F12` & Zeros ====================
    let clk4 = b.ef_mul(clk, k.f4);
    let d_u0 = b.ef_sub(col[COL_PC], clk4);
    let clk4p1 = b.ef_add(clk4, one);
    let d_u1 = b.ef_sub(col[COL_F1_A], clk4p1);
    let clk4p2 = b.ef_add(clk4, k.f2);
    let d_u2 = b.ef_sub(col[COL_F2_A], clk4p2);
    let clk4p3 = b.ef_add(clk4, k.f3);
    let d_u3 = b.ef_sub(col[COL_F3_A], clk4p3);
    push_group!(a5, is_u10, &[d_u0, d_u1, d_u2, d_u3, col[COL_INSTR_PACK]]);

    let clk2 = b.ef_mul(clk, k.f2);
    let slot0 = b.ef_sub(clk2, k.f512);
    let slot1 = b.ef_add(slot0, one);
    let d_r0 = b.ef_sub(col[COL_PC], slot0);
    let d_r1 = b.ef_sub(col[COL_F1_A], slot0);
    let d_r2 = b.ef_sub(col[COL_F2_A], slot1);
    let d_r3 = b.ef_sub(col[COL_F3_A], slot1);
    let m0m1 = b.ef_sub(col[COL_M0], one);
    let m1p1 = b.ef_add(col[COL_M1], one);
    let m2m1 = b.ef_sub(col[COL_M2], one);
    let m3p1 = b.ef_add(col[COL_M3], one);
    push_group!(
        a9,
        is_ram,
        &[d_r0, col[COL_INSTR_PACK], d_r1, d_r2, d_r3, m0m1, m1p1, m2m1, m3p1]
    );

    let boot_tgts: [Wire3; T] = std::array::from_fn(|j| {
        if j == 11 {
            b.ef_sub(col[j], k.dom_wcpu_rom)
        } else {
            col[j]
        }
    });
    push_group!(a16, eq_boot_start, &boot_tgts);

    let boot_pc0_a = b.ef_fma(r0, k.f2, clk2);
    let boot_pc0 = b.ef_sub(boot_pc0_a, k.f767);
    let d_bp0 = b.ef_sub(col[COL_PC], boot_pc0);
    let pc_p1 = b.ef_add(col[COL_PC], one);
    let d_bp1 = b.ef_sub(col[COL_F1_A], pc_p1);
    let pc_p2 = b.ef_add(col[COL_PC], k.f2);
    let d_bp2 = b.ef_sub(col[COL_F2_A], pc_p2);
    let pc_p3 = b.ef_add(col[COL_PC], k.f3);
    let d_bp3 = b.ef_sub(col[COL_F3_A], pc_p3);
    push_group!(a4, boot_emit, &[d_bp0, d_bp1, d_bp2, d_bp3]);

    // Unpack `rom_hash_a`, `rom_hash_b` (saves 3 const rows vs `rom_hash_f[0..5]`!)
    let [rh0, rh1, rh2] = b.unpack3(k.rom_hash_a);
    let [rh3, rh4, _] = b.unpack3(k.rom_hash_b);
    let rh = [rh0, rh1, rh2, rh3, rh4];
    let pc_m1 = b.ef_sub(col[COL_PC], one);
    let ex_start_terms = [
        b.ef_sub(col[0], rh[0]),
        b.ef_sub(col[1], rh[1]),
        b.ef_sub(col[2], rh[2]),
        b.ef_sub(col[3], rh[3]),
        b.ef_sub(col[4], rh[4]),
        pc_m1,
        col[COL_LC],
        is_perm_b_any,
    ];
    push_group!(a8, eq_exec_start, &ex_start_terms);

    let exec_ld = b.ef_mul(is_exec_cpu, mem_ld);
    let exec_st = b.ef_mul(is_exec_cpu, mem_st);
    let exec_mem = b.ef_add(exec_ld, exec_st);
    let t12_m4 = b.ef_sub(col[COL_TAG_F12], k.f4);
    let t12_m2 = b.ef_sub(col[COL_TAG_F12], k.f2);
    let t12_m1 = b.ef_sub(col[COL_TAG_F12], one);
    let t12_m3 = b.ef_sub(col[COL_TAG_F12], k.f3);
    let is_u10_or_rng = b.ef_add(is_u10, op_range);
    let buf_or_bfbuf = b.ef_add(op_buf_any, op_pop2_any);
    let is_tag4_a = b.ef_add(is_u10_or_rng, buf_or_bfbuf);
    let is_tag4_f12 = b.ef_add(is_tag4_a, op_set_r0_hi); // op_set_r0_hi == op_abs11 + op_bf8!
    let is_ram_or_mem = b.ef_add(is_ram, exec_mem);
    let tf0 = b.ef_mul(is_tag4_f12, t12_m4);
    let tf1 = b.ef_fma(is_ram_or_mem, t12_m2, tf0);
    let tf2 = b.ef_fma(boot_emit, t12_m1, tf1);
    push!(b.ef_fma(op_pub, t12_m3, tf2));

    let g_f1_v0 = b.ef_add(is_u10_or_rng, op_pub);
    let gf1_0 = b.ef_mul(g_f1_v0, col[COL_F1_V0]);
    let pub_r0 = b.ef_mul(op_pub, col[0]);
    push!(b.ef_sub(gf1_0, pub_r0));
    let g_f1_hi = b.ef_add(g_f1_v0, boot_emit);
    push_group!(a2, g_f1_hi, &[col[COL_F1_V1], col[COL_F1_V2]]);
    let g_f1_ts = b.ef_add(g_f1_hi, buf_or_bfbuf);
    push!(b.ef_mul(g_f1_ts, col[COL_F1_TS]));

    let g_f2_v0 = b.ef_add(is_tbl_any, op_range_u33);
    push!(b.ef_mul(g_f2_v0, col[COL_F2_V0]));
    let g_f2_hi = b.ef_add(g_f2_v0, boot_emit);
    push_group!(a2, g_f2_hi, &[col[COL_F2_V1], col[COL_F2_V2]]);
    let g_f2_ts = b.ef_add(g_f2_hi, buf_or_bfbuf);
    push!(b.ef_mul(g_f2_ts, col[COL_F2_TS]));

    let g_f3_v0a = b.ef_add(is_u10, exec_mem);
    let g_f3_v0 = b.ef_add(g_f3_v0a, op_range_u33);
    push!(b.ef_mul(g_f3_v0, col[COL_F3_V0]));
    let g_f3_hi = b.ef_add(g_f3_v0, boot_emit);
    push_group!(a2, g_f3_hi, &[col[COL_F3_V1], col[COL_F3_V2]]);
    let g_f3_ts_a = b.ef_add(g_f3_hi, buf_or_bfbuf);
    let g_f3_ts = b.ef_add(g_f3_ts_a, op_bf8);
    push!(b.ef_mul(g_f3_ts, col[COL_F3_TS]));

    // ==================== Group 4: VLIW Decode, RAM, Range, Merkle3, Assert, Loop ====================
    let ld_st = b.ef_mul(mem_ld, mem_st);
    let pk = b.ef_fma(c_bf, k.f2, c_alu);
    let pk = b.ef_fma(c_dm, k.f4, pk);
    let pk = b.ef_fma(s0, k.f8, pk);
    let pk = b.ef_fma(s1, k.f16, pk);
    let pk = b.ef_fma(rb0, k.f32, pk);
    let pk = b.ef_fma(rb1, k.f64, pk);
    let pk = b.ef_fma(mem_ld, k.f128, pk);
    let pk = b.ef_fma(mem_st, k.f256, pk);
    let pk = b.ef_fma(use_ptr1, k.f512, pk);
    let pk = b.ef_fma(inc_ptr, k.f1024, pk);
    let pk = b.ef_fma(imm, k.f2048, pk);
    let d_pk = b.ef_sub(col[COL_INSTR_PACK], pk);
    let dec_terms = [
        bool_err(b, s0),
        bool_err(b, s1),
        bool_err(b, rb0),
        bool_err(b, rb1),
        bool_err(b, mem_ld),
        bool_err(b, mem_st),
        bool_err(b, use_ptr1),
        bool_err(b, inc_ptr),
        ld_st,
        d_pk,
    ];
    push_group!(a10, is_exec_cpu, &dec_terms);

    let no_mem_a = b.ef_add(c_dm, c_sys);
    let no_mem_b = b.ef_add(no_mem_a, op_rot_any);
    let cbf_rb1 = b.ef_mul(c_bf, rb1);
    let no_mem = b.ef_add(no_mem_b, cbf_rb1);
    push!(b.ef_mul(no_mem, is_mem));

    let ec_m_h = b.ef_sub(is_exec_cpu, op_halt);
    push!(b.ef_fma(is_exec_cpu, col[COL_M0], ec_m_h));
    let push_m = b.ef_mul(op_buf_push, imm);
    let m12_buf_a = b.ef_sub(op_buf_pop, push_m);
    let m12_buf_b = b.ef_add(m12_buf_a, op_pop2_any);
    let m12_buf_c = b.ef_sub(m12_buf_b, abs_m12);
    let m12_buf = b.ef_add(m12_buf_c, op_bf8);

    let m1_add_a = b.ef_add(exec_mem, op_range);
    let m1_add_b = b.ef_add(m1_add_a, op_pub);
    let m1_add = b.ef_add(m1_add_b, m12_buf);
    push!(b.ef_fma(is_exec_cpu, col[COL_M1], m1_add));
    let m2_off_a = b.ef_sub(op_range_u33, exec_mem);
    let m2_off = b.ef_add(m2_off_a, m12_buf);
    push!(b.ef_fma(is_exec_cpu, col[COL_M2], m2_off));
    let m3_off_a = b.ef_add(exec_mem, op_range_u33);
    let m3_off_b = b.ef_add(m3_off_a, m12_buf_a);
    let m3_off_c = b.ef_sub(m3_off_b, bf_buf_m3);
    let m3_off_d = b.ef_sub(m3_off_c, abs_m3);
    let m3_off = b.ef_sub(m3_off_d, op_bf8);
    push!(b.ef_fma(is_exec_cpu, col[COL_M3], m3_off));

    let u11_b0 = col[COL_U11_B0];
    let u11_b1 = col[COL_U11_B1];
    let u11_b2 = col[COL_U11_B2];
    let dt_b3 = col[COL_AUX_B1];
    let mem_or_rng = b.ef_add(exec_mem, op_range);
    let ub_errs = [bool_err(b, u11_b0), bool_err(b, u11_b1), bool_err(b, u11_b2)];
    push_group!(a3, mem_or_rng, &ub_errs);
    let be_dtb3 = bool_err(b, dt_b3);
    push!(b.ef_mul(exec_mem, be_dtb3));

    let pv0 = b.ef_mul(om_up1, col[COL_PTR0]);
    let ptr_val = b.ef_fma(use_ptr1, col[COL_PTR1], pv0);
    let om_bf = b.ef_sub(one, op_bf);
    let mem_addr = b.ef_fma(om_bf, imm, ptr_val);
    let d_ma = b.ef_sub(col[COL_F1_A], mem_addr);
    let d_f2a = b.ef_sub(col[COL_F2_A], col[COL_F1_A]);
    let clk_p1 = b.ef_add(clk, one);
    let d_f2ts = b.ef_sub(col[COL_F2_TS], clk_p1);
    let dt0 = b.ef_fma(u11_b0, k.f1024, col[COL_F3_A]);
    let dt1 = b.ef_fma(u11_b1, k.f2048, dt0);
    let dt2 = b.ef_fma(u11_b2, k.f4096, dt1);
    let dt_recon = b.ef_fma(dt_b3, k.f8192, dt2);
    let clk_m_ts = b.ef_sub(clk, col[COL_F1_TS]);
    let d_dt = b.ef_sub(clk_m_ts, dt_recon);
    push_group!(a4, exec_mem, &[d_ma, d_f2a, d_f2ts, d_dt]);

    // `exec_mem * H(F2_V) - exec_ld * H(F1_V) - exec_st * H(R0)`
    let h_f2v = c_horner_fwd(b, &col[COL_F2_V0..COL_F2_V0 + 3], a1);
    let h_f1v = c_horner_fwd(b, &col[COL_F1_V0..COL_F1_V0 + 3], a1);
    let h_r0v = c_horner_fwd(b, &col[0..3], a1);
    let am0 = b.ef_mul(acc.unwrap(), a3);
    let am1 = b.ef_fma(exec_mem, h_f2v, am0);
    let am2 = b.ef_mul(exec_ld, h_f1v);
    let am3 = b.ef_sub(am1, am2);
    let am4 = b.ef_mul(exec_st, h_r0v);
    acc = Some(b.ef_sub(am3, am4));

    let u11_l0 = b.ef_fma(u11_b0, k.f1024, col[COL_F1_A]);
    let u11_l1 = b.ef_fma(u11_b1, k.f1024, col[COL_F2_A]);
    let u11_l2 = b.ef_fma(u11_b2, k.f1024, col[COL_F3_A]);
    let r0_m_l0 = b.ef_sub(col[0], u11_l0);
    let rng_lo = b.ef_mul(op_range, r0_m_l0);
    let hi1 = b.ef_mul(u11_l1, k.f2048);
    let hi12 = b.ef_fma(u11_l2, k.pow2_22, hi1);
    let rng_hi = b.ef_mul(op_range_u33, hi12);
    push!(b.ef_sub(rng_lo, rng_hi));
    push_group!(a2, op_range, &[col[1], col[2]]);
    let d_pub_a = b.ef_sub(col[COL_F1_A], col[COL_IDX]);
    push_group!(a3, op_pub, &[d_pub_a, col[1], col[2]]);

    // Merkle3 checks (`9` constraints, factored!)
    let t01_sum = b.ef_add(m3_t0, m3_t1);
    let t_is0 = b.ef_sub(one, t01_sum);
    let mut m3_terms = [b.zero; 9];
    m3_terms[0] = bool_err(b, m3_t0);
    m3_terms[1] = bool_err(b, m3_t1);
    m3_terms[2] = b.ef_mul(m3_t0, m3_t1);
    m3_terms[3] = b.ef_sub(col[15], k.dom_node_3);
    for j in 0..5 {
        let s_a = b.ef_mul(t_is0, col[j]);
        let s_b = b.ef_fma(m3_t0, col[5 + j], s_a);
        let sel = b.ef_fma(m3_t1, col[10 + j], s_b);
        m3_terms[4 + j] = b.ef_sub(sel, col[16 + j]);
    }
    push_group!(a9, op_m3, &m3_terms);

    // ASSERT_ZERO / ASSERT_EQ_PTR0 / ASSERT_R56_EQ_R12 / ASSERT_R1_EQ_PTR0 (`9` constraints, factored!)
    let op_az_hi = b.ef_mul(op_assert_z, inc_ptr);
    let op_az_lo = b.ef_sub(op_assert_z, op_az_hi);
    let up_p0 = b.ef_mul(use_ptr1, col[COL_PTR0]);
    let r0_m_up = b.ef_sub(col[0], up_p0);
    push_group!(a3, op_az_lo, &[r0_m_up, col[1], col[2]]);
    let mut az_hi_terms = [b.zero; 6];
    for l in 0..3 {
        let d51 = b.ef_sub(col[16 + l], col[3 + l]);
        let d1p = if l == 0 {
            b.ef_sub(col[3], col[COL_PTR0])
        } else {
            col[3 + l]
        };
        let t0 = b.ef_mul(om_up1, d51);
        az_hi_terms[2 * l] = b.ef_fma(use_ptr1, d1p, t0);
        let d62 = b.ef_sub(col[19 + l], col[6 + l]);
        az_hi_terms[2 * l + 1] = b.ef_mul(om_up1, d62);
    }
    push_group!(a6, op_az_hi, &az_hi_terms);

    // LOOP_DEC (`5` constraints, factored!)
    let inv_lc = col[COL_F1_V0];
    let lc_zero = col[COL_F1_V1];
    let om_lc_z = b.ef_sub(one, lc_zero);
    let be_lcz = bool_err(b, lc_zero);
    let lcz_lc = b.ef_mul(lc_zero, col[COL_LC]);
    let lc_inv = b.ef_mul(col[COL_LC], inv_lc);
    let d_lci = b.ef_sub(lc_inv, om_lc_z);
    let lc_m1 = b.ef_sub(col[COL_LC], one);
    let exp_lc = b.ef_mul(om_lc_z, lc_m1);
    let d_nlc = b.ef_sub(nxt[COL_LC], exp_lc);
    let l_pc0 = b.ef_mul(lc_zero, pc_p1);
    let l_pc = b.ef_fma(om_lc_z, imm, l_pc0);
    let d_lpc = b.ef_sub(nxt[COL_PC], l_pc);
    push_group!(a5, op_loop, &[be_lcz, lcz_lc, d_lci, d_nlc, d_lpc]);

    // ==================== 4f. SIMD & `TAG_BUF` Streaming Ops (`83` constraints, grouped!) ====================
    // 4f-1. Unified `TAG_BUF` address checks (`3` constraints)
    let ptr0_buf = b.ef_add(col[COL_PTR0], k.f2048);
    let ptr1_buf = b.ef_add(col[COL_PTR1], k.f2048);
    let ptr_sel_buf = b.ef_add(ptr_val, k.f2048);
    let buf_p0_a = b.ef_add(op_pop2_any, abs_m12);
    let buf_p0_ops = b.ef_add(buf_p0_a, op_bf8);
    let d_f1a_sel = b.ef_sub(col[COL_F1_A], ptr_sel_buf);
    let d_f1a_p0 = b.ef_sub(col[COL_F1_A], ptr0_buf);
    let ca1_0 = b.ef_mul(op_buf_any, d_f1a_sel);
    push!(b.ef_fma(buf_p0_ops, d_f1a_p0, ca1_0));
    let f1a_p1 = b.ef_add(col[COL_F1_A], one);
    let d_f2a_b = b.ef_sub(col[COL_F2_A], f1a_p1);
    let g_a2 = b.ef_add(op_buf_any, buf_p0_ops);
    push!(b.ef_mul(g_a2, d_f2a_b));
    let f1a_p2 = b.ef_add(col[COL_F1_A], k.f2);
    let d_f3a_2 = b.ef_sub(col[COL_F3_A], f1a_p2);
    let d_f3a_p1 = b.ef_sub(col[COL_F3_A], ptr1_buf);
    let g_a3_seq = b.ef_add(op_buf_any, abs_m3);
    let g_a3_p1 = b.ef_add(bf_buf_m3, op_bf8);
    let ca3_0 = b.ef_mul(g_a3_seq, d_f3a_2);
    push!(b.ef_fma(g_a3_p1, d_f3a_p1, ca3_0));

    // 4f-2. `BUF_POP3` (`22` constraints under `op_buf_pop` + `3` under `op_pop_eq`!)
    let b_m1 = col[COL_AUX_B1];
    let b_m2 = col[COL_AUX_B2];
    let bm12 = b.ef_add(b_m1, b_m2);
    let b_m0 = b.ef_sub(one, bm12);
    let mut pop22 = [b.zero; 22];
    pop22[0] = bool_err(b, b_m1);
    pop22[1] = bool_err(b, b_m2);
    pop22[2] = b.ef_mul(b_m1, b_m2);
    let b1_2b2 = b.ef_fma(b_m2, k.f2, b_m1);
    pop22[3] = b.ef_sub(imm, b1_2b2);

    let f1_v = [col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2]];
    let f2_v = [col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2]];
    let f3_v = [col[COL_F3_V0], col[COL_F3_V1], col[COL_F3_V2]];
    let f_vs = [f1_v, f2_v, f3_v];
    let mut pop_es = [[b.zero; 3]; 3];
    for idx_k in 0..3 {
        let uk = col[3 + idx_k];
        let two_u_m1 = b.ef_fma(uk, k.f2, b.neg_one);
        let om_u = b.ef_sub(one, uk);
        for l in 0..3 {
            let ek = col[COL_SCR + 6 + 3 * idx_k + l];
            pop_es[idx_k][l] = ek;
            let rhs = if l == 0 {
                b.ef_fma(two_u_m1, f_vs[idx_k][l], om_u)
            } else {
                b.ef_mul(two_u_m1, f_vs[idx_k][l])
            };
            let b2_rhs = b.ef_mul(b_m2, rhs);
            pop22[4 + 3 * idx_k + l] = b.ef_sub(ek, b2_rhs);
        }
    }
    let r0_reg = [col[0], col[1], col[2]];
    let r1_reg = [col[3], col[4], col[5]];
    let r2_reg = [col[6], col[7], col[8]];
    let r3_reg = [col[9], col[10], col[11]];
    let r4_reg = [col[12], col[13], col[14]];
    let r5_reg = [col[16], col[17], col[18]];

    let pop_a0: [Wire3; 3] = std::array::from_fn(|l| {
        let t = b.ef_mul(b_m1, r3_reg[l]);
        b.ef_fma(b_m2, pop_es[0][l], t)
    });
    let pop_a1: [Wire3; 3] = std::array::from_fn(|l| {
        let t = b.ef_mul(b_m1, r3_reg[l]);
        b.ef_fma(b_m2, pop_es[1][l], t)
    });
    let pop_a2: [Wire3; 3] = std::array::from_fn(|l| {
        let t = b.ef_mul(b_m1, r3_reg[l]);
        b.ef_fma(b_m2, pop_es[2][l], t)
    });
    let scr0 = [col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2]];
    let scr1 = [col[COL_SCR + 3], col[COL_SCR + 4], col[COL_SCR + 5]];
    let pop_ma = c_e3_mul(b, r0_reg, pop_a0, k.f7);
    let pop_mb = c_e3_mul(b, scr0, pop_a1, k.f7);
    let pop_mc = c_e3_mul(b, scr1, pop_a2, k.f7);
    for l in 0..3 {
        let rhs = b.ef_fma(b_m1, f1_v[l], pop_ma[l]);
        pop22[13 + l] = b.ef_sub(scr0[l], rhs);
    }
    for l in 0..3 {
        let rhs = b.ef_fma(b_m1, f2_v[l], pop_mb[l]);
        pop22[16 + l] = b.ef_sub(scr1[l], rhs);
    }
    for l in 0..3 {
        let t = b.ef_fma(b_m0, r0_reg[l], pop_mc[l]);
        let rhs = b.ef_fma(b_m1, f3_v[l], t);
        pop22[19 + l] = b.ef_sub(nxt[l], rhs);
    }
    push_group!(a22, op_buf_pop, &pop22);

    let op_pop_eq = b.ef_mul(op_buf_pop, b_m2);
    let op_pop_horner = b.ef_mul(op_buf_pop, b_m1);
    let op_pop_r567 = b.ef_mul(op_buf_pop, b_m0);
    let c5_sq = b.ef_mul(col[5], col[5]);
    let n3_sq = b.ef_mul(nxt[3], nxt[3]);
    let n4_sq = b.ef_mul(nxt[4], nxt[4]);
    let eq_sq_terms = [
        b.ef_sub(nxt[3], c5_sq),
        b.ef_sub(nxt[4], n3_sq),
        b.ef_sub(nxt[5], n4_sq),
    ];
    push_group!(a3, op_pop_eq, &eq_sq_terms);

    // 4f-3. `BUF_POP2_BF_PUSH` (`3`) + `MLE_PAIR` (`3`) + `SC2_STEP` (`6`) + `U_POW_INV` (`8`)
    let rw: [Wire3; 3] = std::array::from_fn(|l| b.ef_mul(r3_reg[l], imm));
    let bf_buf_diff: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(f1_v[l], f2_v[l]));
    let p_bf_buf = c_e3_mul(b, bf_buf_diff, rw, k.f7);
    let dst_pop2: [Wire3; 3] = std::array::from_fn(|l| {
        let d_a = b.ef_mul(use_ptr1, nxt[l]);
        b.ef_fma(om_up1, f3_v[l], d_a)
    });
    let bf_buf_terms: [Wire3; 3] = std::array::from_fn(|l| {
        let f12 = b.ef_add(f1_v[l], f2_v[l]);
        let out_l = b.ef_add(f12, p_bf_buf[l]);
        b.ef_sub(dst_pop2[l], out_l)
    });
    push_group!(a3, op_bf_buf, &bf_buf_terms);

    let p_mle = c_e3_mul(b, f2_v, r3_reg, k.f7);
    let mle_terms: [Wire3; 3] = std::array::from_fn(|l| {
        let out_l = b.ef_add(f1_v[l], p_mle[l]);
        b.ef_sub(dst_pop2[l], out_l)
    });
    push_group!(a3, op_mle, &mle_terms);

    let r6_reg = [col[19], col[20], col[21]];
    let p_sc_a = c_e3_mul(b, r1_reg, r6_reg, k.f7);
    let p_sc_b = c_e3_mul(b, r1_reg, scr0, k.f7);
    let mut sc2_terms = [b.zero; 6];
    for l in 0..3 {
        let c1_a = b.ef_fma(r5_reg[l], k.neg2, r0_reg[l]);
        let c1_l = b.ef_sub(c1_a, r6_reg[l]);
        let rhs_s = b.ef_add(c1_l, p_sc_a[l]);
        sc2_terms[2 * l] = b.ef_sub(scr0[l], rhs_s);
        let rhs_n = b.ef_add(r5_reg[l], p_sc_b[l]);
        sc2_terms[2 * l + 1] = b.ef_sub(nxt[l], rhs_n);
    }
    push_group!(a6, op_sc2, &sc2_terms);

    let up_y = col[22];
    let up_u = col[0];
    let up_y2 = col[COL_SCR];
    let up_y4 = col[COL_SCR + 1];
    let up_y8 = col[COL_SCR + 2];
    let up_y16 = col[COL_SCR + 3];
    let up_y32 = col[COL_SCR + 4];
    let up_u2 = col[COL_SCR + 5];
    let up_u4 = col[COL_SCR + 6];
    let up_y_sq = b.ef_mul(up_y, up_y);
    let up_y2_sq = b.ef_mul(up_y2, up_y2);
    let up_y4_sq = b.ef_mul(up_y4, up_y4);
    let up_y8_sq = b.ef_mul(up_y8, up_y8);
    let up_y16_sq = b.ef_mul(up_y16, up_y16);
    let up_u_sq = b.ef_mul(up_u, up_u);
    let up_u2_sq = b.ef_mul(up_u2, up_u2);
    let up_yd = b.ef_sub(up_y32, up_y16);
    let up_ypow = b.ef_fma(rb0, up_yd, up_y16);
    let up_inv_err = b.ef_fma(up_ypow, up_u, b.neg_one);
    let upow_terms = [
        b.ef_sub(up_y2, up_y_sq),
        b.ef_sub(up_y4, up_y2_sq),
        b.ef_sub(up_y8, up_y4_sq),
        b.ef_sub(up_y16, up_y8_sq),
        b.ef_sub(up_y32, up_y16_sq),
        b.ef_sub(up_u2, up_u_sq),
        b.ef_sub(up_u4, up_u2_sq),
        up_inv_err,
    ];
    push_group!(a8, op_upow, &upow_terms);

    // 4f-4. `ABS11_PACK4` carry bindings (`5` constraints, factored!)
    let op_abs_c0 = b.ef_mul(op_abs11, abs_c0);
    let op_abs_c1 = b.ef_mul(op_abs11, abs_c1);
    let op_abs_c2 = b.ef_mul(op_abs11, abs_c2);
    let op_abs_c3 = b.ef_mul(op_abs11, abs_c3);
    let f1_m_r5: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(f1_v[l], r5_reg[l]));
    push_group!(a3, op_abs_c1, &f1_m_r5);
    push_group!(a2, op_abs_c2, &f1_m_r5[0..2]);

    // 4f-5. `BF_BASE8_TO_1` (`31` constraints, factored!)
    let mut bf8_terms = [b.zero; 31];
    let tw0_imm = [col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2]];
    for l in 0..3 {
        let p = b.ef_mul(r3_reg[l], imm);
        bf8_terms[l] = b.ef_sub(tw0_imm[l], p);
    }
    let b8_v = [
        col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2], col[COL_F1_TS],
        col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2], col[COL_F2_TS],
    ];
    let mut b8_e = [[b.zero; 3]; 4];
    for j in 0..4 {
        let s0_j = b.ef_add(b8_v[2 * j], b8_v[2 * j + 1]);
        let d0_raw = b.ef_sub(b8_v[2 * j], b8_v[2 * j + 1]);
        let d0_c = if j == 0 {
            d0_raw
        } else {
            b.ef_mul(d0_raw, k.bf8_c0[j])
        };
        for l in 0..3 {
            let ejl = col[COL_SCR + 3 + 3 * j + l];
            b8_e[j][l] = ejl;
            let rhs = if l == 0 {
                b.ef_fma(tw0_imm[l], d0_c, s0_j)
            } else {
                b.ef_mul(tw0_imm[l], d0_c)
            };
            bf8_terms[3 + 3 * j + l] = b.ef_sub(ejl, rhs);
        }
    }
    let b8_imm2 = col[COL_SCR + 24];
    let imm_sq = b.ef_mul(imm, imm);
    bf8_terms[15] = b.ef_sub(b8_imm2, imm_sq);
    let tw1_rot = [col[COL_SCR + 15], col[COL_SCR + 16], col[COL_SCR + 17]];
    for l in 0..3 {
        let p = b.ef_mul(r4_reg[l], b8_imm2);
        bf8_terms[16 + l] = b.ef_sub(tw1_rot[l], p);
    }
    let b8_imm4 = b.ef_mul(b8_imm2, b8_imm2);
    let tw2_rot = [col[COL_SCR + 25], col[COL_SCR + 26], col[COL_SCR + 27]];
    for l in 0..3 {
        let p = b.ef_mul(r5_reg[l], b8_imm4);
        bf8_terms[19 + l] = b.ef_sub(tw2_rot[l], p);
    }
    let b8_c0_w = [col[COL_SCR + 18], col[COL_SCR + 19], col[COL_SCR + 20]];
    let b8_c1_w = [col[COL_SCR + 21], col[COL_SCR + 22], col[COL_SCR + 23]];
    let d_e01: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(b8_e[0][l], b8_e[1][l]));
    let p_c0 = c_e3_mul(b, d_e01, tw1_rot, k.f7);
    for l in 0..3 {
        let s = b.ef_add(b8_e[0][l], b8_e[1][l]);
        let r = b.ef_add(s, p_c0[l]);
        bf8_terms[22 + l] = b.ef_sub(b8_c0_w[l], r);
    }
    let d_e23: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(b8_e[2][l], b8_e[3][l]));
    let tw1_c1: [Wire3; 3] = std::array::from_fn(|l| b.ef_mul(tw1_rot[l], k.bf8_c1_1));
    let p_c1 = c_e3_mul(b, d_e23, tw1_c1, k.f7);
    for l in 0..3 {
        let s = b.ef_add(b8_e[2][l], b8_e[3][l]);
        let r = b.ef_add(s, p_c1[l]);
        bf8_terms[25 + l] = b.ef_sub(b8_c1_w[l], r);
    }
    let d_c01: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(b8_c0_w[l], b8_c1_w[l]));
    let p_c2 = c_e3_mul(b, d_c01, tw2_rot, k.f7);
    for l in 0..3 {
        let s = b.ef_add(b8_c0_w[l], b8_c1_w[l]);
        let r = b.ef_add(s, p_c2[l]);
        bf8_terms[28 + l] = b.ef_sub(f3_v[l], r);
    }
    push_group!(a31, op_bf8, &bf8_terms);

    // 4f-6. `SPONGE_CTL` reset (`16` constraints, factored!)
    // `op_spg_reset * H(nxt[0..16]) - spg_fs * a12 * H(dom_fs_f[0..4]) - spg_leaf * (a4 * dom_leaf + a3 * imm)`!
    let h_nxt16 = c_horner_fwd(b, &nxt[0..T], a1);
    let h_dom_fs = c_horner_fwd(b, &k.dom_fs_f, a1);
    let a12 = b.ef_mul(a8, a4);
    let spg_fs_a12 = b.ef_mul(spg_fs, a12);
    let spg_fs_term = b.ef_mul(spg_fs_a12, h_dom_fs);
    let leaf_inner = b.ef_fma(k.dom_leaf, a1, imm);
    let leaf_a3 = b.ef_mul(leaf_inner, a3);
    let spg_leaf_term = b.ef_mul(spg_leaf, leaf_a3);
    let spg_rhs = b.ef_add(spg_fs_term, spg_leaf_term);
    let a_spg0 = b.ef_mul(acc.unwrap(), a16);
    let a_spg1 = b.ef_fma(op_spg_reset, h_nxt16, a_spg0);
    acc = Some(b.ef_sub(a_spg1, spg_rhs));

    // ==================== Group 5: State Transitions (30 constraints, factored!) ====================
    let p_mul = c_e3_mul(b, r1_reg, r2_reg, k.f7);
    let eq_term: [Wire3; 3] = std::array::from_fn(|lane| {
        let r12 = b.ef_add(r1_reg[lane], r2_reg[lane]);
        let base = if lane == 0 {
            b.ef_sub(one, r12)
        } else {
            b.ef_neg(r12)
        };
        b.ef_fma(p_mul[lane], k.f2, base)
    });
    let p_eq = c_e3_mul(b, r0_reg, eq_term, k.f7);
    let diff12: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(r1_reg[l], r2_reg[l]));
    let p_bf = c_e3_mul(b, diff12, rw, k.f7);

    let gs0 = b.ef_sub(is_exec_cpu, op_perm);
    let gs1 = b.ef_sub(gs0, op_m3);
    let gs2 = b.ef_sub(gs1, op_m3_start);
    let gs3 = b.ef_sub(gs2, op_halt);
    let gs4 = b.ef_sub(gs3, op_spg_reset);
    let gate_s = b.ef_add(gs4, boot_emit);

    let op_bf_buf_r0 = b.ef_mul(op_pop2_any, use_ptr1);
    let gr0_a = b.ef_sub(gate_s, op_adv);
    let gr0_b = b.ef_sub(gr0_a, op_buf_pop);
    let gr0_c = b.ef_sub(gr0_b, op_bf_buf_r0);
    let gate_r0 = b.ef_sub(gr0_c, op_sc2);
    let gate_r1 = b.ef_sub(gate_s, op_pop_eq);

    let om_mld_rb1_a = b.ef_add(mem_ld, rb1);
    let om_mld_rb1 = b.ef_sub(one, om_mld_rb1_a);
    let cbf_s00_rb0 = b.ef_mul(cbf_s00, rb0);
    let op_eq_step = b.ef_mul(cbf_s00_rb0, om_mld_rb1);

    let w_boot = [col[COL_INSTR_PACK], col[COL_F1_V0], col[COL_F2_V0], col[COL_F3_V0]];

    // Precompute `ABS11_PACK4` 11-lane sponge add deltas!
    let abs_a0 = [
        col[COL_F1_V0], col[COL_F1_V1], col[COL_F1_V2], col[COL_F1_TS],
        col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2], col[COL_F2_TS],
        col[COL_SCR], col[COL_SCR + 1], col[COL_SCR + 2],
    ];
    let abs_a1 = [
        col[COL_F1_TS], col[COL_F2_V0], col[COL_F2_V1], col[COL_F2_V2],
        col[COL_F2_TS], col[COL_F3_V0], col[COL_F3_V1], col[COL_F3_V2],
        col[COL_F3_TS], col[COL_SCR], col[COL_SCR + 1],
    ];
    let abs_a2 = [
        col[COL_F1_V2], col[COL_F1_TS], col[COL_F2_V0], col[COL_F2_V1],
        col[COL_F2_V2], col[COL_F2_TS], col[COL_F3_V0], col[COL_F3_V1],
        col[COL_F3_V2], col[COL_F3_TS], col[COL_SCR],
    ];
    // Factor per-register Horner of `abs_delta` directly (`3` FMAs per register instead of `33`!)
    let h_abs_r0_c0 = c_horner_fwd(b, &abs_a0[0..3], a1);
    let h_abs_r0_c1 = c_horner_fwd(b, &abs_a1[0..3], a1);
    let h_abs_r0_c2 = c_horner_fwd(b, &abs_a2[0..3], a1);
    let h_abs_r0_c3 = b.ef_mul(col[COL_SCR], a2);

    // R0 (3 constraints, factored!)
    let mut nr0 = [b.zero; 3];
    let mut d_alu_v = [b.zero; 3];
    let mut d_bf_v = [b.zero; 3];
    for lane in 0..3 {
        let r1p2 = b.ef_add(r1_reg[lane], r2_reg[lane]);
        let r1p2_m_r0 = b.ef_sub(r1p2, r0_reg[lane]);
        let r1m2_m_r0 = b.ef_sub(diff12[lane], r0_reg[lane]);
        let pmul_m_r0 = b.ef_sub(p_mul[lane], r0_reg[lane]);
        let da0 = b.ef_mul(sub00, p_mul[lane]);
        let da1 = b.ef_fma(sub10, r1p2_m_r0, da0);
        let da2 = b.ef_fma(sub01, r1m2_m_r0, da1);
        d_alu_v[lane] = b.ef_fma(sub11, pmul_m_r0, da2);

        let peq_m_r0 = b.ef_sub(p_eq[lane], r0_reg[lane]);
        let bf_t = b.ef_add(r1p2_m_r0, p_bf[lane]);
        let r7_m_r0 = b.ef_sub(col[22 + lane], r0_reg[lane]);
        let imm_m_r0 = if lane == 0 {
            b.ef_sub(imm, r0_reg[0])
        } else {
            b.ef_neg(r0_reg[lane])
        };
        let upow_m_r0 = if lane == 0 {
            b.ef_sub(one, r0_reg[0])
        } else {
            b.ef_neg(r0_reg[lane])
        };
        let db0 = b.ef_mul(op_eq_step, peq_m_r0);
        let db1 = b.ef_fma(op_bf, bf_t, db0);
        let db2 = b.ef_fma(op_rot, r7_m_r0, db1);
        let db3 = b.ef_fma(op_upow, upow_m_r0, db2);
        d_bf_v[lane] = b.ef_fma(op_set_r0_imm, imm_m_r0, db3);
        nr0[lane] = b.ef_sub(nxt[lane], r0_reg[lane]);
    }
    let h_nr0 = c_horner_fwd(b, &nr0, a1);
    let h_dalu = c_horner_fwd(b, &d_alu_v, a1);
    let h_dbf = c_horner_fwd(b, &d_bf_v, a1);
    let h_c16 = c_horner_fwd(b, &col[16..19], a1);
    let h_f1v_g5 = c_horner_fwd(b, &f1_v, a1);
    let h_wb0 = c_horner_fwd(b, &w_boot[0..3], a1);
    let dl_r0 = b.ef_fma(c_alu, h_dalu, h_dbf);
    let dl_r0 = b.ef_fma(op_dm_abs, h_c16, dl_r0);
    let dl_r0 = b.ef_fma(op_buf_push, h_f1v_g5, dl_r0);
    let dl_r0 = b.ef_fma(op_abs_c0, h_abs_r0_c0, dl_r0);
    let dl_r0 = b.ef_fma(op_abs_c1, h_abs_r0_c1, dl_r0);
    let dl_r0 = b.ef_fma(op_abs_c2, h_abs_r0_c2, dl_r0);
    let dl_r0 = b.ef_fma(op_abs_c3, h_abs_r0_c3, dl_r0);
    let dl_r0 = b.ef_fma(boot_emit0, h_wb0, dl_r0);
    let ar0 = b.ef_mul(acc.unwrap(), a3);
    let ar0 = b.ef_fma(gate_r0, h_nr0, ar0);
    acc = Some(b.ef_sub(ar0, dl_r0));

    // R1 (3 constraints, factored!)
    let w_ld_r2 = b.ef_mul(exec_ld, rb0);
    let w_ld_r1 = b.ef_sub(exec_ld, w_ld_r2);
    let nr1: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(nxt[3 + l], col[3 + l]));
    let lv1: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(col[COL_F1_V0 + l], col[3 + l]));
    let h_nr1 = c_horner_fwd(b, &nr1, a1);
    let h_lv1 = c_horner_fwd(b, &lv1, a1);
    let h_c19 = c_horner_fwd(b, &col[19..22], a1);
    let h_f2v_g5 = c_horner_fwd(b, &f2_v, a1);
    let h_abs_r1_c0 = c_horner_fwd(b, &abs_a0[3..6], a1);
    let h_abs_r1_c1 = c_horner_fwd(b, &abs_a1[3..6], a1);
    let h_abs_r1_c2 = c_horner_fwd(b, &abs_a2[3..6], a1);
    let h_wb1_b = b.ef_fma(w_boot[0], a1, w_boot[1]);
    let wb1_a = b.ef_mul(w_boot[3], a2);
    let up_r1 = [
        b.ef_sub(up_u, col[3]),
        b.ef_sub(up_u2, col[4]),
        b.ef_sub(up_u4, col[5]),
    ];
    let h_up_r1 = c_horner_fwd(b, &up_r1, a1);
    let dl_r1 = b.ef_mul(w_ld_r1, h_lv1);
    let dl_r1 = b.ef_fma(op_upow, h_up_r1, dl_r1);
    let dl_r1 = b.ef_fma(op_dm_abs, h_c19, dl_r1);
    let dl_r1 = b.ef_fma(op_buf_push, h_f2v_g5, dl_r1);
    let dl_r1 = b.ef_fma(op_abs_c0, h_abs_r1_c0, dl_r1);
    let dl_r1 = b.ef_fma(op_abs_c1, h_abs_r1_c1, dl_r1);
    let dl_r1 = b.ef_fma(op_abs_c2, h_abs_r1_c2, dl_r1);
    let dl_r1 = b.ef_fma(boot_emit0, wb1_a, dl_r1);
    let dl_r1 = b.ef_fma(boot_emit1, h_wb1_b, dl_r1);
    let ar1 = b.ef_mul(acc.unwrap(), a3);
    let ar1 = b.ef_fma(gate_r1, h_nr1, ar1);
    acc = Some(b.ef_sub(ar1, dl_r1));

    // R2 (3 constraints, factored!)
    let nr2: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(nxt[6 + l], col[6 + l]));
    let lv2: [Wire3; 3] = std::array::from_fn(|l| b.ef_sub(col[COL_F1_V0 + l], col[6 + l]));
    let h_nr2 = c_horner_fwd(b, &nr2, a1);
    let h_lv2 = c_horner_fwd(b, &lv2, a1);
    let h_c22 = c_horner_fwd(b, &col[22..25], a1);
    let h_f3v_g5 = c_horner_fwd(b, &f3_v, a1);
    let h_abs_r2_c0 = c_horner_fwd(b, &abs_a0[6..9], a1);
    let h_abs_r2_c1 = c_horner_fwd(b, &abs_a1[6..9], a1);
    let h_abs_r2_c2 = c_horner_fwd(b, &abs_a2[6..9], a1);
    let h_wb2 = b.ef_fma(w_boot[2], a1, w_boot[3]);
    let h_wb2 = b.ef_mul(h_wb2, a1);
    let dl_r2 = b.ef_mul(w_ld_r2, h_lv2);
    let dl_r2 = b.ef_fma(op_dm_abs, h_c22, dl_r2);
    let dl_r2 = b.ef_fma(op_buf_push, h_f3v_g5, dl_r2);
    let dl_r2 = b.ef_fma(op_abs_c0, h_abs_r2_c0, dl_r2);
    let dl_r2 = b.ef_fma(op_abs_c1, h_abs_r2_c1, dl_r2);
    let dl_r2 = b.ef_fma(op_abs_c2, h_abs_r2_c2, dl_r2);
    let dl_r2 = b.ef_fma(boot_emit1, h_wb2, dl_r2);
    let ar2 = b.ef_mul(acc.unwrap(), a3);
    let ar2 = b.ef_fma(gate_s, h_nr2, ar2);
    acc = Some(b.ef_sub(ar2, dl_r2));

    // R3, R4 (6 constraints, factored!)
    let nr34 = [
        b.ef_sub(nxt[9], col[9]),
        b.ef_sub(nxt[10], col[10]),
        b.ef_sub(nxt[11], col[11]),
        b.ef_sub(nxt[12], col[12]),
        b.ef_sub(nxt[13], col[13]),
        b.ef_sub(nxt[14], col[14]),
    ];
    let rs34 = [
        b.ef_sub(col[0], col[9]),
        b.ef_sub(col[1], col[10]),
        b.ef_sub(col[2], col[11]),
        b.ef_sub(col[9], col[12]),
        b.ef_sub(col[10], col[13]),
        b.ef_sub(col[11], col[14]),
    ];
    let h_nr34 = c_horner_fwd(b, &nr34, a1);
    let h_rs34 = c_horner_fwd(b, &rs34, a1);
    let h_abs_r3_c0 = b.ef_fma(abs_a0[9], a1, abs_a0[10]);
    let h_abs_r3_c1 = b.ef_fma(abs_a1[9], a1, abs_a1[10]);
    let h_abs_r3_c2 = b.ef_fma(abs_a2[9], a1, abs_a2[10]);
    let h_abs_r3 = b.ef_mul(op_abs_c0, h_abs_r3_c0);
    let h_abs_r3 = b.ef_fma(op_abs_c1, h_abs_r3_c1, h_abs_r3);
    let h_abs_r3 = b.ef_fma(op_abs_c2, h_abs_r3_c2, h_abs_r3);
    let h_abs_r3_sh = b.ef_mul(h_abs_r3, a4); // positions 0, 1 of 6 -> shifted by a^4!
    let h_f123_sum_a = b.ef_add(h_f1v_g5, h_f2v_g5);
    let h_f123_sum = b.ef_add(h_f123_sum_a, h_f3v_g5);
    let up_34 = [
        b.ef_sub(up_y, col[9]),
        b.ef_neg(col[10]),
        b.ef_neg(col[11]),
        b.ef_sub(up_y2, col[12]),
        b.ef_neg(col[13]),
        b.ef_neg(col[14]),
    ];
    let h_up_34 = c_horner_fwd(b, &up_34, a1);
    let dl_34 = b.ef_fma(op_rot, h_rs34, h_abs_r3_sh);
    let dl_34 = b.ef_fma(op_upow, h_up_34, dl_34);
    let dl_34 = b.ef_fma(op_pop_horner, h_f123_sum, dl_34);
    let ar34 = b.ef_mul(acc.unwrap(), a6);
    let ar34 = b.ef_fma(gate_s, h_nr34, ar34);
    acc = Some(b.ef_sub(ar34, dl_34));

    // IDX (1 constraint)
    let set_rb1 = b.ef_mul(op_set_sc_reg, rb1);
    let set_rb0 = b.ef_mul(op_set_sc_reg, rb0);
    let w_sc11 = b.ef_mul(set_rb1, rb0);
    let w_sc01 = b.ef_sub(set_rb1, w_sc11);
    let w_sc10 = b.ef_sub(set_rb0, w_sc11);
    let w_sc00_a = b.ef_sub(op_set_sc_reg, set_rb0);
    let w_sc00 = b.ef_sub(w_sc00_a, w_sc01);

    let d_idx = b.ef_sub(nxt[COL_IDX], col[COL_IDX]);
    let t_idx0 = b.ef_mul(gate_s, d_idx);
    let t_idx1 = b.ef_sub(t_idx0, op_pub);
    let imm_m_idx = b.ef_sub(imm, col[COL_IDX]);
    let t_idx2 = b.ef_mul(w_sc00, imm_m_idx);
    push!(b.ef_sub(t_idx1, t_idx2));

    // R5[0..3], R6[0..2] (5 constraints, factored! Reuse `dm_diffs` from FR3!)
    let gate_r67_hi = b.ef_sub(is_exec_win, op_halt);
    let gate_r56_lo = b.ef_sub(gate_r67_hi, is_perm_b_dm);
    let save_s05_a = b.ef_add(op_m3_start, enter_b_dm);
    let save_s05 = b.ef_add(save_s05_a, spg_sqz);
    let rs56: [Wire3; 5] = std::array::from_fn(|j| {
        let rot_src = if j < 3 { col[12 + j] } else { col[16 + (j - 3)] };
        b.ef_sub(rot_src, col[16 + j])
    });
    let ss56: [Wire3; 5] = std::array::from_fn(|j| b.ef_sub(col[j], col[16 + j]));
    let ps56: [Wire3; 5] = std::array::from_fn(|j| {
        let src = if j < 3 { f1_v[j] } else { f2_v[j - 3] };
        b.ef_sub(src, col[16 + j])
    });
    let ac0_56: [Wire3; 3] = std::array::from_fn(|j| b.ef_sub(col[COL_SCR + j], col[16 + j]));
    let ac1_56 = [
        ac0_56[0],
        ac0_56[1],
        b.ef_neg(col[18]),
    ];
    let h_rs56 = c_horner_fwd(b, &rs56, a1);
    let h_ss56 = c_horner_fwd(b, &ss56, a1);
    let h_ps56 = c_horner_fwd(b, &ps56, a1);
    let h_ac0_56 = c_horner_fwd(b, &ac0_56, a1);
    let h_ac1_56 = c_horner_fwd(b, &ac1_56, a1);
    let h_ac_56_a = b.ef_mul(op_abs_c0, h_ac0_56);
    let h_ac_56_b = b.ef_fma(op_abs_c1, h_ac1_56, h_ac_56_a);
    let h_ac_56 = b.ef_mul(h_ac_56_b, a2); // positions 0..3 of 5 -> shifted by a^2!
    let up_56 = [
        b.ef_sub(up_y4, col[16]),
        b.ef_neg(col[17]),
        b.ef_neg(col[18]),
        b.ef_sub(up_y8, col[19]),
        b.ef_neg(col[20]),
    ];
    let h_up_56 = c_horner_fwd(b, &up_56, a1);
    let dl_56 = b.ef_fma(op_rot, h_rs56, h_ac_56);
    let dl_56 = b.ef_fma(op_upow, h_up_56, dl_56);
    let dl_56 = b.ef_fma(save_s05, h_ss56, dl_56);
    let dl_56 = b.ef_fma(op_pop_r567, h_ps56, dl_56);
    let ar56 = b.ef_mul(acc.unwrap(), a5);
    let ar56 = b.ef_fma(gate_r56_lo, h_dm05, ar56);
    acc = Some(b.ef_sub(ar56, dl_56));

    // R6[2], R7[0..3] (4 constraints, factored!)
    let m3_w = col[23];
    let m3_w2 = b.ef_mul(m3_w, m3_w);
    let m3_w3 = b.ef_mul(m3_w2, m3_w);
    let fac_a = b.ef_fma(m3_t0, m3_w, t_is0);
    let m3_fac = b.ef_fma(m3_t1, m3_w2, fac_a);
    let m3_y_next = b.ef_mul(col[22], m3_fac);

    let nr67 = [
        b.ef_sub(nxt[21], col[21]),
        b.ef_sub(nxt[22], col[22]),
        b.ef_sub(nxt[23], col[23]),
        b.ef_sub(nxt[24], col[24]),
    ];
    let rs67 = [
        b.ef_sub(col[18], col[21]),
        b.ef_sub(col[19], col[22]),
        b.ef_sub(col[20], col[23]),
        b.ef_sub(col[21], col[24]),
    ];
    let sq67 = [
        b.ef_sub(col[5], col[21]),
        b.ef_sub(col[6], col[22]),
        b.ef_sub(col[7], col[23]),
        b.ef_sub(col[8], col[24]),
    ];
    let ps67 = [
        b.ef_sub(f2_v[2], col[21]),
        b.ef_sub(f3_v[0], col[22]),
        b.ef_sub(f3_v[1], col[23]),
        b.ef_sub(f3_v[2], col[24]),
    ];
    let my22 = b.ef_sub(m3_y_next, col[22]);
    let mw23 = b.ef_sub(m3_w3, col[23]);
    let h_nr67 = c_horner_fwd(b, &nr67, a1);
    let h_rs67 = c_horner_fwd(b, &rs67, a1);
    let h_sq67 = c_horner_fwd(b, &sq67, a1);
    let h_ps67 = c_horner_fwd(b, &ps67, a1);
    let h_m367 = b.ef_fma(my22, a1, mw23);
    let h_m367 = b.ef_mul(h_m367, a1);
    let up_67 = [
        b.ef_neg(col[21]),
        b.ef_sub(up_y16, col[22]),
        b.ef_neg(col[23]),
        b.ef_neg(col[24]),
    ];
    let h_up_67 = c_horner_fwd(b, &up_67, a1);
    let dl_67 = b.ef_mul(op_rot, h_rs67);
    let dl_67 = b.ef_fma(op_upow, h_up_67, dl_67);
    let dl_67 = b.ef_fma(spg_sqz, h_sq67, dl_67);
    let dl_67 = b.ef_fma(op_pop_r567, h_ps67, dl_67);
    let dl_67 = b.ef_fma(op_m3, h_m367, dl_67);
    let ar67 = b.ef_mul(acc.unwrap(), a4);
    let ar67 = b.ef_fma(gate_r67_hi, h_nr67, ar67);
    acc = Some(b.ef_sub(ar67, dl_67));

    // HALT, PC, LC, PTR0, PTR1 (5 constraints)
    push!(b.ef_mul(op_halt, col[COL_PC]));
    let gate_pc_inc = b.ef_sub(ec_m_h, op_loop);
    let gate_ex_no_loop = b.ef_sub(is_exec_win, op_loop);
    let d_pc = b.ef_sub(nxt[COL_PC], col[COL_PC]);
    let t_pc = b.ef_mul(gate_ex_no_loop, d_pc);
    push!(b.ef_sub(t_pc, gate_pc_inc));

    let gate_lc = b.ef_sub(gate_ex_no_loop, op_halt);
    let d_lc = b.ef_sub(nxt[COL_LC], col[COL_LC]);
    let t_lc0 = b.ef_mul(gate_lc, d_lc);
    let imm_m_lc = b.ef_sub(imm, col[COL_LC]);
    let t_lc1 = b.ef_mul(w_sc10, imm_m_lc);
    push!(b.ef_sub(t_lc0, t_lc1));

    let exec_inc = b.ef_mul(exec_mem, inc_ptr);
    let buf_inc = b.ef_mul(op_buf_any, inc_ptr);
    let bf2_sum = b.ef_add(op_pop2_any, op_bf8);
    let bf2_inc = b.ef_mul(bf2_sum, inc_ptr);
    let abs_p0_a = b.ef_mul(op_abs_c0, k.f2);
    let abs_p0_inc = b.ef_fma(abs_m3, k.f3, abs_p0_a);
    let trit_val = b.ef_fma(m3_t1, k.f2, m3_t0);

    let p0_inc_a = b.ef_fma(buf_inc, k.f3, exec_inc);
    let p0_inc_b = b.ef_mul(p0_inc_a, om_up1);
    let p0_inc_c = b.ef_fma(bf2_inc, k.f2, p0_inc_b);
    let p0_inc = b.ef_add(p0_inc_c, abs_p0_inc);
    let d_p0 = b.ef_sub(nxt[COL_PTR0], col[COL_PTR0]);
    let tp0_0 = b.ef_mul(gate_r67_hi, d_p0);
    let tp0_2 = b.ef_sub(tp0_0, p0_inc);
    let imm_m_p0 = b.ef_sub(imm, col[COL_PTR0]);
    let tp0_3 = b.ef_mul(w_sc01, imm_m_p0);
    let tp0_4 = b.ef_sub(tp0_2, tp0_3);
    let tv_p1 = b.ef_mul(trit_val, col[COL_PTR1]);
    let tp0_5 = b.ef_mul(op_m3, tv_p1);
    push!(b.ef_sub(tp0_4, tp0_5));

    let p1_inc_b = b.ef_mul(p0_inc_a, use_ptr1);
    let p1_inc = b.ef_fma(g_a3_p1, inc_ptr, p1_inc_b);
    let d_p1 = b.ef_sub(nxt[COL_PTR1], col[COL_PTR1]);
    let tp1_0 = b.ef_mul(gate_r67_hi, d_p1);
    let tp1_2 = b.ef_sub(tp1_0, p1_inc);
    let imm_m_p1 = b.ef_sub(imm, col[COL_PTR1]);
    let tp1_3 = b.ef_mul(w_sc11, imm_m_p1);
    let tp1_4 = b.ef_sub(tp1_2, tp1_3);
    let p1_x2 = b.ef_mul(col[COL_PTR1], k.f2);
    let tp1_5 = b.ef_mul(op_m3, p1_x2);
    push!(b.ef_sub(tp1_4, tp1_5));

    let air_eval = acc.unwrap();

    // ==================== 4-Fraction GKR-LogUp Leaf (`P_leaf + lam_lu * Q_leaf`) ====================
    let g1 = gamma_lu;
    let g2 = b.ef_mul(g1, g1);
    let g3 = b.ef_mul(g2, g1);
    let g4 = b.ef_mul(g2, g2);
    let g5 = b.ef_mul(g4, g1);

    let tag0_a = b.ef_fma(is_u10, k.f3, one);
    let tag0 = b.ef_add(tag0_a, is_ram);
    let tag12 = col[COL_TAG_F12];
    let t3_a = b.ef_fma(is_ram, k.neg2, k.f4);
    let tag3 = b.ef_fma(is_boot, k.neg3, t3_a);

    let tup0_a = b.ef_fma(g1, col[COL_PC], tag0);
    let tup0 = b.ef_fma(g2, col[COL_INSTR_PACK], tup0_a);
    let d0 = b.ef_sub(beta_lu, tup0);

    let mk_d5 = |b: &mut L1PlonkBuilder, tag: Wire3, base: usize| -> Wire3 {
        let t = b.ef_fma(g1, col[base], tag);
        let t = b.ef_fma(g2, col[base + 1], t);
        let t = b.ef_fma(g3, col[base + 2], t);
        let t = b.ef_fma(g4, col[base + 3], t);
        let t = b.ef_fma(g5, col[base + 4], t);
        b.ef_sub(beta_lu, t)
    };
    let d1 = mk_d5(b, tag12, COL_F1_A);
    let d2 = mk_d5(b, tag12, COL_F2_A);
    let d3 = mk_d5(b, tag3, COL_F3_A);

    let (p_leaf, q_leaf) = c_combine4(
        b,
        [col[COL_M0], col[COL_M1], col[COL_M2], col[COL_M3]],
        [d0, d1, d2, d3],
    );
    let leaf_comb = b.ef_fma(lam_lu, q_leaf, p_leaf);

    (air_eval, leaf_comb)
}

// ========================================================================= WHIR `MODE_BF` Leaf Fold & Capped Merkle3

/// Unscaled WHIR butterfly leaf fold (returns `(unscaled_fv, y_last)` where `y_last = y_base_inv^{2^{k-1}}`!).
/// Caller factors `inv32`/`inv16` ONCE outside the query loop AND computes `u_inv = y_last^2` (saving `k-1` squarings/query!).
fn c_fold_leaf_bf_unscaled(
    b: &mut L1PlonkBuilder,
    leaf: &[Wire3],
    y_base_inv: Wire3,
    alphas: &[Wire3],
    k: &Consts,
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

/// Shared bottom `path_depth` Merkle3 loop returning `(cur_a, cur_b, idx_acc, y12)`.
fn c_merkle3_bottom_path(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    k: &Consts,
) -> (Wire3, Wire3, Wire3, Wire3) {
    let path_depth = sibs.len();
    debug_assert_eq!(wm1_consts.len(), path_depth);
    debug_assert_eq!(idx_c_consts.len(), path_depth);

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

    // Pre-batch `(h1_a, h0_a, h0_b, h1_b)` in `WIT4=[+2,+1,+1,+2]` -> ZERO promotes, ZERO sink reads!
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
            h_wires.push((w_h0a, w_h1a));
            h_wires.push((w_h0b, w_h1b));
            lvl += 2;
        } else {
            let [w_h1a, w_h0a, _, _] = b.witness3_batch4([h1_a, h0_a, [F::ZERO; 3], [F::ZERO; 3]]);
            h_wires.push((w_h0a, w_h1a));
            lvl += 1;
        }
    }

    let mut idx_acc = b.zero;
    let mut y12 = k.mask011;

    for lvl in 0..path_depth {
        let ch = &level_children[lvl];
        let [p0, p2, p3, p1] = b.witness3_batch4([
            [ch[0][0], ch[0][1], ch[0][2]],
            [ch[1][1], ch[1][2], ch[1][3]],
            [ch[1][4], ch[2][0], F::ZERO],
            [ch[0][3], ch[0][4], ch[1][0]],
        ]);
        let (h0, h1) = h_wires[lvl];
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
    (cur_a, cur_b, idx_acc, y12)
}

/// Bilinear 2-bit `cap_len = 4` mux (`Tree 1`: `cap_idx = b0 + 2*b1`) with `y_cap[i]` packed into `cap_b[i][2]`!
struct Cap4Precomp {
    cap_a0: Wire3,
    cap_bp0: Wire3,
    da: [Wire3; 3], // [c1-c0, c2-c0, c3-c2-c1+c0]
    db: [Wire3; 3],
}

impl Cap4Precomp {
    fn new(
        b: &mut L1PlonkBuilder,
        cap_a: [Wire3; 4],
        cap_b: [Wire3; 4],
        y_cap: &[Wire3; 4],
    ) -> Self {
        let cap_bp: [Wire3; 4] = std::array::from_fn(|i| b.ef_add(cap_b[i], y_cap[i]));
        let da1 = b.ef_sub(cap_a[1], cap_a[0]);
        let da2 = b.ef_sub(cap_a[2], cap_a[0]);
        let da3_a = b.ef_sub(cap_a[3], cap_a[2]);
        let da3 = b.ef_sub(da3_a, da1);
        let db1 = b.ef_sub(cap_bp[1], cap_bp[0]);
        let db2 = b.ef_sub(cap_bp[2], cap_bp[0]);
        let db3_a = b.ef_sub(cap_bp[3], cap_bp[2]);
        let db3 = b.ef_sub(db3_a, db1);
        Self {
            cap_a0: cap_a[0],
            cap_bp0: cap_bp[0],
            da: [da1, da2, da3],
            db: [db1, db2, db3],
        }
    }
}

/// Verify `path_depth` Merkle3 path + bilinear 2-bit `cap_len = 4` mux (`wb = [b0, b1, 0]`).
fn c_verify_merkle3_to_cap4(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_pre: &Cap4Precomp,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_vec: Wire3,
    wb: Wire3, // promoted `[b0, b1, 0]`
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc_lo, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    b.assert_bool3(wb);
    // `wb = [b0, 0, b1]` so `b1` comes out of `unpack3` slot 2 with arbitrary fanout (`0` promote!)
    let [b0_raw, _, b1] = b.unpack3(wb);
    let b0 = b.promote(b0_raw);
    let b01 = b.ef_mul(b0, b1);

    // 1-row `lane_fma` folds `p3 * (b0 + 2*b1)` directly into `idx_acc`!
    let idx_acc = b.lane_fma(wb, p3_vec, idx_acc_lo);
    let [ia0, ia1, ia2] = b.unpack3(idx_acc);
    let ia01 = b.ef_add(ia0, ia1);
    let ia012 = b.ef_add(ia01, ia2);
    let idx_wire = b.ef_add(ia012, idx_off_const);

    let ma1 = b.ef_fma(b0, cap_pre.da[0], cap_pre.cap_a0);
    let ma2 = b.ef_fma(b1, cap_pre.da[1], ma1);
    b.assert_ef_fma_eq(b01, cap_pre.da[2], ma2, cur_a);

    let mb1 = b.ef_fma(b0, cap_pre.db[0], cap_pre.cap_bp0);
    let mb2 = b.ef_fma(b1, cap_pre.db[1], mb1);
    let sel_b = b.ef_fma(b01, cap_pre.db[2], mb2);

    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

/// Bilinear 3-bit `cap_len = 8` mux (`Trees 0 & 2`: `cap_idx = b0 + 2*b1 + 4*b2`, ALL 8 binary combos valid!).
struct Cap8Precomp {
    lo: Cap4Precomp,
    hi: Cap4Precomp,
}

impl Cap8Precomp {
    fn new(
        b: &mut L1PlonkBuilder,
        cap_a: [Wire3; 8],
        cap_b: [Wire3; 8],
        y_cap: &[Wire3; 8],
    ) -> Self {
        let lo = Cap4Precomp::new(
            b,
            [cap_a[0], cap_a[1], cap_a[2], cap_a[3]],
            [cap_b[0], cap_b[1], cap_b[2], cap_b[3]],
            &[y_cap[0], y_cap[1], y_cap[2], y_cap[3]],
        );
        let hi = Cap4Precomp::new(
            b,
            [cap_a[4], cap_a[5], cap_a[6], cap_a[7]],
            [cap_b[4], cap_b[5], cap_b[6], cap_b[7]],
            &[y_cap[4], y_cap[5], y_cap[6], y_cap[7]],
        );
        Self { lo, hi }
    }
}

/// Verify `path_depth` Merkle3 path + bilinear 3-bit `cap_len = 8` mux (`wb = [b0, b1, b2]`).
fn c_verify_merkle3_to_cap8(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_pre: &Cap8Precomp,
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_vec: Wire3,
    wb: Wire3, // promoted `[b0, b1, b2]`
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc_lo, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    b.assert_bool3(wb);
    let [b0_raw, b1_raw, b2] = b.unpack3(wb);
    let b0 = b.promote(b0_raw);
    let b1 = b.promote(b1_raw);
    let b01 = b.ef_mul(b0, b1);

    let idx_acc = b.lane_fma(wb, p3_vec, idx_acc_lo);
    let [ia0, ia1, ia2] = b.unpack3(idx_acc);
    let ia01 = b.ef_add(ia0, ia1);
    let ia012 = b.ef_add(ia01, ia2);
    let idx_wire = b.ef_add(ia012, idx_off_const);

    // 16-row bilinear `2 × 4` `Cap8` mux (`y_cap` rides FREE in lane 2 of `cap_bp`!)
    let la1 = b.ef_fma(b0, cap_pre.lo.da[0], cap_pre.lo.cap_a0);
    let la2 = b.ef_fma(b1, cap_pre.lo.da[1], la1);
    let ra0 = b.ef_fma(b01, cap_pre.lo.da[2], la2);

    let ha1 = b.ef_fma(b0, cap_pre.hi.da[0], cap_pre.hi.cap_a0);
    let ha2 = b.ef_fma(b1, cap_pre.hi.da[1], ha1);
    let ra1 = b.ef_fma(b01, cap_pre.hi.da[2], ha2);

    let ra10 = b.ef_sub(ra1, ra0);
    b.assert_ef_fma_eq(b2, ra10, ra0, cur_a);

    let lb1 = b.ef_fma(b0, cap_pre.lo.db[0], cap_pre.lo.cap_bp0);
    let lb2 = b.ef_fma(b1, cap_pre.lo.db[1], lb1);
    let rb0 = b.ef_fma(b01, cap_pre.lo.db[2], lb2);

    let hb1 = b.ef_fma(b0, cap_pre.hi.db[0], cap_pre.hi.cap_bp0);
    let hb2 = b.ef_fma(b1, cap_pre.hi.db[1], hb1);
    let rb1 = b.ef_fma(b01, cap_pre.hi.db[2], hb2);

    let rb10 = b.ef_sub(rb1, rb0);
    let sel_b = b.ef_fma(b2, rb10, rb0);

    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

/// Column-LSB `eval_w0_wcpu128` in `L1_PLONK` (reuses `two_rzc_m1, om_rzc, om_rsh`!).
fn c_eval_w0_wcpu128(
    b: &mut L1PlonkBuilder,
    z: &[Wire3],
    two_rzc_m1: &[Wire3],
    om_rzc: &[Wire3],
    r_sh: &[Wire3],
    om_rsh: &[Wire3],
    gamma_col: Wire3,
    beta_sh: Wire3,
    eta: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    let z_row = &z[LOG_COLS..];

    let mut col_w_gamma = one;
    let mut gp = gamma_col;
    for bit in 0..LOG_COLS {
        let zb = z[bit];
        let gp_m1 = b.ef_sub(gp, one);
        let fac = b.ef_fma(zb, gp_m1, one);
        col_w_gamma = if bit == 0 { fac } else { b.ef_mul(col_w_gamma, fac) };
        if bit + 1 < LOG_COLS {
            gp = b.ef_mul(gp, gp);
        }
    }

    let om5 = b.ef_sub(one, z[5]);
    let om6 = b.ef_sub(one, z[6]);
    let mut col_w_beta = b.ef_mul(om5, om6);
    let mut bp = beta_sh;
    for bit in 0..LOG_NEXT {
        let zb = z[bit];
        let bp_m1 = b.ef_sub(bp, one);
        let fac = b.ef_fma(zb, bp_m1, one);
        col_w_beta = b.ef_mul(col_w_beta, fac);
        if bit + 1 < LOG_NEXT {
            bp = b.ef_mul(bp, bp);
        }
    }

    let eq_r_z = c_eval_eq_precomp(b, two_rzc_m1, om_rzc, z_row);
    let two_rsh_m1: Vec<Wire3> = r_sh.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let eq_rp_z = c_eval_eq_precomp(b, &two_rsh_m1, om_rsh, z_row);
    let t1 = b.ef_mul(eq_r_z, col_w_gamma);
    let t2 = b.ef_mul(eq_rp_z, col_w_beta);
    b.ef_fma(eta, t2, t1)
}

// ========================================================================= Top-Level `WCPU-128(4K) -> L1_PLONK` Compiler

#[derive(Clone, Debug)]
pub struct Wcpu128PlonkBreakdown {
    pub total_used: usize,
    pub spare_rows: usize,
    pub after_consts: usize,
    pub after_pub: usize,
    pub after_transcript: usize,
    pub after_air_zc: usize,
    pub after_whir_t0: usize,
    pub after_whir_t1: usize,
    pub after_whir_t2: usize,
    pub after_phase5: usize,
}

/// Compile a verified **`WCPU-128(8K)`** proof + `rom_hash` + `PubStmt16` into 100%-unchanged
/// On-Chain **`L1_PLONK_32K` (`32,768 × 32w + 8p`)**!
pub fn build_wcpu128_8k_plonk_trace(
    proof: &Wcpu128Proof,
    rom_hash: &Digest5,
    pub_words: &[F; 16],
    cfg: Wcpu128WhirConfig,
) -> Result<(L1PlonkTrace, Wcpu128PlonkBreakdown), String> {
    let profile = cfg.profile;
    if profile != Wcpu128Profile::W8K {
        return Err(format!(
            "l1_plonk_wcpu128 requires WCPU-128(8K), got {}",
            profile.name
        ));
    }
    if proof.profile_id != profile.id
        || proof.fold_pow_bits != cfg.fold_pow
        || proof.query_pow_bits != cfg.query_pow
    {
        return Err("WCPU-128 proof config mismatch".into());
    }
    let log_rows = profile.log_rows; // 13
    let m0 = profile.m0(); // 20
    let m_final = profile.m_final(); // 7
    let geoms = wcpu_round_geoms(profile);

    let mut b = L1PlonkBuilder::new(*pub_words);

    // ==================== PHASE 0: Pre-allocated Constants (includes `rom_hash` -> bound in `RT_PRE`!) ====================
    let k = Consts::new(&mut b, rom_hash, &cfg);
    let after_consts = b.used_rows();

    // ==================== PHASE 1: Consume `PubStmt16` via `TAG_PUB` ====================
    let pub_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));
    let after_pub = b.used_rows();

    // Batch standalone scalar EFs (`sigma_shift, y_ood_0, y_ood_1`) in ONE `WIT4` row!
    let scalar_ws = witness_efs_promoted(
        &mut b,
        &[proof.sigma_shift, proof.y_ood_0, proof.y_ood_1],
    );
    let sigma_shift = scalar_ws[0];
    let y_ood_0 = scalar_ws[1];
    let y_ood_1 = scalar_ws[2];

    // ==================== PHASE 2: Full `Gl16Transcript` Replay (Sponge Locked!) ====================
    let mut tr = CircuitGl16Transcript::init(&mut b, &k);
    tr.absorb_efs(&mut b, &k.header_efs);
    tr.absorb_efs(&mut b, &[k.rom_hash_a, k.rom_hash_b]);
    tr.absorb_fs(&mut b, &pub_w);

    let (cap0_a, cap0_b) = witness_cap_n::<8>(&mut b, &proof.cap0, k.mask110);
    for i in 0..8 {
        tr.absorb_efs(&mut b, &[cap0_a[i], cap0_b[i]]);
    }

    // 2a. Non-ZK `4-ary GKR-LogUp` (`2 × 4^6 = 8,192` leaves: binary root + 6 4-ary layers = 36 deg-5 SC rds)
    let beta_lu = tr.squeeze_ef(&mut b, true);
    let gamma_lu = tr.squeeze_ef(&mut b, true);

    // Compute `eval_wcpu128_pub_pq(pub_w, beta_lu, gamma_lu)`
    let g2_lu = b.ef_mul(gamma_lu, gamma_lu);
    let mut p_pub = b.zero;
    let mut q_pub = b.one;
    for i in 0..16 {
        let t0 = b.ef_fma(gamma_lu, k.small_f[i], k.tag_pub);
        let tup = b.ef_fma(g2_lu, pub_w[i], t0);
        let di = b.ef_sub(beta_lu, tup);
        p_pub = if i == 0 {
            b.one
        } else {
            b.ef_fma(p_pub, di, q_pub)
        };
        q_pub = if i == 0 { di } else { b.ef_mul(q_pub, di) };
    }

    // Layer 0 (binary root: `4` EFs + `inv_den0`)
    if proof.gkr4.root_ch.len() != 4 {
        return Err("expected binary GKR4 root_ch len 4 for WCPU-128(8K)".into());
    }
    let ch0_vec = witness_efs_promoted(&mut b, &proof.gkr4.root_ch);
    let ch0: [Wire3; 4] = ch0_vec.try_into().unwrap();
    let inv_den0 = b.witness_ef(proof.gkr4.inv_den0);
    let p_r0 = b.ef_mul(ch0[0], ch0[3]);
    let p_root = b.ef_fma(ch0[2], ch0[1], p_r0);
    let q_root = b.ef_mul(ch0[1], ch0[3]);
    let p_r_qp = b.ef_mul(p_root, q_pub);
    b.assert_ef_fma_eq(p_pub, q_root, p_r_qp, b.zero);
    let den_all = b.ef_mul(q_root, q_pub);
    b.assert_ef_fma_eq(den_all, inv_den0, b.zero, b.one);

    tr.absorb_efs(&mut b, &ch0);
    let s0_0 = tr.squeeze_ef(&mut b, true);
    let dp0 = b.ef_sub(ch0[2], ch0[0]);
    let dq0 = b.ef_sub(ch0[3], ch0[1]);
    let mut p_cur = b.ef_fma(s0_0, dp0, ch0[0]);
    let mut q_cur = b.ef_fma(s0_0, dq0, ch0[1]);
    let mut r_cur = vec![s0_0];
    let mut gkr_lam = tr.squeeze_ef(&mut b, true);
    let mut gkr_claim = b.ef_fma(gkr_lam, q_cur, p_cur);

    let n_gkr_layers = profile.gkr_layers(); // 6
    for layer_idx in 0..n_gkr_layers {
        let lp = &proof.gkr4.layers[layer_idx];
        let n_vars = 1 + 2 * layer_idx; // 1, 3, 5, 7, 9, 11
        let mut flat_sc = Vec::with_capacity(n_vars * GKR4_DEG);
        for rd in 0..n_vars {
            flat_sc.extend_from_slice(&lp.sc_polys[rd]);
        }
        let sc_all = witness_efs_batch_fan2(&mut b, &flat_sc);
        let mut r_sc = Vec::with_capacity(n_vars);
        for rd in 0..n_vars {
            let send_ws = &sc_all[rd * GKR4_DEG..(rd + 1) * GKR4_DEG];
            tr.absorb_efs(&mut b, send_ws);
            let ri = tr.squeeze_ef(&mut b, true);
            r_sc.push(ri);
            gkr_claim = c_sc_step(&mut b, gkr_claim, send_ws, ri, k.neg2);
        }

        let ch_vec = witness_efs_promoted(&mut b, &lp.children);
        let ch: [Wire3; 8] = ch_vec.try_into().unwrap();
        let (p_out, q_out) = c_combine4(
            &mut b,
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = c_eval_eq(&mut b, &r_cur, &r_sc, k.f2);
        let comb_pq = b.ef_fma(gkr_lam, q_out, p_out);
        b.assert_ef_fma_eq(eq_v, comb_pq, b.zero, gkr_claim);

        tr.absorb_efs(&mut b, &ch);
        let s0 = tr.squeeze_ef(&mut b, true);
        let s1 = tr.squeeze_ef(&mut b, true);
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        (p_cur, q_cur) = c_eval_eq2_pq(&mut b, &ch, s0, s1);
        gkr_lam = tr.squeeze_ef(&mut b, true);
        gkr_claim = b.ef_fma(gkr_lam, q_cur, p_cur);
    }
    let r_leaf = r_cur;
    let lam_gkr = gkr_lam;
    let gkr_final_claim = gkr_claim;

    // 2b. `13`-Round Deg-9 Outer Zerocheck (`tau_zc` read ONCE -> `promote_out = false`!)
    let alpha_air = tr.squeeze_ef(&mut b, true);
    let alpha_lu = tr.squeeze_ef(&mut b, true);
    let mut tau_zc = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau_zc.push(tr.squeeze_ef(&mut b, false));
    }
    let mut zc_claim = b.ef_mul(alpha_lu, gkr_final_claim);
    let mut flat_zc = Vec::with_capacity(log_rows * DEG_ZC);
    for rd in 0..log_rows {
        flat_zc.extend_from_slice(&proof.zc_polys[rd]);
    }
    let zc_sc_all = witness_efs_batch_fan2(&mut b, &flat_zc);
    let mut r_zc = Vec::with_capacity(log_rows);
    for rd in 0..log_rows {
        let send_ws = &zc_sc_all[rd * DEG_ZC..(rd + 1) * DEG_ZC];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_zc.push(ri);
        zc_claim = c_sc_step(&mut b, zc_claim, send_ws, ri, k.neg2);
    }

    let col_eval: [Wire3; N_COLS] = witness_efs_promoted(&mut b, &proof.col_eval).try_into().unwrap();
    let next_eval: [Wire3; N_NEXT] = witness_efs_promoted(&mut b, &proof.next_eval).try_into().unwrap();
    tr.absorb_efs(&mut b, &col_eval);
    tr.absorb_efs(&mut b, &next_eval);

    // 2c. `13`-Round Deg-2 Shift Sumcheck (precompute `two_rzc_m1, om_rzc, om_rsh` ONCE and reuse!)
    let beta_sh = tr.squeeze_ef(&mut b, true);
    let mut sh_claim = c_eval_poly_horner(&mut b, &next_eval, beta_sh);
    let mut flat_sh = Vec::with_capacity(log_rows * 2);
    for rd in 0..log_rows {
        flat_sh.extend_from_slice(&proof.sh_polys[rd]);
    }
    let sh_sc_all = witness_efs_batch_fan2(&mut b, &flat_sh);
    let mut r_sh = Vec::with_capacity(log_rows);
    for rd in 0..log_rows {
        let send_ws = &sh_sc_all[rd * 2..(rd + 1) * 2];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_sh.push(ri);
        sh_claim = c_sc_step(&mut b, sh_claim, send_ws, ri, k.neg2);
    }
    tr.absorb_ef(&mut b, sigma_shift);

    let two_rzc_m1: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let om_rzc: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_sub(b.one, ri)).collect();
    let om_rsh: Vec<Wire3> = r_sh.iter().map(|&ri| b.ef_sub(b.one, ri)).collect();
    let t_shift_val = c_eval_shift_t_precomp(&mut b, &r_zc, &two_rzc_m1, &om_rzc, &r_sh, &om_rsh);
    b.assert_ef_fma_eq(sigma_shift, t_shift_val, b.zero, sh_claim);

    // 2d. Initial WHIR claim + 3-Round WHIR Transcript Replay
    let gamma_col = tr.squeeze_ef(&mut b, true);
    let eta = tr.squeeze_ef(&mut b, true);
    let sigma_loc = c_eval_poly_horner(&mut b, &col_eval, gamma_col);
    let mut whir_claim = b.ef_fma(eta, sigma_shift, sigma_loc);

    // Round 0 SC + `cap1` (`4` digests) + OOD_0 + Q0
    let r0_flat: Vec<EF> = proof.r0_sc.iter().flat_map(|p| *p).collect();
    let r0_ws = witness_efs_batch_fan2(&mut b, &r0_flat);
    let mut alphas_0 = Vec::with_capacity(geoms[0].k);
    for s in 0..geoms[0].k {
        let pair = &r0_ws[2 * s..2 * s + 2];
        tr.absorb_efs(&mut b, pair);
        if s == 0 && cfg.fold_pow[0] > 0 {
            tr.check_pow(&mut b, &k, cfg.fold_pow[0], proof.r0_pow);
        }
        let a = tr.squeeze_ef(&mut b, true);
        alphas_0.push(a);
        whir_claim = c_sc_step(&mut b, whir_claim, pair, a, k.neg2);
    }
    let (cap1_a, cap1_b) = witness_cap_n::<4>(&mut b, &proof.cap1, k.mask110);
    for i in 0..4 {
        tr.absorb_efs(&mut b, &[cap1_a[i], cap1_b[i]]);
    }
    let z_ood_0 = tr.squeeze_ef(&mut b, true);
    tr.absorb_ef(&mut b, y_ood_0);
    if cfg.query_pow[0] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[0], proof.q0_pow);
    }
    let q0_lanes = tr.squeeze_indices(&mut b, geoms[0].q);
    let gamma_0 = tr.squeeze_ef(&mut b, true);

    // Round 1 SC + `cap2` (`8` digests) + OOD_1 + Q1
    let r1_flat: Vec<EF> = proof.r1_sc.iter().flat_map(|p| *p).collect();
    let r1_ws = witness_efs_batch_fan2(&mut b, &r1_flat);
    let mut alphas_1 = Vec::with_capacity(geoms[1].k);
    let mut r1_pairs = Vec::with_capacity(geoms[1].k);
    for s in 0..geoms[1].k {
        let pair = &r1_ws[2 * s..2 * s + 2];
        tr.absorb_efs(&mut b, pair);
        if s == 0 && cfg.fold_pow[1] > 0 {
            tr.check_pow(&mut b, &k, cfg.fold_pow[1], proof.r1_pow);
        }
        alphas_1.push(tr.squeeze_ef(&mut b, true));
        r1_pairs.push([pair[0], pair[1]]);
    }
    let (cap2_a, cap2_b) = witness_cap_n::<4>(&mut b, &proof.cap2, k.mask110);
    for i in 0..4 {
        tr.absorb_efs(&mut b, &[cap2_a[i], cap2_b[i]]);
    }
    let z_ood_1 = tr.squeeze_ef(&mut b, true);
    tr.absorb_ef(&mut b, y_ood_1);
    if cfg.query_pow[1] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[1], proof.q1_pow);
    }
    let q1_lanes = tr.squeeze_indices(&mut b, geoms[1].q);
    let gamma_1 = tr.squeeze_ef(&mut b, true);

    // Round 2 SC + `a_final` (`128` EFs, read ONLY twice -> `witness_efs_batch_fan2`!) + Q2 + `gamma_2` + Final SC (`7` rds)
    let r2_flat: Vec<EF> = proof.r2_sc.iter().flat_map(|p| *p).collect();
    let r2_ws = witness_efs_batch_fan2(&mut b, &r2_flat);
    let mut alphas_2 = Vec::with_capacity(geoms[2].k);
    let mut r2_pairs = Vec::with_capacity(geoms[2].k);
    for s in 0..geoms[2].k {
        let pair = &r2_ws[2 * s..2 * s + 2];
        tr.absorb_efs(&mut b, pair);
        if s == 0 && cfg.fold_pow[2] > 0 {
            tr.check_pow(&mut b, &k, cfg.fold_pow[2], proof.r2_pow);
        }
        alphas_2.push(tr.squeeze_ef(&mut b, true));
        r2_pairs.push([pair[0], pair[1]]);
    }
    let a_final_ws = witness_efs_batch_fan2(&mut b, &proof.a_final);
    tr.absorb_efs(&mut b, &a_final_ws);

    if cfg.query_pow[2] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[2], proof.q2_pow);
    }
    let q2_lanes = tr.squeeze_indices(&mut b, geoms[2].q);
    let gamma_2 = tr.squeeze_ef(&mut b, true);

    let fin_flat: Vec<EF> = proof.fin_sc.iter().flat_map(|p| *p).collect();
    let fin_ws = witness_efs_batch_fan2(&mut b, &fin_flat);
    let mut alphas_fin = Vec::with_capacity(m_final);
    let mut fin_pairs = Vec::with_capacity(m_final);
    for s in 0..m_final {
        let pair = &fin_ws[2 * s..2 * s + 2];
        tr.absorb_efs(&mut b, pair);
        alphas_fin.push(tr.squeeze_ef(&mut b, true));
        fin_pairs.push([pair[0], pair[1]]);
    }
    b.end_sponge();
    let after_transcript = b.used_rows();

    // ==================== PHASE 3: `WCPU-128` AIR + 4-Frac Leaf Zerocheck Terminal ====================
    let eq_tau_val = c_eval_eq_precomp(&mut b, &two_rzc_m1, &om_rzc, &tau_zc);
    let eq_leaf_val = c_eval_eq_precomp(&mut b, &two_rzc_m1, &om_rzc, &r_leaf);
    let (air_eval, leaf_comb) = c_eval_wcpu128_air_and_leaf(
        &mut b,
        &r_zc,
        &om_rzc,
        &col_eval,
        &next_eval,
        alpha_air,
        beta_lu,
        gamma_lu,
        lam_gkr,
        &k,
    );
    let t_air = b.ef_mul(eq_tau_val, air_eval);
    let t_leaf = b.ef_mul(eq_leaf_val, leaf_comb);
    b.assert_ef_fma_eq(alpha_lu, t_leaf, t_air, zc_claim);
    let after_air_zc = b.used_rows();

    // ==================== PHASE 4: Capped 3-ary WHIR Trees (`Q = [22, 17, 15]`, `cap_len = [8, 4, 8]`), `eval_w0`, Terminal ====================
    let mut z_full = Vec::with_capacity(m0);
    z_full.extend_from_slice(&alphas_0);
    z_full.extend_from_slice(&alphas_1);
    z_full.extend_from_slice(&alphas_2);
    z_full.extend_from_slice(&alphas_fin);

    let cap0_pre = Cap8Precomp::new(&mut b, cap0_a, cap0_b, &k.y_cap0);
    let cap1_pre = Cap4Precomp::new(&mut b, cap1_a, cap1_b, &k.y_cap1);
    let cap2_pre = Cap4Precomp::new(&mut b, cap2_a, cap2_b, &k.y_cap2);

    // Pre-witness ALL 54 binary cap selectors (`[b0,b1,b2]` for Cap8, `[b0,b1,0]` for Cap4)
    // AND ALL 54 `u_j = (w_t^{leaf_idx})^{2^k}` values in ONE batched `WIT4` sweep!
    let mut cap_sel_vals = Vec::with_capacity(geoms[0].q + geoms[1].q + geoms[2].q);
    let mut uj_vals = Vec::with_capacity(geoms[0].q + geoms[1].q + geoms[2].q);
    for (t_i, lanes) in [(0usize, &q0_lanes), (1usize, &q1_lanes), (2usize, &q2_lanes)] {
        let g = geoms[t_i];
        let mut p3 = 1usize;
        for _ in 0..g.path_depth {
            p3 *= 3;
        }
        let w_t = F::two_adic_generator(g.log_n);
        let shift_k = 1u64 << g.k;
        for &lw in lanes {
            let idx = (b.val_f(lw).0 & ((1u64 << g.tree_h) - 1)) as usize;
            let cap_idx = idx / p3;
            debug_assert!(cap_idx < g.cap_len);
            let sel = if g.cap_len == 8 {
                EF([
                    if (cap_idx & 1) != 0 { F::ONE } else { F::ZERO },
                    if ((cap_idx >> 1) & 1) != 0 { F::ONE } else { F::ZERO },
                    if ((cap_idx >> 2) & 1) != 0 { F::ONE } else { F::ZERO },
                ])
            } else {
                // `Cap4` packs `[b0, 0, b1]` so `b1` has arbitrary fanout out of `unpack3`!
                EF([
                    if (cap_idx & 1) != 0 { F::ONE } else { F::ZERO },
                    F::ZERO,
                    if ((cap_idx >> 1) & 1) != 0 { F::ONE } else { F::ZERO },
                ])
            };
            cap_sel_vals.push(sel);
            uj_vals.push(EF::from_base(w_t.pow((idx as u64) * shift_k)));
        }
    }
    let cap_sel_ws = witness_efs_promoted(&mut b, &cap_sel_vals);
    let uj_ws = witness_efs_promoted(&mut b, &uj_vals);
    let t0_sel = &cap_sel_ws[0..geoms[0].q];
    let t1_sel = &cap_sel_ws[geoms[0].q..geoms[0].q + geoms[1].q];
    let t2_sel = &cap_sel_ws[geoms[0].q + geoms[1].q..];
    let t0_uj = &uj_ws[0..geoms[0].q];
    let t1_uj = &uj_ws[geoms[0].q..geoms[0].q + geoms[1].q];
    let t2_uj = &uj_ws[geoms[0].q + geoms[1].q..];

    // Precompute 3-wide `MODE_LANE` base-field power vectors for ALL 3 trees!
    let t0_upows = c_pow_vec_batch3(&mut b, t0_uj, geoms[0].m_next);
    let t1_upows = c_pow_vec_batch3(&mut b, t1_uj, geoms[1].m_next);
    let t2_upows = c_pow_vec_batch3(&mut b, t2_uj, m_final);

    let mut idx_merkle_pairs: Vec<(Wire3, Wire3, usize)> =
        Vec::with_capacity(geoms[0].q + geoms[1].q + geoms[2].q);

    // --- Tree 0 (`Q0 = 22`, `k0 = 5`, `32` base F = 3 perms, `path_depth = 14`, `cap_len = 8`) ---
    let z_suf_0 = &z_full[geoms[0].k..]; // 15 vars
    let two_z0_m1: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z0: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s0_unscaled = b.zero;
    let mut sum_w0 = b.zero;
    let mut gp0 = b.ef_mul(gamma_0, gamma_0);

    for j in 0..geoms[0].q {
        let op = &proof.t0_openings[j];
        let leaf_idx_val = (b.val_f(q0_lanes[j]).0 & ((1u64 << geoms[0].tree_h) - 1)) as usize;
        let mut leaf_chunks = Vec::with_capacity(3);
        for c_i in 0..3 {
            let off = c_i * RATE;
            let get = |pos: usize| if pos < 32 { op.leaf[pos] } else { F::ZERO };
            let arr = if c_i < 2 {
                [
                    [get(off), get(off + 1), get(off + 2)],
                    [get(off + 3), get(off + 4), get(off + 5)],
                    [get(off + 6), get(off + 7), get(off + 8)],
                    [get(off + 9), get(off + 10), F::ZERO],
                ]
            } else {
                // Put `[leaf[31], 0, 0]` in `+1` slot `1` (read ONCE by `lane_fma`!) and `p1` in `+2` slot `3`!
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
        let (ld_a, ld_b) = b.dm_add(b.zero, b.zero);
        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap8(
            &mut b,
            ld_a,
            ld_b,
            &cap0_pre,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[0],
            &k.t_idx_c[0],
            k.t_idx_off[0],
            k.t_p3_vec[0],
            t0_sel[j],
            &k,
        );
        idx_merkle_pairs.push((q0_lanes[j], idx_w, 0));

        let mut leaf_ws = Vec::with_capacity(32);
        for c_i in 0..3 {
            for slot in 0..4 {
                if c_i == 2 && slot == 3 {
                    leaf_ws.push(leaf_chunks[2][3]);
                } else {
                    let [u0, u1, u2] = b.unpack3(leaf_chunks[c_i][slot]);
                    let take = if slot < 3 { 3 } else { 2 };
                    let arr = [u0, u1, u2];
                    for t in 0..take {
                        if leaf_ws.len() < 32 {
                            leaf_ws.push(arr[t]);
                        }
                    }
                }
            }
        }
        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(&mut b, &leaf_ws, y_base_inv, &alphas_0, &k);

        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t0_uj[j], b.zero, b.one);
        let eq_u = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &t0_upows[j]);

        sum_s0_unscaled = b.ef_fma(gp0, fv_unscaled, sum_s0_unscaled);
        sum_w0 = b.ef_fma(gp0, eq_u, sum_w0);
        if j + 1 < geoms[0].q {
            gp0 = b.ef_mul(gp0, gamma_0);
        }
    }
    let ood0_pows = c_pow_vec(&mut b, z_ood_0, geoms[0].m_next);
    let eq_ood0 = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &ood0_pows);
    let w_extra_0 = b.ef_fma(gamma_0, eq_ood0, sum_w0);
    let wc_ood0 = b.ef_fma(gamma_0, y_ood_0, whir_claim);
    whir_claim = b.ef_fma(sum_s0_unscaled, k.inv32, wc_ood0);
    let after_whir_t0 = b.used_rows();

    // Round 1 sumcheck steps (`K1 = 4`)
    for s in 0..geoms[1].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &r1_pairs[s], alphas_1[s], k.neg2);
    }

    // --- Tree 1 (`Q1 = 17`, `k1 = 4`, `16` EFs = 6 `RATE_EF=9` perms, `path_depth = 14`, `cap_len = 4`) ---
    let z_suf_1 = &z_full[geoms[0].k + geoms[1].k..]; // 11 vars
    let two_z1_m1: Vec<Wire3> = z_suf_1.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z1: Vec<Wire3> = z_suf_1.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s1_unscaled = b.zero;
    let mut sum_w1 = b.zero;
    let mut gp1 = b.ef_mul(gamma_1, gamma_1);

    for j in 0..geoms[1].q {
        let op = &proof.t1_openings[j];
        let leaf_idx_val = (b.val_f(q1_lanes[j]).0 & ((1u64 << geoms[1].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(&mut b, &op.leaf);
        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_48, z);
        for c_i in 0..5 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[15], z, z, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap4(
            &mut b,
            ld_a,
            ld_b,
            &cap1_pre,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[1],
            &k.t_idx_c[1],
            k.t_idx_off[1],
            k.t_p3_vec[1],
            t1_sel[j],
            &k,
        );
        idx_merkle_pairs.push((q1_lanes[j], idx_w, 1));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(&mut b, &leaf_ws, y_base_inv, &alphas_1, &k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t1_uj[j], b.zero, b.one);
        let eq_u = c_eval_eq_precomp(&mut b, &two_z1_m1, &om_z1, &t1_upows[j]);

        sum_s1_unscaled = b.ef_fma(gp1, fv_unscaled, sum_s1_unscaled);
        sum_w1 = b.ef_fma(gp1, eq_u, sum_w1);
        if j + 1 < geoms[1].q {
            gp1 = b.ef_mul(gp1, gamma_1);
        }
    }
    let ood1_pows = c_pow_vec(&mut b, z_ood_1, geoms[1].m_next);
    let eq_ood1 = c_eval_eq_precomp(&mut b, &two_z1_m1, &om_z1, &ood1_pows);
    let w_extra_1 = b.ef_fma(gamma_1, eq_ood1, sum_w1);
    let wc_ood1 = b.ef_fma(gamma_1, y_ood_1, whir_claim);
    whir_claim = b.ef_fma(sum_s1_unscaled, k.inv16, wc_ood1);
    let after_whir_t1 = b.used_rows();

    // Round 2 sumcheck steps (`K2 = 4`)
    for s in 0..geoms[2].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &r2_pairs[s], alphas_2[s], k.neg2);
    }

    // --- Tree 2 (`Q2 = 15`, `k2 = 4`, `16` EFs = 6 `RATE_EF=9` perms, `path_depth = 12`, `cap_len = 8`) ---
    // All `15` `a_final(u_j) == fv_j` checks are batched into `fin_sc` via `gamma_2^{j+1}` (`> 188 b` SZ)!
    let two_z2_m1: Vec<Wire3> = alphas_fin.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z2: Vec<Wire3> = alphas_fin.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s2_unscaled = b.zero;
    let mut sum_w2 = b.zero;
    let mut gp2 = gamma_2;

    for j in 0..geoms[2].q {
        let op = &proof.t2_openings[j];
        let leaf_idx_val = (b.val_f(q2_lanes[j]).0 & ((1u64 << geoms[2].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(&mut b, &op.leaf);
        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_48, z);
        for c_i in 0..5 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[15], z, z, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap4(
            &mut b,
            ld_a,
            ld_b,
            &cap2_pre,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[2],
            &k.t_idx_c[2],
            k.t_idx_off[2],
            k.t_p3_vec[2],
            t2_sel[j],
            &k,
        );
        idx_merkle_pairs.push((q2_lanes[j], idx_w, 2));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(&mut b, &leaf_ws, y_base_inv, &alphas_2, &k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t2_uj[j], b.zero, b.one);
        let eq_u = c_eval_eq_precomp(&mut b, &two_z2_m1, &om_z2, &t2_upows[j]);

        sum_s2_unscaled = b.ef_fma(gp2, fv_unscaled, sum_s2_unscaled);
        sum_w2 = b.ef_fma(gp2, eq_u, sum_w2);
        if j + 1 < geoms[2].q {
            gp2 = b.ef_mul(gp2, gamma_2);
        }
    }
    b.end_sponge();

    // Fold Tree-2 batch into `whir_claim` BEFORE Final Sumcheck (`mf = 7`) + `eval_w0_wcpu128` + terminal equation!
    whir_claim = b.ef_fma(sum_s2_unscaled, k.inv16, whir_claim);
    for s in 0..m_final {
        whir_claim = c_sc_step(&mut b, whir_claim, &fin_pairs[s], alphas_fin[s], k.neg2);
    }
    let w0_val = c_eval_w0_wcpu128(
        &mut b,
        &z_full,
        &two_rzc_m1,
        &om_rzc,
        &r_sh,
        &om_rsh,
        gamma_col,
        beta_sh,
        eta,
        &k,
    );
    let w_01 = b.ef_add(w0_val, w_extra_0);
    let w_012 = b.ef_add(w_01, w_extra_1);
    let w_final = b.ef_add(w_012, sum_w2);
    let f_fin = c_eval_mono_mle(&mut b, &a_final_ws, &alphas_fin);
    b.assert_ef_fma_eq(w_final, f_fin, b.zero, whir_claim);
    let after_whir_t2 = b.used_rows();

    // ==================== PHASE 5: Wrap-Free `top39/40/42` + Batched Grand-Product Inv + PoW ====================
    // Step 5a: ONE contiguous `MODE_U11` block for PoW + Query limbs (`tree_h = [25, 24, 22]`)!
    // For each query `lane_w = idx_w + 2^{tree_h} * (q0 + 2^{11}*q1 + 2^{22}*q2 + 2^{33}*q3)`:
    //   - `idx_w < 2^{tree_h}` enforced via `idx_l0 (11b), idx_l1 (11b), idx_l2 (3b / 2b / none)`
    //   - `q3 < 2^{64 - tree_h - 33}` (`6b<=63` / `7b<=127` / `9b<=511`)
    //   - `hi_q = q1 + 2^{11}*q2 + 2^{22}*q3 != 2^{64 - tree_h - 11} - 1` -> GUARANTEES
    //     `idx_w + 2^{tree_h} * top <= 2^{64} - 2^{tree_h + 11} - 1 < 2^{64} - 2^{32} + 1 = P` (100% wrap-free!)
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
            return Err(format!("WCPU-128 PoW check failed (bits={})", bits));
        }
        let pow_idx = k
            .pow_scales
            .iter()
            .position(|(bt, _, _, _, _)| *bt == bits)
            .unwrap();
        let (_, sc_w, max_hi, max_hi_w, ref limb_scales) = k.pow_scales[pow_idx];
        let hi_val = st0_val >> bits;
        let diff_val = max_hi - hi_val;
        let n_limbs = limb_scales.len();
        let hi_limbs = (0..n_limbs)
            .map(|l| b.witness_u11((hi_val >> (11 * l)) & 0x7ff))
            .collect();
        let diff_limbs = (0..n_limbs)
            .map(|l| b.witness_u11((diff_val >> (11 * l)) & 0x7ff))
            .collect();
        pow_batch.push(PowLimbs {
            st0_w,
            sc_w,
            max_hi_w,
            n_limbs,
            hi_limbs,
            diff_limbs,
            pow_idx,
        });
    }

    struct QueryLimbs {
        lane_w: Wire3,
        idx_w: Wire3,
        tree_i: usize,
        idx_l0: Wire3,
        idx_l1: Wire3,
        idx_l2: Option<Wire3>, // Tree 0: 3b (<=7), Tree 1: 2b (<=3), Tree 2: None (22b exact!)
        q0: Wire3,
        q1: Wire3,
        q2: Wire3,
        q3: Wire3,             // Tree 0: 6b (<=63), Tree 1: 7b (<=127), Tree 2: 9b (<=511)
    }
    let mut q_batch = Vec::with_capacity(idx_merkle_pairs.len());
    let max_hi_q_u64 = [(1u64 << 28) - 1, (1u64 << 29) - 1, (1u64 << 32) - 1];
    for (lane_w, idx_w, tree_i) in idx_merkle_pairs {
        let tree_h = geoms[tree_i].tree_h;
        let lane_val = b.val_f(lane_w).0;
        let idx_val = b.val_f(idx_w).0;
        let mask = (1u64 << tree_h) - 1;
        if idx_val != (lane_val & mask) {
            return Err(format!("query idx mismatch: {} != {}", idx_val, lane_val & mask));
        }
        let top_val = lane_val >> tree_h;
        let hi_q_val = top_val >> 11;
        if hi_q_val == max_hi_q_u64[tree_i] {
            return Err("wrap-free query lane top guard triggered".into());
        }
        let idx_l0 = b.witness_u11(idx_val & 0x7ff);
        let idx_l1 = b.witness_u11((idx_val >> 11) & 0x7ff);
        let idx_l2 = if tree_i < 2 {
            Some(b.witness_u11(idx_val >> 22))
        } else {
            None
        };
        let q0 = b.witness_u11(top_val & 0x7ff);
        let q1 = b.witness_u11((top_val >> 11) & 0x7ff);
        let q2 = b.witness_u11((top_val >> 22) & 0x7ff);
        let q3 = b.witness_u11(top_val >> 33);
        q_batch.push(QueryLimbs {
            lane_w,
            idx_w,
            tree_i,
            idx_l0,
            idx_l1,
            idx_l2,
            q0,
            q1,
            q2,
            q3,
        });
    }

    // Step 5b: ONE contiguous `MODE_EF` block (PoW + Query recon + grand-product wrap-free guard)
    for pb in &pow_batch {
        let limb_scales = &k.pow_scales[pb.pow_idx].4;
        let mut hi_recon = pb.hi_limbs[0];
        for l in 1..pb.n_limbs {
            hi_recon = b.ef_fma(pb.hi_limbs[l], limb_scales[l], hi_recon);
        }
        b.assert_ef_fma_eq(hi_recon, pb.sc_w, b.zero, pb.st0_w);
        let mut acc = b.ef_add(hi_recon, pb.diff_limbs[0]);
        for l in 1..pb.n_limbs - 1 {
            acc = b.ef_fma(pb.diff_limbs[l], limb_scales[l], acc);
        }
        if pb.n_limbs > 1 {
            let last = pb.n_limbs - 1;
            b.assert_ef_fma_eq(pb.diff_limbs[last], limb_scales[last], acc, pb.max_hi_w);
        } else {
            b.assert_eq(acc, pb.max_hi_w);
        }
    }

    let top_scales = [k.pow2_25, k.pow2_24, k.pow2_21];
    let q3_max_w = [k.f63, k.f127, k.f1023];
    let mut rem_checks = Vec::with_capacity(96);
    let mut hi_prod = b.one;
    for (qi, qb) in q_batch.iter().enumerate() {
        match qb.tree_i {
            0 => {
                let l2 = qb.idx_l2.unwrap();
                let lo22 = b.ef_fma(qb.idx_l1, k.pow2_11, qb.idx_l0);
                b.assert_ef_fma_eq(l2, k.pow2_22, lo22, qb.idx_w);
                rem_checks.push(b.ef_sub(k.f7, l2));
            }
            1 => {
                let l2 = qb.idx_l2.unwrap();
                let lo22 = b.ef_fma(qb.idx_l1, k.pow2_11, qb.idx_l0);
                b.assert_ef_fma_eq(l2, k.pow2_22, lo22, qb.idx_w);
                rem_checks.push(b.ef_sub(k.f3, l2));
            }
            _ => {
                b.assert_ef_fma_eq(qb.idx_l1, k.pow2_11, qb.idx_l0, qb.idx_w);
                rem_checks.push(b.ef_sub(k.f1023, qb.idx_l1));
            }
        }
        let q12 = b.ef_fma(qb.q2, k.pow2_11, qb.q1);
        let hi_q = b.ef_fma(qb.q3, k.pow2_22, q12);
        rem_checks.push(b.ef_sub(q3_max_w[qb.tree_i], qb.q3));

        let top_w = b.ef_fma(hi_q, k.pow2_11, qb.q0);
        b.assert_ef_fma_eq(top_w, top_scales[qb.tree_i], qb.idx_w, qb.lane_w);

        let d_hi = b.ef_sub(hi_q, k.max_hi_q[qb.tree_i]);
        hi_prod = if qi == 0 { d_hi } else { b.ef_mul(hi_prod, d_hi) };
    }
    let inv_hi_prod = b.witness_ef(b.val_ef(hi_prod).inv());
    b.assert_ef_fma_eq(hi_prod, inv_hi_prod, b.zero, b.one);

    // Step 5c: ONE contiguous `MODE_U11` block for all top-limb upper bounds
    for rem_w in rem_checks {
        b.range_u11_check_wire(rem_w);
    }
    let after_phase5 = b.used_rows();

    let trace = b.finish();
    let spare_rows = crate::l1_plonk::L1P_N_ROWS.saturating_sub(trace.used_rows);
    let breakdown = Wcpu128PlonkBreakdown {
        total_used: trace.used_rows,
        spare_rows,
        after_consts,
        after_pub,
        after_transcript,
        after_air_zc,
        after_whir_t0,
        after_whir_t1,
        after_whir_t2,
        after_phase5,
    };
    Ok((trace, breakdown))
}
