#![allow(dead_code)]
//! Direct 1-Hop **`L0a (RV32IM M16, 130.96 b Full-ZK) -> On-Chain L1_PLONK (32,768 × 32w + 8p)`** Circuit Compiler.
//!
//! Compiles the COMPLETE independent verifier `verify_inner_rv32(L0a)` (`fibonacci.elf`, `rollup_transfer.elf`,
//! and ANY RV32IM ELF fitting `<= 448` cycles, `<= 320` ROM, `<= 320` init) into `L1_PLONK` (`32,768 × 32w + 8p`):
//! - **Static-Topology Invariant:** `p_rows` (`Tree_pre`, `RT_PRE`) is **100% BIT-FOR-BIT IDENTICAL** for
//!   `fibonacci.elf`, `rollup_transfer.elf`, and EVERY `L0a` program under the same `InnerWhirConfig`!
//! - **Canonical `PubStmt16` (`128 B`) Binding:** Consumes all `16` public words via `TAG_PUB` LogUp:
//!     - `[0..5]`:  `prog_hash_gl16[0..5]` (320-bit universal ELF commitment)
//!     - `[5]`:     `pc_init`
//!     - `[6]`:     `exit_code + (n_pub_in << 32) + (n_pub_out << 40)` (`< 2^48 < P`)
//!     - `[7..12]`: `io_hash_gl16[0..5]` (`DM-GL16(DOMAIN_IO_PUB || pub_in[0..8] || pub_out[0..8])`)
//!     - `[12..16]`: `ctx[0..4]` (BCH transaction context binding)
//! - **Zero Soundness Compromises:** Verifies EVERY check of `verify_inner_rv32`:
//!   `compute_prog_hash_gl16` (`292` perms), `eval_pub_elf_at_point` (`6` MLEs), `Gl16Transcript` (`RATE = 11`),
//!   Libra-masked 6-layer `4-ary GKR-LogUp`, 9-rd deg-8 Zerocheck + `146`-constraint `RV32IM` AIR + `64`-frac leaf,
//!   9-rd deg-2 Shift + `eval_shift_t`, 2-round WHIR (`K = [6, 4], ds = [2], Q = [18, 14], d3 = [14, 13], mf = 6`),
//!   wrap-free `MODE_U12` PoW & query-index checks, `a_final(u_j)`, `eval_w0_rv32im`, and terminal WHIR equation!

use crate::dm_gl16::{
    build_elf_stream_elems, permute, Digest5, DOMAIN_ELF_PROG, DOMAIN_FS_IN, DOMAIN_LEAF,
    ELF_STREAM_ELEMS, MAX_ROM, RATE, RATE_EF, T, TAG_POW,
};
use crate::fft::bitrev;
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_logup::GKR4_DEG;
use crate::inner_rv32im::{
    InnerRv32Proof, InnerWhirConfig, PubStmtBytes, MAX_PUB_IN, MAX_PUB_OUT, SALT_ELEMS,
};
use crate::l1_plonk::{host_checks, L1PlonkBuilder, L1PlonkTrace, Wire3};
use crate::rv32im_air::{
    InnerProfile, PublicStatement, C_A0, C_B0, C_DT1_HI, C_DT2_HI, C_DTD_HI, C_FIN_TS, C_FIN_VAL,
    C_F_ARITH, C_F_BIT, C_F_CTRL, C_F_DIV, C_F_MEM, C_F_MUL, C_F_SHIFT, C_HALTED, C_IMM, C_M_ROM,
    C_M_SHAMT, C_M_U8, C_M_XOR4, C_NEW_RD, C_OLD_RD, C_PC, C_R0, C_RAM_ACTIVE, C_RAM_ADDR,
    C_RAM_STEP_HI, C_RD, C_RD_NZ, C_RS1, C_RS1_VAL, C_RS2, C_S0, C_S1, C_S2, C_TS1, C_TS2, C_TSD,
    C_U0, C_USE_IMM, C_V0, C_W0, C_X0, DEG_ZC, INV_16, INV_4, LOG_GROUPS, N_COLS, N_GROUPS, N_NEXT,
    POW2_31, POW2_32, TAG_BLIND, TAG_PUB_IN, TAG_PUB_OUT, TAG_RAM, TAG_REG, TAG_ROM, TAG_SHAMT,
    TAG_U8, TAG_XOR4,
};

pub const DOMAIN_IO_PUB: F = F(0x52454333494f5042); // "REC3IOPB"

/// Compute canonical `320`-bit `DM-GL16` commitment to bounded `(pub_in[8], pub_out[8])`.
pub fn compute_io_hash_gl16(
    pub_in: &[u32; MAX_PUB_IN],
    pub_out: &[(u32, u32); MAX_PUB_OUT],
) -> Digest5 {
    let mut elems = [F::ZERO; 25];
    elems[0] = DOMAIN_IO_PUB;
    for i in 0..MAX_PUB_IN {
        elems[1 + i] = F(pub_in[i] as u64);
    }
    for k in 0..MAX_PUB_OUT {
        elems[9 + 2 * k] = F(pub_out[k].0 as u64);
        elems[9 + 2 * k + 1] = F(pub_out[k].1 as u64);
    }
    let mut st = [F::ZERO; T];
    for chunk in elems.chunks(RATE) {
        for (i, &e) in chunk.iter().enumerate() {
            st[i] = st[i].add(e);
        }
        permute(&mut st);
    }
    [st[0], st[1], st[2], st[3], st[4]]
}

/// Pack `PubStmtBytes` (`180 B`) bijectively (via `io_hash_gl16`) into canonical `16` Goldilocks words (`128 B`).
pub fn pack_pub_stmt_16(ps: &PubStmtBytes) -> [F; 16] {
    let io_h = compute_io_hash_gl16(&ps.pub_in, &ps.pub_out);
    let mut out = [F::ZERO; 16];
    out[0..5].copy_from_slice(&ps.prog_hash_gl16);
    out[5] = F(ps.pc_init as u64);
    out[6] = F(
        (ps.exit_code as u64)
            + ((ps.n_pub_in as u64) << 32)
            + ((ps.n_pub_out as u64) << 40),
    );
    out[7..12].copy_from_slice(&io_h);
    out[12..16].copy_from_slice(&ps.ctx);
    out
}

// ========================================================================= Pre-allocated Constants

struct Consts {
    f2: Wire3,
    neg2: Wire3,
    f3: Wire3,
    f4: Wire3,
    f8: Wire3,
    f16: Wire3,
    f31: Wire3,
    f32: Wire3,
    f64: Wire3,
    f128: Wire3,
    f256: Wire3,
    f512: Wire3,
    f1024: Wire3,
    f2048: Wire3,
    f4096: Wire3,
    f65536: Wire3,
    f16777216: Wire3,
    pow2_11: Wire3,
    pow2_22: Wire3,
    pow2_31: Wire3,
    pow2_32: Wire3,
    pow2_33: Wire3,
    pow2_40: Wire3,
    u32_max: Wire3,
    u32_mask_hi24: Wire3,
    u32_mask_hi16: Wire3,
    inv2: Wire3,
    inv4: Wire3,
    inv16: Wire3,
    inv64: Wire3,
    ones3: Wire3,
    mask110: Wire3,
    mask011: Wire3,
    mask100: Wire3,
    tag_rom: Wire3,
    tag_reg: Wire3,
    tag_ram: Wire3,
    tag_pub_in: Wire3,
    tag_pub_out: Wire3,
    tag_u8: Wire3,
    tag_xor4: Wire3,
    tag_shamt: Wire3,
    tag_blind: Wire3,
    dom_io_pub: Wire3,
    dom_elf_prog: Wire3,
    dom_fs_012: Wire3,
    dom_fs_3: Wire3,
    dom_leaf_66: Wire3, // [DOMAIN_LEAF, 66, 0]
    dom_leaf_50: Wire3, // [DOMAIN_LEAF, 50, 0]
    tag_pow: Wire3,
    header_elems: Vec<Wire3>,
    // Small integers `0..16` for pub_in/out indices & powers of 2
    small_f: [Wire3; 16],
    // `1 << (1 << b)` for `b = 0..5` (`pow2_sh_val`)
    pow2_pow2: [Wire3; 5],
    // `2^k` for `k = 0..10`
    pow2_small: [Wire3; 10],
    // `n_scale` and `h_scale` for GKR4 layers `1..=6` (`2^{2k-1}`, `2^{2k-2}`)
    gkr_n_scale: [Wire3; 6],
    gkr_h_scale: [Wire3; 6],
    // Raw base-F `MODE_BF` rotations passed directly in `p[4]` (`0` constant rows!)
    bf_rots_p5: Vec<F>, // len 32 (stage_k=6, 32 pairs)
    bf_rots_p4: Vec<F>, // len 16 (stage_k=5, 16 pairs)
    bf_rots_p3: Vec<F>, // len 8  (stage_k=4, 8 pairs)
    bf_rots_p2: Vec<F>, // len 4  (stage_k=3, 4 pairs)
    bf_rots_p1: Vec<F>, // len 2  (stage_k=2, 2 pairs)
    // Merkle3 per-level constants for Tree 0 (`log_n = 28, d = 14`) and Tree 1 (`log_n = 24, d = 13`):
    t0_wm1: Vec<Wire3>,
    t0_idx_c: Vec<Wire3>,
    t0_idx_off: Wire3,
    t1_wm1: Vec<Wire3>,
    t1_idx_c: Vec<Wire3>,
    t1_idx_off: Wire3,
    // Deferred PoW & query-index constants (`MODE_U11`, 11-bit limbs)
    pow_scales: Vec<(u32, Wire3, u64, Wire3, Vec<Wire3>)>, // (bits, 2^bits, max_hi, max_hi_w, limbs_scales)
    t0_hi_scale: Wire3,   // 2^22
    t1_hi_scale: Wire3,   // 2^20
    t0_max_hi_m1: Wire3,
    t1_max_hi_m1: Wire3,
    t1_idx_hi_max: Wire3, // (1 << 9) - 1 = 511 (Tree 0 idx is exact 22 = 11+11 -> ZERO rem!)
    u10_max: Wire3,       // (1 << 10) - 1 = 1023 (for exit_code top 10 bits)
}

impl Consts {
    fn new(b: &mut L1PlonkBuilder, cfg: &InnerWhirConfig) -> Self {
        let profile = cfg.profile;
        assert_eq!(profile, InnerProfile::L0A_M16);
        let geoms = profile.round_geoms();

        let mk_bf_rots = |stage_k: usize| -> Vec<F> {
            let pairs = 1usize << (stage_k - 1);
            let w_inv = F::two_adic_generator(stage_k).inv();
            (0..pairs)
                .map(|m| w_inv.pow(bitrev(m, stage_k - 1) as u64))
                .collect()
        };

        let mk_m3 = |b: &mut L1PlonkBuilder, log_n: usize, depth: usize| -> (Vec<Wire3>, Vec<Wire3>, Wire3) {
            let w_inv_dom = F::two_adic_generator(log_n).inv();
            let mut wm1 = Vec::with_capacity(depth);
            let mut idx_c = Vec::with_capacity(depth);
            let mut p3 = 1u64;
            let mut w_cur = w_inv_dom;
            let mut off_sum = F::ZERO;
            for _lvl in 0..depth {
                let w1 = w_cur.sub(F::ONE);
                let w2 = w_cur.square().sub(F::ONE);
                let c1 = F(p3).mul(w1.inv());
                let c2 = F(2 * p3).mul(w2.inv());
                wm1.push(b.const3([F::ZERO, w1, w2]));
                idx_c.push(b.const3([F::ZERO, c1, c2]));
                off_sum = off_sum.add(c1).add(c2);
                w_cur = w_cur.square().mul(w_cur); // w_cur^3
                p3 *= 3;
            }
            let off_wire = b.const_f(off_sum.neg());
            (wm1, idx_c, off_wire)
        };

        let (t0_wm1, t0_idx_c, t0_idx_off) = mk_m3(b, geoms[0].log_n, geoms[0].merkle3_depth);
        let (t1_wm1, t1_idx_c, t1_idx_off) = mk_m3(b, geoms[1].log_n, geoms[1].merkle3_depth);

        let header_f = cfg.header_elems();
        let header_elems: Vec<Wire3> = header_f.iter().map(|&v| b.const_f(v)).collect();

        let small_f: [Wire3; 16] = std::array::from_fn(|i| match i {
            0 => b.zero,
            1 => b.one,
            _ => b.const_f(F(i as u64)),
        });
        let pow2_pow2: [Wire3; 5] = std::array::from_fn(|i| b.const_f(F(1u64 << (1usize << i))));
        let pow2_small: [Wire3; 10] = std::array::from_fn(|i| match i {
            0 => b.one,
            _ => b.const_f(F(1u64 << i)),
        });
        let gkr_n_scale: [Wire3; 6] = std::array::from_fn(|k| {
            let nv = 2 * (k + 1) - 1;
            b.const_f(F(1u64 << nv))
        });
        let gkr_h_scale: [Wire3; 6] = std::array::from_fn(|k| {
            let nv = 2 * (k + 1) - 1;
            b.const_f(F(1u64 << (nv - 1)))
        });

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
                lsc.push(if l == 0 { b.one } else { b.const_f(F(1u64 << (11 * l))) });
            }
            pow_scales.push((bits, sc, max_hi, max_hi_w, lsc));
        }

        let t0_h = geoms[0].tree_h; // 22
        let t1_h = geoms[1].tree_h; // 20
        let t0_max_hi = ((P - 1) >> t0_h) - 1;
        let t1_max_hi = ((P - 1) >> t1_h) - 1;
        let f2048 = b.const_f(F(2048));
        let t0_hi_scale = b.const_f(F(1u64 << t0_h));

        Self {
            f2: small_f[2],
            neg2: b.const_f(F(2).neg()),
            f3: small_f[3],
            f4: small_f[4],
            f8: small_f[8],
            f16: b.const_f(F(16)),
            f31: b.const_f(F(31)),
            f32: b.const_f(F(32)),
            f64: b.const_f(F(64)),
            f128: b.const_f(F(128)),
            f256: b.const_f(F(256)),
            f512: b.const_f(F(512)),
            f1024: b.const_f(F(1024)),
            f2048,
            f4096: b.const_f(F(4096)),
            f65536: b.const_f(F(65536)),
            f16777216: b.const_f(F(16777216)),
            pow2_11: f2048,
            pow2_22: t0_hi_scale,
            pow2_31: b.const_f(F(POW2_31)),
            pow2_32: b.const_f(F(POW2_32)),
            pow2_33: b.const_f(F(1u64 << 33)),
            pow2_40: b.const_f(F(1u64 << 40)),
            u32_max: b.const_f(F(0xFFFF_FFFF)),
            u32_mask_hi24: b.const_f(F(0xFFFF_FF00)),
            u32_mask_hi16: b.const_f(F(0xFFFF_0000)),
            inv2: b.const_f(F(INV_2)),
            inv4: b.const_f(F(INV_4)),
            inv16: b.const_f(F(INV_16)),
            inv64: b.const_f(F(64).inv()),
            ones3: b.const3([F::ONE, F::ONE, F::ONE]),
            mask110: b.const3([F::ONE, F::ONE, F::ZERO]),
            mask011: b.const3([F::ZERO, F::ONE, F::ONE]),
            mask100: b.const3([F::ONE, F::ZERO, F::ZERO]),
            tag_rom: small_f[TAG_ROM as usize],
            tag_reg: small_f[TAG_REG as usize],
            tag_ram: small_f[TAG_RAM as usize],
            tag_pub_in: small_f[TAG_PUB_IN as usize],
            tag_pub_out: small_f[TAG_PUB_OUT as usize],
            tag_u8: small_f[TAG_U8 as usize],
            tag_xor4: small_f[TAG_XOR4 as usize],
            tag_shamt: small_f[TAG_SHAMT as usize],
            tag_blind: small_f[TAG_BLIND as usize],
            dom_io_pub: b.const_f(DOMAIN_IO_PUB),
            dom_elf_prog: b.const_f(DOMAIN_ELF_PROG),
            dom_fs_012: b.const3([DOMAIN_FS_IN[0], DOMAIN_FS_IN[1], DOMAIN_FS_IN[2]]),
            dom_fs_3: b.const_f(DOMAIN_FS_IN[3]),
            dom_leaf_66: b.const3([DOMAIN_LEAF, F(66), F::ZERO]),
            dom_leaf_50: b.const3([DOMAIN_LEAF, F(50), F::ZERO]),
            tag_pow: b.const_f(TAG_POW),
            header_elems,
            small_f,
            pow2_pow2,
            pow2_small,
            gkr_n_scale,
            gkr_h_scale,
            bf_rots_p5: mk_bf_rots(6),
            bf_rots_p4: mk_bf_rots(5),
            bf_rots_p3: mk_bf_rots(4),
            bf_rots_p2: mk_bf_rots(3),
            bf_rots_p1: mk_bf_rots(2),
            t0_wm1,
            t0_idx_c,
            t0_idx_off,
            t1_wm1,
            t1_idx_c,
            t1_idx_off,
            pow_scales,
            t0_hi_scale,
            t1_hi_scale: b.const_f(F(1u64 << t1_h)),
            t0_max_hi_m1: b.const_f(F(t0_max_hi)),
            t1_max_hi_m1: b.const_f(F(t1_max_hi)),
            t1_idx_hi_max: b.const_f(F((1u64 << (t1_h - 11)) - 1)),
            u10_max: b.const_f(F(1023)),
        }
    }
}

// ========================================================================= Aligned-EF Circuit `Gl16Transcript`

#[derive(Clone, Copy)]
enum SlotItem {
    Single(Wire3), // base-F wire `[x, 0, 0]`
    Full3(Wire3),  // 3-element `EF` wire `[x0, x1, x2]`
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
    deferred_idxs: Vec<(Wire3, usize)>,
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
            deferred_idxs: Vec::new(),
        }
    }

    fn flush_one_chunk(&mut self, b: &mut L1PlonkBuilder) {
        // Pack up to `RATE_EF = 9` elements (`3` aligned `EF`s!) from `self.queue` into `[p0, p1, p2, 0]`!
        // Preserves aligned `Full3(w)` wires with ZERO pack/unpack rows!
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
            // Pull `need_in_port` singles (splitting a `Full3` at front if needed)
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

    /// Squeeze an `EF` (returns an arbitrary-fanout `Wire3` if `promote_out` is true, or raw `+2` wire if false).
    fn squeeze_ef(&mut self, b: &mut L1PlonkBuilder, promote_out: bool) -> Wire3 {
        let q = self.ensure_squeeze(b, 3);
        let w = if q % 3 == 0 {
            let c = self.get_sqz_cache(b);
            let raw = c[q / 3];
            if promote_out { b.promote(raw) } else { raw }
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
        // Witness nonce safely as base-F (put in slot 2 = `+1` fanout -> 0 unused reads!)
        let [_, _, nw_raw, _] = b.witness3_batch4([[F::ZERO; 3], [F::ZERO; 3], [F(nonce), F::ZERO, F::ZERO], [F::ZERO; 3]]);
        let nw = b.lane_fma(nw_raw, k.mask100, b.zero);
        self.absorb_fs(b, &[k.tag_pow, nw]);
        self.flush_one_chunk(b);
        self.mode = CTrMode::Squeeze(1);
        let st0 = self.get_sqz_lane(b, 0);
        // `st0` is read ONLY ONCE (in Phase 5 PoW check) -> ZERO `promote()`!
        self.deferred_pows.push((st0, bits));
    }

    fn squeeze_indices(&mut self, b: &mut L1PlonkBuilder, count: usize, tree_h: usize) -> Vec<Wire3> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let lane = self.squeeze_f(b);
            // `lane` is read ONLY ONCE (in Phase 5 query-idx check) -> ZERO `promote()`!
            self.deferred_idxs.push((lane, tree_h));
            out.push(lane);
        }
        out
    }
}

// ========================================================================= Witness Batching Helpers

/// Witness a slice of `EF`s using `witness3_batch4` (`[+2, +1, +1, +2]` fanout), promoting slots 1 & 2
/// so every returned wire can be read up to 2 times!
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

/// Witness a slice of `EF`s and promote every wire to arbitrary fanout.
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
                out.push(b.promote(ws[j]));
            }
        }
        i += 4;
    }
    out
}

// ========================================================================= Algebraic Circuit Primitives

fn c_eval_eq(b: &mut L1PlonkBuilder, x: &[Wire3], y: &[Wire3], f2: Wire3) -> Wire3 {
    assert_eq!(x.len(), y.len());
    let one = b.one;
    let mut acc = one;
    for i in 0..x.len() {
        // eq(xi, yi) = 1 - xi - yi + 2*xi*yi = (2*xi - 1)*yi + (1 - xi)
        let two_x_m1 = b.ef_fma(x[i], f2, b.neg_one);
        let om_x = b.ef_sub(one, x[i]);
        let term = b.ef_fma(two_x_m1, y[i], om_x);
        acc = if i == 0 { term } else { b.ef_mul(acc, term) };
    }
    acc
}

/// Precomputed `eq(x, y)` where `two_x_m1[i] = 2*x[i] - 1` and `om_x[i] = 1 - x[i]` (`19` rows vs `39` for 10 vars!).
fn c_eval_eq_precomp(b: &mut L1PlonkBuilder, two_x_m1: &[Wire3], om_x: &[Wire3], y: &[Wire3]) -> Wire3 {
    assert_eq!(two_x_m1.len(), y.len());
    let mut acc = b.one;
    for i in 0..y.len() {
        let term = b.ef_fma(two_x_m1[i], y[i], om_x[i]);
        acc = if i == 0 { term } else { b.ef_mul(acc, term) };
    }
    acc
}

/// Direct sumcheck step reading each `send[j]` ONLY ONCE!
/// Given `p(0) + p(1) == claim` and `send = [c0, c2, ..., c_D]` (`len == D >= 2`):
/// `p(r) = c0*(1 - 2*r) + claim*r + r*(r - 1) * sum_{j=1..D} send[j] * (1 + r + ... + r^{j-1})`.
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
    let r_rm1 = b.ef_mul(r, r_m1);
    let one_m_2r = b.ef_fma(neg2, r, one);
    let t0 = b.ef_mul(send[0], one_m_2r);
    let t1 = b.ef_fma(claim, r, t0);
    b.ef_fma(r_rm1, sum_q, t1)
}

fn c_build_eq_table(b: &mut L1PlonkBuilder, r: &[Wire3], limit: usize) -> Vec<Wire3> {
    let m = r.len();
    let full = 1usize << m;
    let mut cur = vec![b.one];
    for bit in 0..m {
        let rb = r[bit];
        let half = 1usize << bit;
        let next_cap = (2 * half).min(if bit == m - 1 { limit } else { full });
        let mut next = vec![b.zero; next_cap];
        for i in 0..half {
            let v = cur[i];
            if i + half < next_cap {
                let hi = b.ef_mul(v, rb);
                let lo = b.ef_sub(v, hi);
                next[i] = lo;
                next[i + half] = hi;
            } else if i < next_cap {
                let om = b.ef_sub(b.one, rb);
                next[i] = b.ef_mul(v, om);
            }
        }
        cur = next;
    }
    cur
}

fn c_eval_poly_horner(b: &mut L1PlonkBuilder, coeffs: &[Wire3], x: Wire3) -> Wire3 {
    let mut acc = *coeffs.last().unwrap();
    for &c in coeffs.iter().rev().skip(1) {
        acc = b.ef_fma(acc, x, c);
    }
    acc
}

fn c_eval_shift_t(b: &mut L1PlonkBuilder, x: &[Wire3], y: &[Wire3], f2: Wire3) -> Wire3 {
    let l = x.len();
    let one = b.one;
    let mut om_x = Vec::with_capacity(l);
    let mut om_y = Vec::with_capacity(l);
    for i in 0..l {
        om_x.push(b.ef_sub(one, x[i]));
        om_y.push(b.ef_sub(one, y[i]));
    }
    let mut suffix_eq = vec![one; l + 1];
    for bit in (0..l).rev() {
        let two_x_m1 = b.ef_fma(x[bit], f2, b.neg_one);
        let eq_b = b.ef_fma(two_x_m1, y[bit], om_x[bit]);
        suffix_eq[bit] = if bit == l - 1 { eq_b } else { b.ef_mul(suffix_eq[bit + 1], eq_b) };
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

// ========================================================================= RV32IM AIR + 64-Frac Leaf in Circuit

struct CircuitRowCoords {
    row_val: Wire3,
    eq_zero: Wire3,
    eq_last_exec: Wire3,
    is_exec: Wire3,
    is_exec_trans: Wire3,
    is_lo32: Wire3,
    is_ge32_exec: Wire3,
    is_lo256: Wire3,
    is_blind_gkr: Wire3,
    a4_val: Wire3,
    b4_val: Wire3,
    xor4_val: Wire3,
    pow2_sh_val: Wire3,
}

fn c_eval_row_coords(b: &mut L1PlonkBuilder, x: &[Wire3], k: &Consts) -> CircuitRowCoords {
    let l = x.len(); // 9
    let one = b.one;
    let mut om_x = Vec::with_capacity(l);
    for i in 0..l {
        om_x.push(b.ef_sub(one, x[i]));
    }
    let mut row_val = x[0];
    for bit in 1..l {
        row_val = b.ef_fma(x[bit], k.pow2_small[bit], row_val);
    }
    let mut eq_zero = om_x[0];
    for bit in 1..l {
        eq_zero = b.ef_mul(eq_zero, om_x[bit]);
    }
    let x87 = b.ef_mul(x[l - 1], x[l - 2]);
    let is_blind = b.ef_mul(x87, x[l - 3]);
    let is_exec = b.ef_sub(one, is_blind);
    let is_blind_gkr = b.ef_mul(is_blind, om_x[l - 4]);

    let mut eq_last_exec = b.ef_mul(x87, om_x[l - 3]);
    for bit in 0..(l - 3) {
        eq_last_exec = b.ef_mul(eq_last_exec, x[bit]);
    }
    let is_exec_trans = b.ef_sub(is_exec, eq_last_exec);

    let mut is_lo32 = om_x[5];
    for bit in 6..l {
        is_lo32 = b.ef_mul(is_lo32, om_x[bit]);
    }
    let is_ge32_exec = b.ef_sub(is_exec, is_lo32);
    let is_lo256 = om_x[8];

    let mut b4_val = x[0];
    let mut a4_val = x[4];
    let mut xor4_val = b.zero;
    for bit in 0..4 {
        let w = k.pow2_small[bit];
        let xb = x[bit];
        let xa = x[bit + 4];
        if bit > 0 {
            b4_val = b.ef_fma(xb, w, b4_val);
            a4_val = b.ef_fma(xa, w, a4_val);
        }
        // xa ^ xb = xa + xb - 2*xa*xb = xa*(1 - 2*xb) + xb
        let one_m_2xb = b.ef_fma(xb, k.f2, b.neg_one); // 2*xb - 1
        let neg_one_m_2xb = b.ef_neg(one_m_2xb); // 1 - 2*xb
        let xab = b.ef_fma(xa, neg_one_m_2xb, xb);
        xor4_val = if bit == 0 { xab } else { b.ef_fma(xab, w, xor4_val) };
    }

    let mut pow2_sh_val = one;
    for bit in 0..5 {
        // (1 - x[bit]) + mult * x[bit] = 1 + (mult - 1) * x[bit]
        let mult_m1 = b.ef_sub(k.pow2_pow2[bit], one);
        let fac = b.ef_fma(x[bit], mult_m1, one);
        pow2_sh_val = if bit == 0 { fac } else { b.ef_mul(pow2_sh_val, fac) };
    }

    CircuitRowCoords {
        row_val,
        eq_zero,
        eq_last_exec,
        is_exec,
        is_exec_trans,
        is_lo32,
        is_ge32_exec,
        is_lo256,
        is_blind_gkr,
        a4_val,
        b4_val,
        xor4_val,
        pow2_sh_val,
    }
}

struct CircuitPubRow {
    rom_active: Wire3,
    rom_fp: Wire3,
    is_elf_init: Wire3,
    elf_init_addr: Wire3,
    ram_init_val: Wire3,
    is_extra_ram: Wire3,
    is_ram_step: Wire3,
    pub_in_active: Wire3,
    pub_in_fp: Wire3,
    pub_out_active: Wire3,
    pub_out_fp: Wire3,
}

fn c_recon4(b: &mut L1PlonkBuilder, bytes: &[Wire3], k: &Consts) -> Wire3 {
    let t1 = b.ef_fma(bytes[1], k.f256, bytes[0]);
    let t2 = b.ef_fma(bytes[2], k.f65536, t1);
    b.ef_fma(bytes[3], k.f16777216, t2)
}

fn c_bool_chk(b: &mut L1PlonkBuilder, v: Wire3) -> Wire3 {
    let vm1 = b.ef_sub(v, b.one);
    b.ef_mul(v, vm1)
}

fn c_eval_rv32im_air(
    b: &mut L1PlonkBuilder,
    rc: &CircuitRowCoords,
    col: &[Wire3; N_COLS],
    next: &[Wire3; N_NEXT],
    pr: &CircuitPubRow,
    pc_init: Wire3,
    exit_code: Wire3,
    alpha_air: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    let pc = col[C_PC];
    let halted = col[C_HALTED];
    let f_arith = col[C_F_ARITH];
    let f_ctrl = col[C_F_CTRL];
    let f_bit = col[C_F_BIT];
    let f_shift = col[C_F_SHIFT];
    let f_mul = col[C_F_MUL];
    let f_div = col[C_F_DIV];
    let f_mem = col[C_F_MEM];

    let mut sum_f7 = b.ef_add(f_arith, f_ctrl);
    sum_f7 = b.ef_add(sum_f7, f_bit);
    sum_f7 = b.ef_add(sum_f7, f_shift);
    sum_f7 = b.ef_add(sum_f7, f_mul);
    sum_f7 = b.ef_add(sum_f7, f_div);
    sum_f7 = b.ef_add(sum_f7, f_mem);
    let om_halted = b.ef_sub(one, halted);
    let f_sys = b.ef_sub(om_halted, sum_f7);

    let s0 = col[C_S0];
    let s1 = col[C_S1];
    let s2 = col[C_S2];
    let ns0 = b.ef_sub(one, s0);
    let ns1 = b.ef_sub(one, s1);
    let ns2 = b.ef_sub(one, s2);
    let sub00 = b.ef_mul(ns0, ns1);
    let sub01 = b.ef_mul(s0, ns1);
    let sub10 = b.ef_mul(ns0, s1);
    let sub11 = b.ef_mul(s0, s1);

    let use_imm = col[C_USE_IMM];
    let rs1_val = col[C_RS1_VAL];
    let rd_nz = col[C_RD_NZ];
    let old_rd = col[C_OLD_RD];
    let new_rd = col[C_NEW_RD];

    let a_word = c_recon4(b, &col[C_A0..C_A0 + 4], k);
    let b_word = c_recon4(b, &col[C_B0..C_B0 + 4], k);
    let r_word = c_recon4(b, &col[C_R0..C_R0 + 4], k);
    let x_word = c_recon4(b, &col[C_X0..C_X0 + 4], k);
    let u_word = c_recon4(b, &col[C_U0..C_U0 + 4], k);

    let u0 = col[C_U0]; let u1 = col[C_U0 + 1]; let u2 = col[C_U0 + 2]; let u3 = col[C_U0 + 3];
    let v0 = col[C_V0]; let v1 = col[C_V0 + 1]; let v2 = col[C_V0 + 2]; let v3 = col[C_V0 + 3];
    let w0 = col[C_W0]; let w1 = col[C_W0 + 1]; let w2 = col[C_W0 + 2]; let w3 = col[C_W0 + 3];
    let imm = col[C_IMM];
    let next_pc = next[0];
    let next_halted = next[1];
    let next_ram_active = next[2];

    let ie = rc.is_exec;
    let iet = rc.is_exec_trans;
    let act = b.ef_mul(ie, om_halted);

    let mut c: Vec<Wire3> = Vec::with_capacity(150);

    // 1. Boundaries, Booleanity, HALT Freeze
    let pc_m_init = b.ef_sub(pc, pc_init);
    c.push(b.ef_mul(rc.eq_zero, pc_m_init));
    c.push(b.ef_mul(rc.eq_zero, halted));
    c.push(b.ef_mul(rc.eq_last_exec, om_halted));

    for &bv in &[
        halted, f_arith, f_ctrl, f_bit, f_shift, f_mul, f_div, f_mem, f_sys, s0, s1, s2, use_imm,
        rd_nz,
    ] {
        let bc = c_bool_chk(b, bv);
        c.push(b.ef_mul(ie, bc));
    }

    let ie_h = b.ef_mul(ie, halted);
    c.push(b.ef_mul(ie_h, sum_f7));
    let iet_h = b.ef_mul(iet, halted);
    let om_nh = b.ef_sub(one, next_halted);
    c.push(b.ef_mul(iet_h, om_nh));
    let npc_m_pc = b.ef_sub(next_pc, pc);
    c.push(b.ef_mul(iet_h, npc_m_pc));

    let om_fmem = b.ef_sub(one, f_mem);
    let act_nfmem = b.ef_mul(act, om_fmem);
    let aw_m_rs1 = b.ef_sub(a_word, rs1_val);
    c.push(b.ef_mul(act_nfmem, aw_m_rs1));

    let act_ui = b.ef_mul(act, use_imm);
    let bw_m_imm = b.ef_sub(b_word, imm);
    c.push(b.ef_mul(act_ui, bw_m_imm));

    let om_fsys = b.ef_sub(one, f_sys);
    let om_rdnz = b.ef_sub(one, rd_nz);
    let act_nfsys = b.ef_mul(act, om_fsys);
    let act_nfsys_nrd = b.ef_mul(act_nfsys, om_rdnz);
    c.push(b.ef_mul(act_nfsys_nrd, new_rd));

    let is_ecall = b.ef_mul(f_sys, ns0);
    let om_u0 = b.ef_sub(one, u0);
    let om_u1 = b.ef_sub(one, u1);
    let om_u01 = b.ef_mul(om_u0, om_u1);
    let is_halt_ecall = b.ef_mul(is_ecall, om_u01);
    let t_seq = b.ef_sub(om_halted, f_ctrl);
    let is_normal_seq = b.ef_sub(t_seq, is_halt_ecall);
    let iet_nh = b.ef_mul(iet, om_halted);
    let nh_m_he = b.ef_sub(next_halted, is_halt_ecall);
    c.push(b.ef_mul(iet_nh, nh_m_he));
    let pc_p4 = b.ef_add(pc, k.f4);
    let npc_m_p4 = b.ef_sub(next_pc, pc_p4);
    let iet_seq = b.ef_mul(iet, is_normal_seq);
    c.push(b.ef_mul(iet_seq, npc_m_p4));
    let iet_he = b.ef_mul(iet, is_halt_ecall);
    c.push(b.ef_mul(iet_he, npc_m_pc));

    // Shared signed shifts & diffs
    let w0_2 = b.ef_mul(w0, k.f2);
    let w1_2 = b.ef_mul(w1, k.f2);
    let sgn_a_f = b.ef_sub(one, w0_2);
    let sgn_b_f = b.ef_sub(one, w1_2);
    let a_signed = b.ef_fma(sgn_a_f, k.pow2_31, a_word);
    let b_signed = b.ef_fma(sgn_b_f, k.pow2_31, b_word);
    let v0_p32 = b.ef_mul(v0, k.pow2_32);
    let a_p_b = b.ef_add(a_word, b_word);
    let r_p_b = b.ef_add(r_word, b_word);
    let a_p_v0p32 = b.ef_add(a_word, v0_p32);
    let eq_sub_u = b.ef_sub(r_p_b, a_p_v0p32);
    let r_p_bs = b.ef_add(r_word, b_signed);
    let as_p_v0p32 = b.ef_add(a_signed, v0_p32);
    let eq_sub_s = b.ef_sub(r_p_bs, as_p_v0p32);

    // 2. Class 0: f_arith
    let fa = b.ef_mul(ie, f_arith);
    for &bv in &[v0, w0, w1] {
        let bc = c_bool_chk(b, bv);
        c.push(b.ef_mul(fa, bc));
    }
    let fa_ns2 = b.ef_mul(fa, ns2);
    let fa_s2 = b.ef_mul(fa, s2);
    let fa_add = b.ef_mul(fa_ns2, sub00);
    let r_p_v0p32 = b.ef_add(r_word, v0_p32);
    let eq_add = b.ef_sub(r_p_v0p32, a_p_b);
    c.push(b.ef_mul(fa_add, eq_add));
    let fa_sub = b.ef_mul(fa_ns2, sub01);
    c.push(b.ef_mul(fa_sub, eq_sub_u));
    let fa_slt = b.ef_mul(fa_ns2, sub10);
    c.push(b.ef_mul(fa_slt, eq_sub_s));
    let fa_sltu = b.ef_mul(fa_ns2, sub11);
    c.push(b.ef_mul(fa_sltu, eq_sub_u));
    let fa_lui = b.ef_mul(fa_s2, sub00);
    let rw_m_imm = b.ef_sub(r_word, imm);
    c.push(b.ef_mul(fa_lui, rw_m_imm));
    let fa_auipc = b.ef_mul(fa_s2, sub01);
    let pc_p_imm = b.ef_add(pc, imm);
    let eq_auipc = b.ef_sub(r_p_v0p32, pc_p_imm);
    c.push(b.ef_mul(fa_auipc, eq_auipc));

    let fa_is_cmp = b.ef_mul(ns2, s1);
    let v0_m_rw = b.ef_sub(v0, r_word);
    let fa_res = b.ef_fma(fa_is_cmp, v0_m_rw, r_word);
    let fa_rd = b.ef_mul(fa, rd_nz);
    let nrd_m_fares = b.ef_sub(new_rd, fa_res);
    c.push(b.ef_mul(fa_rd, nrd_m_fares));

    // 3. Class 1: f_ctrl
    let fc = b.ef_mul(ie, f_ctrl);
    for &bv in &[v0, v2, v3, w0, w1, w2] {
        let bc = c_bool_chk(b, bv);
        c.push(b.ef_mul(fc, bc));
    }
    let fc_ns2 = b.ef_mul(fc, ns2);
    let fc_s2 = b.ef_mul(fc, s2);
    let fc_jalr = b.ef_mul(fc_ns2, sub01);
    let fc_beq = b.ef_mul(fc_ns2, sub10);
    let fc_bne = b.ef_mul(fc_ns2, sub11);
    let fc_blt = b.ef_mul(fc_s2, sub00);
    let fc_bge = b.ef_mul(fc_s2, sub01);
    let fc_bltu = b.ef_mul(fc_s2, sub10);
    let fc_bgeu = b.ef_mul(fc_s2, sub11);

    let xw_p_v3p32 = b.ef_fma(v3, k.pow2_32, x_word);
    let rs1_p_imm = b.ef_add(rs1_val, imm);
    let xw_p_w2_p_v3 = b.ef_add(xw_p_v3p32, w2);
    let eq_jalr = b.ef_sub(xw_p_w2_p_v3, rs1_p_imm);
    c.push(b.ef_mul(fc_jalr, eq_jalr));

    let ns2_sub01 = b.ef_mul(ns2, sub01);
    let fc_not_jalr = b.ef_sub(one, ns2_sub01);
    let fc_nj = b.ef_mul(fc, fc_not_jalr);
    let eq_br_tgt = b.ef_sub(xw_p_v3p32, pc_p_imm);
    c.push(b.ef_mul(fc_nj, eq_br_tgt));

    let fc_is_jump = b.ef_mul(ns2, ns1);
    let fc_jmp = b.ef_mul(fc, fc_is_jump);
    let om_v2 = b.ef_sub(one, v2);
    c.push(b.ef_mul(fc_jmp, om_v2));
    let fc_jmp_rd = b.ef_mul(fc_jmp, rd_nz);
    let nrd_m_p4 = b.ef_sub(new_rd, pc_p4);
    c.push(b.ef_mul(fc_jmp_rd, nrd_m_p4));

    let fc_eq_grp = b.ef_mul(fc_ns2, s1);
    let ab_diff = b.ef_sub(a_word, b_word);
    let fc_eq_v0 = b.ef_mul(fc_eq_grp, v0);
    c.push(b.ef_mul(fc_eq_v0, ab_diff));
    let om_v0 = b.ef_sub(one, v0);
    let neg_om_v0 = b.ef_neg(om_v0);
    let eq_inv = b.ef_fma(ab_diff, v1, neg_om_v0);
    c.push(b.ef_mul(fc_eq_grp, eq_inv));
    let v2_m_v0 = b.ef_sub(v2, v0);
    let v2_m_omv0 = b.ef_sub(v2, om_v0);
    c.push(b.ef_mul(fc_beq, v2_m_v0));
    c.push(b.ef_mul(fc_bne, v2_m_omv0));

    let fc_s_grp = b.ef_mul(fc_s2, ns1);
    c.push(b.ef_mul(fc_s_grp, eq_sub_s));
    c.push(b.ef_mul(fc_blt, v2_m_v0));
    c.push(b.ef_mul(fc_bge, v2_m_omv0));

    let fc_u_grp = b.ef_mul(fc_s2, s1);
    c.push(b.ef_mul(fc_u_grp, eq_sub_u));
    c.push(b.ef_mul(fc_bltu, v2_m_v0));
    c.push(b.ef_mul(fc_bgeu, v2_m_omv0));

    let xw_m_p4 = b.ef_sub(x_word, pc_p4);
    let ctrl_next_pc = b.ef_fma(v2, xw_m_p4, pc_p4);
    let iet_fc = b.ef_mul(iet, f_ctrl);
    let npc_m_ctrl = b.ef_sub(next_pc, ctrl_next_pc);
    c.push(b.ef_mul(iet_fc, npc_m_ctrl));

    // 4. Class 2: f_bit
    let fb = b.ef_mul(ie, f_bit);
    let ab_m_x = b.ef_sub(a_p_b, x_word);
    let ab_p_x = b.ef_add(a_p_b, x_word);
    let and_res = b.ef_mul(ab_m_x, k.inv2);
    let or_res = b.ef_mul(ab_p_x, k.inv2);
    let fb00 = b.ef_mul(fb, sub00);
    let fb01 = b.ef_mul(fb, sub01);
    let fb10 = b.ef_mul(fb, sub10);
    let rw_m_xw = b.ef_sub(r_word, x_word);
    let rw_m_and = b.ef_sub(r_word, and_res);
    let rw_m_or = b.ef_sub(r_word, or_res);
    c.push(b.ef_mul(fb00, rw_m_xw));
    c.push(b.ef_mul(fb01, rw_m_and));
    c.push(b.ef_mul(fb10, rw_m_or));
    let fb_rd = b.ef_mul(fb, rd_nz);
    let nrd_m_rw = b.ef_sub(new_rd, r_word);
    c.push(b.ef_mul(fb_rd, nrd_m_rw));

    // 5. Class 3: f_shift
    let fsh = b.ef_mul(ie, f_shift);
    let bc_w0 = c_bool_chk(b, w0);
    c.push(b.ef_mul(fsh, bc_w0));
    let fsh00 = b.ef_mul(fsh, sub00);
    let aw_v0 = b.ef_mul(a_word, v0);
    let rw_p_xwp32 = b.ef_fma(x_word, k.pow2_32, r_word);
    let eq_sll = b.ef_sub(aw_v0, rw_p_xwp32);
    c.push(b.ef_mul(fsh00, eq_sll));
    let x3_2 = b.ef_mul(col[C_X0 + 3], k.f2);
    let eq_sll_u3 = b.ef_sub(u3, x3_2);
    c.push(b.ef_mul(fsh00, eq_sll_u3));

    let fsh01 = b.ef_mul(fsh, sub01);
    let rw_v0_p_xw = b.ef_fma(r_word, v0, x_word);
    let eq_srl = b.ef_sub(rw_v0_p_xw, a_word);
    c.push(b.ef_mul(fsh01, eq_srl));
    let v0_m1 = b.ef_sub(v0, one);
    let xw_p_uw = b.ef_add(x_word, u_word);
    let eq_rem_sh = b.ef_sub(xw_p_uw, v0_m1);
    c.push(b.ef_mul(fsh01, eq_rem_sh));

    let fsh10 = b.ef_mul(fsh, sub10);
    let w0_p32 = b.ef_mul(w0, k.pow2_32);
    let a_p_sra = b.ef_fma(w0_p32, v0_m1, a_word);
    let eq_sra = b.ef_sub(rw_v0_p_xw, a_p_sra);
    c.push(b.ef_mul(fsh10, eq_sra));
    c.push(b.ef_mul(fsh10, eq_rem_sh));
    let fsh_rd = b.ef_mul(fsh, rd_nz);
    c.push(b.ef_mul(fsh_rd, nrd_m_rw));

    // 6. Class 4: f_mul
    let fm = b.ef_mul(ie, f_mul);
    c.push(b.ef_mul(fm, bc_w0));
    let bc_w1 = c_bool_chk(b, w1);
    c.push(b.ef_mul(fm, bc_w1));
    let v1_m1 = b.ef_sub(v1, one);
    let v1_m2 = b.ef_sub(v1, k.f2);
    let v1_01 = b.ef_mul(v1, v1_m1);
    let v1_012 = b.ef_mul(v1_01, v1_m2);
    c.push(b.ef_mul(fm, v1_012));
    let ab_prod = b.ef_mul(a_word, b_word);
    let eq_mul = b.ef_sub(rw_p_xwp32, ab_prod);
    c.push(b.ef_mul(fm, eq_mul));
    let xw_m_max = b.ef_sub(x_word, k.u32_max);
    let eq_mul_inv = b.ef_fma(xw_m_max, v0, b.neg_one);
    c.push(b.ef_mul(fm, eq_mul_inv));

    let fm_mulh = b.ef_mul(fm, sub01);
    let fm_mulhsu = b.ef_mul(fm, sub10);
    let fm_mulhu = b.ef_mul(fm, sub11);
    let uw_p_w0b = b.ef_fma(w0, b_word, u_word);
    let uw_p_w0b_w1a = b.ef_fma(w1, a_word, uw_p_w0b);
    let xw_p_v1p32 = b.ef_fma(v1, k.pow2_32, x_word);
    let eq_mulh = b.ef_sub(uw_p_w0b_w1a, xw_p_v1p32);
    let eq_mulhsu = b.ef_sub(uw_p_w0b, xw_p_v1p32);
    let uw_m_xw = b.ef_sub(u_word, x_word);
    c.push(b.ef_mul(fm_mulh, eq_mulh));
    c.push(b.ef_mul(fm_mulhsu, eq_mulhsu));
    c.push(b.ef_mul(fm_mulhu, uw_m_xw));
    let rw_m_uw = b.ef_sub(r_word, u_word);
    let mul_out = b.ef_fma(sub00, rw_m_uw, u_word);
    let fm_rd = b.ef_mul(fm, rd_nz);
    let nrd_m_mul = b.ef_sub(new_rd, mul_out);
    c.push(b.ef_mul(fm_rd, nrd_m_mul));

    // 7. Class 5: f_div
    let fd = b.ef_mul(ie, f_div);
    let bc_v0 = c_bool_chk(b, v0);
    let bc_w2 = c_bool_chk(b, w2);
    c.push(b.ef_mul(fd, bc_v0));
    c.push(b.ef_mul(fd, bc_w0));
    c.push(b.ef_mul(fd, bc_w1));
    c.push(b.ef_mul(fd, bc_w2));
    let fd_v0 = b.ef_mul(fd, v0);
    c.push(b.ef_mul(fd_v0, b_word));
    let eq_b_inv = b.ef_fma(b_word, v1, neg_om_v0);
    c.push(b.ef_mul(fd, eq_b_inv));

    let fd_u = b.ef_mul(fd, s0);
    let fd_u_nz = b.ef_mul(fd_u, om_v0);
    let rw_b_p_xw = b.ef_fma(r_word, b_word, x_word);
    let eq_divu = b.ef_sub(rw_b_p_xw, a_word);
    let xw_p1_p_uw = b.ef_add(xw_p_uw, one);
    let eq_remu = b.ef_sub(xw_p1_p_uw, b_word);
    c.push(b.ef_mul(fd_u_nz, eq_divu));
    c.push(b.ef_mul(fd_u_nz, eq_remu));

    let max_m_rw = b.ef_sub(k.u32_max, r_word);
    let divu_out = b.ef_fma(v0, max_m_rw, r_word);
    let aw_m_xw = b.ef_sub(a_word, x_word);
    let remu_out = b.ef_fma(v0, aw_m_xw, x_word);
    let fd01 = b.ef_mul(fd, sub01);
    let fd01_rd = b.ef_mul(fd01, rd_nz);
    let nrd_m_divu = b.ef_sub(new_rd, divu_out);
    c.push(b.ef_mul(fd01_rd, nrd_m_divu));
    let fd11 = b.ef_mul(fd, sub11);
    let fd11_rd = b.ef_mul(fd11, rd_nz);
    let nrd_m_remu = b.ef_sub(new_rd, remu_out);
    c.push(b.ef_mul(fd11_rd, nrd_m_remu));

    let fd_s = b.ef_mul(fd, ns0);
    let fd_s_nz = b.ef_mul(fd_s, om_v0);
    let two_aw = b.ef_mul(a_word, k.f2);
    let two_bw = b.ef_mul(b_word, k.f2);
    let p32_m_2a = b.ef_sub(k.pow2_32, two_aw);
    let p32_m_2b = b.ef_sub(k.pow2_32, two_bw);
    let abs_a = b.ef_fma(w0, p32_m_2a, a_word);
    let abs_b = b.ef_fma(w1, p32_m_2b, b_word);
    // q_neg = w0 + w1 - 2*w0*w1 = w0*(1 - 2*w1) + w1
    let q_neg = b.ef_fma(w0, sgn_b_f, w1);
    let v3_m_qneg = b.ef_sub(v3, q_neg);
    c.push(b.ef_mul(fd_s, v3_m_qneg));
    let rw_absb_p_xw = b.ef_fma(r_word, abs_b, x_word);
    let eq_divs = b.ef_sub(rw_absb_p_xw, abs_a);
    let eq_rems = b.ef_sub(xw_p1_p_uw, abs_b);
    c.push(b.ef_mul(fd_s_nz, eq_divs));
    c.push(b.ef_mul(fd_s_nz, eq_rems));

    let fd00 = b.ef_mul(fd, sub00);
    let fd10 = b.ef_mul(fd, sub10);
    let fd_div_nz = b.ef_mul(fd00, om_v0);
    let fd_rem_nz = b.ef_mul(fd10, om_v0);
    let fd_div_nz_w2 = b.ef_mul(fd_div_nz, w2);
    let fd_rem_nz_w2 = b.ef_mul(fd_rem_nz, w2);
    c.push(b.ef_mul(fd_div_nz_w2, r_word));
    let om_w2 = b.ef_sub(one, w2);
    let neg_om_w2 = b.ef_neg(om_w2);
    let eq_r_inv = b.ef_fma(r_word, w3, neg_om_w2);
    c.push(b.ef_mul(fd_div_nz, eq_r_inv));
    c.push(b.ef_mul(fd_rem_nz_w2, x_word));
    let eq_x_inv = b.ef_fma(x_word, w3, neg_om_w2);
    c.push(b.ef_mul(fd_rem_nz, eq_x_inv));

    let om_w2_p32 = b.ef_mul(om_w2, k.pow2_32);
    let neg_om_w2_p32 = b.ef_neg(om_w2_p32);
    let two_rw_m = b.ef_fma(r_word, k.f2, neg_om_w2_p32);
    let v2_m_rw = b.ef_sub(v2, r_word);
    let div_sign_eq = b.ef_fma(v3, two_rw_m, v2_m_rw);
    let two_xw_m = b.ef_fma(x_word, k.f2, neg_om_w2_p32);
    let v2_m_xw = b.ef_sub(v2, x_word);
    let rem_sign_eq = b.ef_fma(w0, two_xw_m, v2_m_xw);
    c.push(b.ef_mul(fd_div_nz, div_sign_eq));
    let fd00_v0 = b.ef_mul(fd00, v0);
    let v2_m_max = b.ef_sub(v2, k.u32_max);
    c.push(b.ef_mul(fd00_v0, v2_m_max));
    c.push(b.ef_mul(fd_rem_nz, rem_sign_eq));
    let fd10_v0 = b.ef_mul(fd10, v0);
    let v2_m_aw = b.ef_sub(v2, a_word);
    c.push(b.ef_mul(fd10_v0, v2_m_aw));
    let fd_s_rd = b.ef_mul(fd_s, rd_nz);
    let nrd_m_v2 = b.ef_sub(new_rd, v2);
    c.push(b.ef_mul(fd_s_rd, nrd_m_v2));

    // 8. Class 6: f_mem
    let fmem = b.ef_mul(ie, f_mem);
    let bc_v3 = c_bool_chk(b, v3);
    c.push(b.ef_mul(fmem, bc_v3));
    c.push(b.ef_mul(fmem, bc_w0));
    c.push(b.ef_mul(fmem, bc_w1));
    c.push(b.ef_mul(fmem, bc_w2));
    let eq_eff_addr = b.ef_sub(xw_p_v3p32, rs1_p_imm);
    c.push(b.ef_mul(fmem, eq_eff_addr));
    let byte_off = b.ef_fma(w1, k.f2, w0);
    let u0_4 = b.ef_mul(u0, k.f4);
    let eq_u1 = b.ef_sub(u1, u0_4);
    c.push(b.ef_mul(fmem, eq_u1));
    let bo_p_u1 = b.ef_add(byte_off, u1);
    let eq_x0_bo = b.ef_sub(col[C_X0], bo_p_u1);
    c.push(b.ef_mul(fmem, eq_x0_bo));
    let v0_p_bo = b.ef_add(v0, byte_off);
    let eq_v0_bo = b.ef_sub(v0_p_bo, x_word);
    c.push(b.ef_mul(fmem, eq_v0_bo));
    let neg_f128 = b.ef_neg(k.f128);
    let neg_f2 = b.ef_neg(k.f2);
    let u3_m_128w2 = b.ef_fma(w2, neg_f128, u3);
    let eq_u2 = b.ef_fma(u3_m_128w2, neg_f2, u2);
    c.push(b.ef_mul(fmem, eq_u2));

    let is_store = b.ef_sub(one, use_imm);
    let fmem_ns2 = b.ef_mul(fmem, ns2);
    let fm_lb = b.ef_mul(fmem_ns2, sub00);
    let fm_lh = b.ef_mul(fmem_ns2, sub01);
    let fm_lw = b.ef_mul(fmem_ns2, sub10);
    let fm_lbu = b.ef_mul(fmem_ns2, sub11);
    let fmem_ui = b.ef_mul(fmem, use_imm);
    let fm_lhu = b.ef_mul(fmem_ui, s2);
    let fmem_st = b.ef_mul(fmem, is_store);
    let fm_sb = b.ef_mul(fmem_st, ns1);
    let fm_sh = b.ef_mul(fmem_st, ns0);
    let fm_sw = b.ef_mul(fmem_st, sub11);

    let fm_lw_sw = b.ef_add(fm_lw, fm_sw);
    c.push(b.ef_mul(fm_lw_sw, w0));
    c.push(b.ef_mul(fm_lw_sw, w1));
    let fm_lh_lhu = b.ef_add(fm_lh, fm_lhu);
    let fm_lh_all = b.ef_add(fm_lh_lhu, fm_sh);
    c.push(b.ef_mul(fm_lh_all, w0));
    let rw_m_aw = b.ef_sub(r_word, a_word);
    c.push(b.ef_mul(fmem_ui, rw_m_aw));

    let nw0 = b.ef_sub(one, w0);
    let nw1 = b.ef_sub(one, w1);
    let sel_b0 = b.ef_mul(nw0, nw1);
    let sel_b1 = b.ef_mul(w0, nw1);
    let sel_b2 = b.ef_mul(nw0, w1);
    let sel_b3 = b.ef_mul(w0, w1);
    let m0 = col[C_A0]; let m1 = col[C_A0 + 1]; let m2 = col[C_A0 + 2]; let m3 = col[C_A0 + 3];
    let bs0 = b.ef_mul(sel_b0, m0);
    let bs1 = b.ef_fma(sel_b1, m1, bs0);
    let bs2 = b.ef_fma(sel_b2, m2, bs1);
    let byte_sel = b.ef_fma(sel_b3, m3, bs2);
    let half_lo = b.ef_fma(m1, k.f256, m0);
    let half_hi = b.ef_fma(m3, k.f256, m2);
    let h_diff = b.ef_sub(half_hi, half_lo);
    let half_sel = b.ef_fma(w1, h_diff, half_lo);
    let m3_m_m1 = b.ef_sub(m3, m1);
    let half_msb = b.ef_fma(w1, m3_m_m1, m1);

    let w3_m_bs = b.ef_sub(w3, byte_sel);
    c.push(b.ef_mul(fmem, w3_m_bs));

    let u3_m_w3 = b.ef_sub(u3, w3);
    c.push(b.ef_mul(fm_lb, u3_m_w3));
    let lb_val = b.ef_fma(w2, k.u32_mask_hi24, w3);
    let fm_lb_rd = b.ef_mul(fm_lb, rd_nz);
    let nrd_m_lb = b.ef_sub(new_rd, lb_val);
    c.push(b.ef_mul(fm_lb_rd, nrd_m_lb));
    let fm_lbu_rd = b.ef_mul(fm_lbu, rd_nz);
    let nrd_m_w3 = b.ef_sub(new_rd, w3);
    c.push(b.ef_mul(fm_lbu_rd, nrd_m_w3));
    let u3_m_hmsb = b.ef_sub(u3, half_msb);
    c.push(b.ef_mul(fm_lh, u3_m_hmsb));
    let lh_lo = b.ef_fma(u3, k.f256, w3);
    let lh_val = b.ef_fma(w2, k.u32_mask_hi16, lh_lo);
    let fm_lh_rd = b.ef_mul(fm_lh, rd_nz);
    let nrd_m_lh = b.ef_sub(new_rd, lh_val);
    c.push(b.ef_mul(fm_lh_rd, nrd_m_lh));
    let fm_lhu_rd = b.ef_mul(fm_lhu, rd_nz);
    let nrd_m_hsel = b.ef_sub(new_rd, half_sel);
    c.push(b.ef_mul(fm_lhu_rd, nrd_m_hsel));
    let fm_lw_rd = b.ef_mul(fm_lw, rd_nz);
    let nrd_m_aw = b.ef_sub(new_rd, a_word);
    c.push(b.ef_mul(fm_lw_rd, nrd_m_aw));

    let sb0 = col[C_B0]; let sb1 = col[C_B0 + 1];
    let rw_m_bw = b.ef_sub(r_word, b_word);
    c.push(b.ef_mul(fm_sw, rw_m_bw));
    let sels = [sel_b0, sel_b1, sel_b2, sel_b3];
    let ms = [m0, m1, m2, m3];
    for i in 0..4 {
        let diff = b.ef_sub(sb0, ms[i]);
        let upd = b.ef_fma(sels[i], diff, ms[i]);
        let r_m_u = b.ef_sub(col[C_R0 + i], upd);
        c.push(b.ef_mul(fm_sb, r_m_u));
    }
    let sh_pairs = [(0, nw1, sb0), (1, nw1, sb1), (2, w1, sb0), (3, w1, sb1)];
    for (i, sel, sbi) in sh_pairs {
        let diff = b.ef_sub(sbi, ms[i]);
        let upd = b.ef_fma(sel, diff, ms[i]);
        let r_m_u = b.ef_sub(col[C_R0 + i], upd);
        c.push(b.ef_mul(fm_sh, r_m_u));
    }

    // 9. Class 7: f_sys
    let fsys = b.ef_mul(ie, f_sys);
    let fec = b.ef_mul(fsys, ns0);
    let ffence = b.ef_mul(fsys, s0);
    let bc_u0 = c_bool_chk(b, u0);
    let bc_u1 = c_bool_chk(b, u1);
    c.push(b.ef_mul(fsys, bc_u0));
    c.push(b.ef_mul(fsys, bc_u1));
    let ns0_u0 = b.ef_mul(ns0, u0);
    let u2_exp = b.ef_mul(ns0_u0, om_u1);
    let u3_exp = b.ef_mul(ns0_u0, u1);
    let u2_m = b.ef_sub(u2, u2_exp);
    let u3_m = b.ef_sub(u3, u3_exp);
    c.push(b.ef_mul(fsys, u2_m));
    c.push(b.ef_mul(fsys, u3_m));
    c.push(b.ef_mul(ffence, u0));
    c.push(b.ef_mul(ffence, u1));
    c.push(b.ef_mul(ffence, new_rd));
    let a7_exp = b.ef_fma(u1, k.f2, u0);
    let rs1_m_a7 = b.ef_sub(rs1_val, a7_exp);
    c.push(b.ef_mul(fec, rs1_m_a7));
    let ec_halt = b.ef_mul(fec, om_u01);
    let ord_m_ec = b.ef_sub(old_rd, exit_code);
    c.push(b.ef_mul(ec_halt, ord_m_ec));
    let nrd_m_ord = b.ef_sub(new_rd, old_rd);
    c.push(b.ef_mul(ec_halt, nrd_m_ord));
    let fec_u3 = b.ef_mul(fec, u3);
    c.push(b.ef_mul(fec_u3, nrd_m_ord));
    let om_u0_u1 = b.ef_mul(om_u0, u1);
    let ec_wit = b.ef_mul(fec, om_u0_u1);
    c.push(b.ef_mul(ec_wit, nrd_m_rw));

    // 10. RAM Init/Final Slot Constraints
    let ram_active = col[C_RAM_ACTIVE];
    let ram_addr = col[C_RAM_ADDR];
    let om_ra = b.ef_sub(one, ram_active);
    c.push(b.ef_mul(pr.is_elf_init, om_ra));
    let ra_m_ea = b.ef_sub(ram_addr, pr.elf_init_addr);
    c.push(b.ef_mul(pr.is_elf_init, ra_m_ea));
    let bc_ra = c_bool_chk(b, ram_active);
    c.push(b.ef_mul(pr.is_extra_ram, bc_ra));
    let irs_nra = b.ef_mul(pr.is_ram_step, next_ram_active);
    c.push(b.ef_mul(irs_nra, om_ra));

    // Horner batch with `alpha_air`
    c_eval_poly_horner(b, &c, alpha_air)
}

fn c_eval_rv32im_leaf_combined(
    b: &mut L1PlonkBuilder,
    rc: &CircuitRowCoords,
    col: &[Wire3; N_COLS],
    next: &[Wire3; N_NEXT],
    pr: &CircuitPubRow,
    gp: &[Wire3; 7],
    beta: Wire3,
    r_group: &[Wire3; LOG_GROUPS],
    lambda_lu: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    let ie = rc.is_exec;
    let halted = col[C_HALTED];
    let om_halted = b.ef_sub(one, halted);
    let act = b.ef_mul(ie, om_halted);
    let neg_act = b.ef_neg(act);

    let f_arith = col[C_F_ARITH];
    let f_ctrl = col[C_F_CTRL];
    let f_bit = col[C_F_BIT];
    let f_shift = col[C_F_SHIFT];
    let f_mul = col[C_F_MUL];
    let f_div = col[C_F_DIV];
    let f_mem = col[C_F_MEM];
    let mut sum_f7 = b.ef_add(f_arith, f_ctrl);
    sum_f7 = b.ef_add(sum_f7, f_bit);
    sum_f7 = b.ef_add(sum_f7, f_shift);
    sum_f7 = b.ef_add(sum_f7, f_mul);
    sum_f7 = b.ef_add(sum_f7, f_div);
    sum_f7 = b.ef_add(sum_f7, f_mem);
    let f_sys = b.ef_sub(om_halted, sum_f7);

    let mut ctl = b.ef_fma(f_ctrl, k.f2, f_arith);
    ctl = b.ef_fma(f_bit, k.f4, ctl);
    ctl = b.ef_fma(f_shift, k.f8, ctl);
    ctl = b.ef_fma(f_mul, k.f16, ctl);
    ctl = b.ef_fma(f_div, k.f32, ctl);
    ctl = b.ef_fma(f_mem, k.f64, ctl);
    ctl = b.ef_fma(f_sys, k.f128, ctl);
    ctl = b.ef_fma(col[C_S0], k.f256, ctl);
    ctl = b.ef_fma(col[C_S1], k.f512, ctl);
    ctl = b.ef_fma(col[C_S2], k.f1024, ctl);
    ctl = b.ef_fma(col[C_USE_IMM], k.f2048, ctl);
    ctl = b.ef_fma(col[C_RD_NZ], k.f4096, ctl);

    let clk = b.ef_add(rc.row_val, one);
    let ts0 = b.ef_mul(clk, k.f4);
    let ts1 = b.ef_add(ts0, one);
    let ts2 = b.ef_add(ts0, k.f2);
    let ts3 = b.ef_add(ts0, k.f3);

    let a_word = c_recon4(b, &col[C_A0..C_A0 + 4], k);
    let b_word = c_recon4(b, &col[C_B0..C_B0 + 4], k);
    let r_word = c_recon4(b, &col[C_R0..C_R0 + 4], k);
    let om_ui = b.ef_sub(one, col[C_USE_IMM]);
    let rs2_val_eff = b.ef_mul(om_ui, b_word);

    let neg_f256 = b.ef_neg(k.f256);
    let mk_dt = |b: &mut L1PlonkBuilder, ts: Wire3, prev_ts: Wire3, hi: Wire3| -> Wire3 {
        let d1 = b.ef_sub(ts, prev_ts);
        let d2 = b.ef_sub(d1, one);
        b.ef_fma(hi, neg_f256, d2)
    };
    let dt1_lo = mk_dt(b, ts0, col[C_TS1], col[C_DT1_HI]);
    let dt2_lo = mk_dt(b, ts1, col[C_TS2], col[C_DT2_HI]);
    let dtd_lo = mk_dt(b, ts2, col[C_TSD], col[C_DTD_HI]);
    let dtm_lo = mk_dt(b, ts3, col[C_V0 + 1], col[C_V0 + 2]);

    let ram_addr_diff = b.ef_sub(next[3], col[C_RAM_ADDR]);
    let ram_step_q = b.ef_mul(ram_addr_diff, k.inv4);
    let ram_step_m1 = b.ef_sub(ram_step_q, one);
    let ram_step_lo = b.ef_fma(col[C_RAM_STEP_HI], neg_f256, ram_step_m1);
    let rsn_pos = b.ef_mul(pr.is_ram_step, next[2]);
    let ram_step_num = b.ef_neg(rsn_pos);

    let act_mem = b.ef_mul(ie, f_mem);
    let neg_act_mem = b.ef_neg(act_mem);
    let act_bit = b.ef_mul(ie, f_bit);
    let nb = b.ef_neg(act_bit);
    let act_sh = b.ef_mul(ie, f_shift);
    let neg_act_shift = b.ef_neg(act_sh);
    let sum_u1 = b.ef_add(f_shift, f_mul);
    let sum_u2 = b.ef_add(f_div, f_mem);
    let sum_u = b.ef_add(sum_u1, sum_u2);
    let act_u_pos = b.ef_mul(ie, sum_u);
    let act_u = b.ef_neg(act_u_pos);
    let sum_b1 = b.ef_add(f_arith, f_ctrl);
    let sum_b2 = b.ef_add(f_mul, f_div);
    let sum_b_msb = b.ef_add(sum_b1, sum_b2);
    let sum_a_msb = b.ef_add(sum_b_msb, f_shift);
    let act_a_pos = b.ef_mul(ie, sum_a_msb);
    let act_a_msb = b.ef_neg(act_a_pos);
    let act_b_pos = b.ef_mul(ie, sum_b_msb);
    let act_b_msb = b.ef_neg(act_b_pos);

    let beta_m_u8 = b.ef_sub(beta, k.tag_u8);
    let neg_g1 = b.ef_neg(gp[1]);
    let d_u8 = |b: &mut L1PlonkBuilder, v: Wire3| -> Wire3 { b.ef_fma(v, neg_g1, beta_m_u8) };

    let d_fp3 = |b: &mut L1PlonkBuilder, tag: Wire3, x: Wire3, y: Wire3| -> Wire3 {
        let t = b.ef_fma(gp[1], x, tag);
        let fp = b.ef_fma(gp[2], y, t);
        b.ef_sub(beta, fp)
    };
    let d_fp4 = |b: &mut L1PlonkBuilder, tag: Wire3, x: Wire3, y: Wire3, z: Wire3| -> Wire3 {
        let t = b.ef_fma(gp[1], x, tag);
        let t2 = b.ef_fma(gp[2], y, t);
        let fp = b.ef_fma(gp[3], z, t2);
        b.ef_sub(beta, fp)
    };

    let mut ps = [b.zero; N_GROUPS];
    let mut qs = [b.zero; N_GROUPS];

    // G0
    let mut rom_q_fp = b.ef_fma(gp[1], col[C_PC], k.tag_rom);
    rom_q_fp = b.ef_fma(gp[2], ctl, rom_q_fp);
    rom_q_fp = b.ef_fma(gp[3], col[C_RD], rom_q_fp);
    rom_q_fp = b.ef_fma(gp[4], col[C_RS1], rom_q_fp);
    rom_q_fp = b.ef_fma(gp[5], col[C_RS2], rom_q_fp);
    rom_q_fp = b.ef_fma(gp[6], col[C_IMM], rom_q_fp);
    let d_g0_0 = b.ef_sub(beta, rom_q_fp);
    let d_g0_1 = b.ef_sub(beta, pr.rom_fp);
    let d_g0_2 = d_fp4(b, k.tag_reg, col[C_RS1], col[C_RS1_VAL], col[C_TS1]);
    let d_g0_3 = d_fp4(b, k.tag_reg, col[C_RS1], col[C_RS1_VAL], ts0);
    let n_g0_1 = b.ef_mul(pr.rom_active, col[C_M_ROM]);
    (ps[0], qs[0]) = c_combine4(b, [neg_act, n_g0_1, neg_act, act], [d_g0_0, d_g0_1, d_g0_2, d_g0_3]);

    // G1
    let d_g1_0 = d_fp4(b, k.tag_reg, col[C_RS2], rs2_val_eff, col[C_TS2]);
    let d_g1_1 = d_fp4(b, k.tag_reg, col[C_RD], col[C_OLD_RD], col[C_TSD]);
    let d_g1_2 = d_fp4(b, k.tag_reg, col[C_RD], col[C_NEW_RD], ts2);
    let d_g1_3 = d_fp4(b, k.tag_ram, col[C_V0], a_word, col[C_V0 + 1]);
    (ps[1], qs[1]) = c_combine4(b, [neg_act, neg_act, act, neg_act_mem], [d_g1_0, d_g1_1, d_g1_2, d_g1_3]);

    // G2
    let d_g2_0 = d_fp4(b, k.tag_reg, col[C_RS2], rs2_val_eff, ts1);
    let d_g2_1 = d_fp4(b, k.tag_ram, col[C_V0], r_word, ts3);
    let fp_g2_2 = b.ef_fma(gp[1], rc.row_val, k.tag_reg);
    let d_g2_2 = b.ef_sub(beta, fp_g2_2);
    let d_g2_3 = d_fp4(b, k.tag_reg, rc.row_val, col[C_FIN_VAL], col[C_FIN_TS]);
    let neg_lo32 = b.ef_neg(rc.is_lo32);
    (ps[2], qs[2]) = c_combine4(b, [act, act_mem, rc.is_lo32, neg_lo32], [d_g2_0, d_g2_1, d_g2_2, d_g2_3]);

    // G3
    let ram_slot_num = b.ef_mul(rc.is_ge32_exec, col[C_RAM_ACTIVE]);
    let neg_ram_slot = b.ef_neg(ram_slot_num);
    let d_g3_0 = d_fp3(b, k.tag_ram, col[C_RAM_ADDR], pr.ram_init_val);
    let d_g3_1 = d_fp4(b, k.tag_ram, col[C_RAM_ADDR], col[C_FIN_VAL], col[C_FIN_TS]);
    let d_g3_2 = d_fp4(b, k.tag_blind, col[C_A0], col[C_A0 + 1], col[C_A0 + 2]);
    let d_g3_3 = d_fp3(b, k.tag_shamt, col[C_B0], col[C_V0]);
    (ps[3], qs[3]) = c_combine4(
        b,
        [ram_slot_num, neg_ram_slot, rc.is_blind_gkr, neg_act_shift],
        [d_g3_0, d_g3_1, d_g3_2, d_g3_3],
    );

    // G4
    let ie_fsys = b.ef_mul(ie, f_sys);
    let ec_read_pub = b.ef_mul(ie_fsys, col[C_U0 + 2]);
    let ec_write_out = b.ef_mul(ie_fsys, col[C_U0 + 3]);
    let n_g4_0 = b.ef_neg(ec_read_pub);
    let n_g4_1 = b.ef_mul(pr.pub_in_active, col[C_RAM_ACTIVE]);
    let n_g4_3 = b.ef_neg(pr.pub_out_active);
    let d_g4_0 = d_fp3(b, k.tag_pub_in, col[C_OLD_RD], col[C_NEW_RD]);
    let d_g4_1 = b.ef_sub(beta, pr.pub_in_fp);
    let d_g4_2 = d_fp3(b, k.tag_pub_out, col[C_OLD_RD], b_word);
    let d_g4_3 = b.ef_sub(beta, pr.pub_out_fp);
    (ps[4], qs[4]) = c_combine4(b, [n_g4_0, n_g4_1, ec_write_out, n_g4_3], [d_g4_0, d_g4_1, d_g4_2, d_g4_3]);

    // G5
    let n_g5_0 = b.ef_mul(rc.is_lo256, col[C_M_U8]);
    let n_g5_1 = b.ef_mul(rc.is_lo256, col[C_M_XOR4]);
    let n_g5_2 = b.ef_mul(rc.is_lo256, col[C_M_SHAMT]);
    let d_g5_0 = d_u8(b, rc.row_val);
    let d_g5_1 = d_fp4(b, k.tag_xor4, rc.a4_val, rc.b4_val, rc.xor4_val);
    let d_g5_2 = d_fp3(b, k.tag_shamt, rc.row_val, rc.pow2_sh_val);
    let d_g5_3 = d_u8(b, dt1_lo);
    (ps[5], qs[5]) = c_combine4(b, [n_g5_0, n_g5_1, n_g5_2, neg_act], [d_g5_0, d_g5_1, d_g5_2, d_g5_3]);

    // G6 & G7
    let d6 = [d_u8(b, col[C_DT1_HI]), d_u8(b, dt2_lo), d_u8(b, col[C_DT2_HI]), d_u8(b, dtd_lo)];
    (ps[6], qs[6]) = c_combine4(b, [neg_act; 4], d6);
    let d7 = [d_u8(b, col[C_DTD_HI]), d_u8(b, dtm_lo), d_u8(b, col[C_V0 + 2]), d_u8(b, ram_step_lo)];
    (ps[7], qs[7]) = c_combine4(b, [neg_act, neg_act_mem, neg_act_mem, ram_step_num], d7);

    // G8..G11: a0..a3, b0..b3, r0..r3, x0..x3 in T_U8
    for (g_idx, base) in [(8, C_A0), (9, C_B0), (10, C_R0), (11, C_X0)] {
        let ds = [
            d_u8(b, col[base]),
            d_u8(b, col[base + 1]),
            d_u8(b, col[base + 2]),
            d_u8(b, col[base + 3]),
        ];
        (ps[g_idx], qs[g_idx]) = c_combine4(b, [neg_act; 4], ds);
    }

    // G12: T_XOR4 low nibbles
    let d12: [Wire3; 4] = std::array::from_fn(|i| {
        d_fp4(b, k.tag_xor4, col[C_U0 + i], col[C_V0 + i], col[C_W0 + i])
    });
    (ps[12], qs[12]) = c_combine4(b, [nb; 4], d12);

    // G13: T_XOR4 high nibbles
    let d13: [Wire3; 4] = std::array::from_fn(|i| {
        let da = b.ef_sub(col[C_A0 + i], col[C_U0 + i]);
        let db = b.ef_sub(col[C_B0 + i], col[C_V0 + i]);
        let dx = b.ef_sub(col[C_X0 + i], col[C_W0 + i]);
        let ha = b.ef_mul(da, k.inv16);
        let hb = b.ef_mul(db, k.inv16);
        let hx = b.ef_mul(dx, k.inv16);
        d_fp4(b, k.tag_xor4, ha, hb, hx)
    });
    (ps[13], qs[13]) = c_combine4(b, [nb; 4], d13);

    // G14: u0..u3 in T_U8
    let d14: [Wire3; 4] = std::array::from_fn(|i| d_u8(b, col[C_U0 + i]));
    (ps[14], qs[14]) = c_combine4(b, [act_u; 4], d14);

    // G15
    let neg_128 = b.ef_neg(k.f128);
    let a_lo7 = b.ef_fma(col[C_W0], neg_128, col[C_A0 + 3]);
    let b_lo7 = b.ef_fma(col[C_W0 + 1], neg_128, col[C_B0 + 3]);
    let a_lo7_x2 = b.ef_mul(a_lo7, k.f2);
    let b_lo7_x2 = b.ef_mul(b_lo7, k.f2);
    let d15 = [
        d_u8(b, col[C_RAM_STEP_HI]),
        d_u8(b, a_lo7_x2),
        d_u8(b, b_lo7_x2),
        d_fp4(b, k.tag_blind, col[C_B0], col[C_B0 + 1], col[C_B0 + 2]),
    ];
    let neg_blind = b.ef_neg(rc.is_blind_gkr);
    (ps[15], qs[15]) = c_combine4(b, [ram_step_num, act_a_msb, act_b_msb, neg_blind], d15);

    let eq_g = c_build_eq_table(b, r_group, N_GROUPS);
    let mut acc = b.zero;
    for g in 0..N_GROUPS {
        let comb = b.ef_fma(lambda_lu, qs[g], ps[g]);
        acc = b.ef_fma(eq_g[g], comb, acc);
    }
    acc
}

// ========================================================================= WHIR `MODE_BF` Leaf Fold & Merkle3 Path

/// Fold a `2^k` leaf (`k = 6` or `k = 4`) using `MODE_BF` (`p[4] = rot`, ZERO extra `ay * rot` muls!).
/// Factors `1/2^k` out of all `k` stages into ONE final scale (`inv64` or `inv16`).
fn c_fold_leaf_bf(
    b: &mut L1PlonkBuilder,
    leaf: &[Wire3],
    y_base_inv: Wire3,
    alphas: &[Wire3],
    k: &Consts,
) -> Wire3 {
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
                6 => &k.bf_rots_p5,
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
    let scale = if k_fold == 6 { k.inv64 } else { k.inv16 };
    b.ef_mul(cur[0], scale)
}

/// Verify a `depth`-level 3-ary `DM-GL16` Merkle path using fused `dm_io_hi_merkle3` + `dm_add` (`0` extra mux or squeeze rows!),
/// assert final root == `root_exp`, and simultaneously compute `(idx_wire, y_base_inv_wire)`!
fn c_verify_merkle3_path(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3, // `[ld0, ld1, ld2]`
    leaf_digest_b: Wire3, // `[ld3, ld4, _]`
    root_a: Wire3,        // `[rt0, rt1, rt2]`
    root_b: Wire3,        // `[rt3, rt4, 0]`
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let depth = sibs.len();
    let mut cur_a = leaf_digest_a;
    let mut cur_b = leaf_digest_b;

    let mut cur_val: Digest5 = {
        let va = b.val(cur_a);
        let vb = b.val(cur_b);
        [va[0], va[1], va[2], vb[0], vb[1]]
    };

    let mut trits = Vec::with_capacity(depth);
    let mut level_children = Vec::with_capacity(depth);
    let mut tmp_idx = leaf_idx_val;
    for lvl in 0..depth {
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

    // Pre-batch `(h1_a, h0_a, h0_b, h1_b)` in `WIT4=[+2,+1,+1,+2]`:
    // `h1` (read twice: `dm_io_hi_merkle3` + `lane_fma(wm1)`) goes in slots 0, 3 (`+2`),
    // `h0` (read once: `dm_io_hi_merkle3`) goes in slots 1, 2 (`+1`) -> ZERO promotes, ZERO sink reads!
    let mut h_wires: Vec<(Wire3, Wire3)> = Vec::with_capacity(depth);
    let mut lvl = 0;
    while lvl < depth {
        let ch_a = &level_children[lvl];
        let t1_a = if trits[lvl] == 1 { F::ONE } else { F::ZERO };
        let t2_a = if trits[lvl] == 2 { F::ONE } else { F::ZERO };
        let h0_a = [ch_a[2][1], ch_a[2][2], ch_a[2][3]];
        let h1_a = [ch_a[2][4], t1_a, t2_a];
        if lvl + 1 < depth {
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
    let mut y12 = k.mask011; // `[0, 1, 1]`

    for lvl in 0..depth {
        let ch = &level_children[lvl];
        // `p0, p1` in slots 0, 3 (`+2`: `dm_io_lo` + `dm_add`), `p2, p3` in slots 1, 2 (`+1`: `dm_io_lo`) -> ZERO promotes, ZERO sink reads!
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
        // Fused 1-row Davies-Meyer squeeze + feed-forward (`cur_b` lane 2 is constrained `== 0`!)
        let (next_a, next_b) = b.dm_add(p0, p1);
        cur_a = next_a;
        cur_b = next_b;
        // `f12 = [0, 1 + t1*(w-1), 1 + t2*(w^2-1)]` (uses 2nd read of `+2` wire `h1` -> ZERO `promote()`!)
        let f12 = b.lane_fma(h1, wm1_consts[lvl], k.mask011);
        y12 = b.lane_fma(y12, f12, b.zero);
        idx_acc = b.lane_fma(f12, idx_c_consts[lvl], idx_acc);
    }

    // Assert final root matches expected `[root_a, root_b]` (`cur_b` lane 2 is already 0 from `dm_add`!)
    b.assert_eq(cur_a, root_a);
    b.assert_eq(cur_b, root_b);

    // Extract scalar `idx = idx_acc[1] + idx_acc[2] - off_sum` and `y_base_inv = y12[1] * y12[2]`
    let [_, ia1, ia2] = b.unpack3(idx_acc);
    let idx_raw = b.ef_add(ia1, ia2);
    let idx_wire = b.ef_add(idx_raw, idx_off_const);

    let [_, y1, y2] = b.unpack3(y12);
    let y_base_inv = b.ef_mul(y1, y2);
    (idx_wire, y_base_inv)
}

// ========================================================================= `eval_w0_rv32im` in Circuit

fn c_sum_eq_range(b: &mut L1PlonkBuilder, eq_slots: &[Wire3], eq_hi: &[Wire3], start: usize, end: usize) -> Wire3 {
    let mut acc = b.zero;
    let mut s = start;
    while s < end {
        if (s & 15) == 0 && s + 16 <= end {
            acc = if acc == b.zero { eq_hi[s >> 4] } else { b.ef_add(acc, eq_hi[s >> 4]) };
            s += 16;
        } else {
            acc = if acc == b.zero { eq_slots[s] } else { b.ef_add(acc, eq_slots[s]) };
            s += 1;
        }
    }
    acc
}

fn c_eval_w0_rv32im(
    b: &mut L1PlonkBuilder,
    z: &[Wire3],
    r_zc: &[Wire3],
    r_sh: &[Wire3],
    gkr_r_scs: &[Vec<Wire3>],
    gamma_col: Wire3,
    beta_sh: Wire3,
    eta: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    let m0 = 16usize;
    let log_rows = 9usize;
    let gkr_layers = 6usize;
    let z_row = &z[1..1 + log_rows];
    let z_col = &z[1 + log_rows..m0]; // 6 bits

    let mut col_w_gamma = one;
    let mut gp = gamma_col;
    for bit in 0..6 {
        let zb = z_col[bit];
        let gp_m1 = b.ef_sub(gp, one);
        let fac = b.ef_fma(zb, gp_m1, one);
        col_w_gamma = if bit == 0 { fac } else { b.ef_mul(col_w_gamma, fac) };
        if bit < 5 {
            gp = b.ef_mul(gp, gp);
        }
    }

    let bsh_m1 = b.ef_sub(beta_sh, one);
    let p0 = b.ef_fma(z_col[0], bsh_m1, one);
    let n1 = b.ef_sub(one, z_col[1]);
    let mut lo_hi4 = b.ef_sub(one, z_col[2]);
    let mut hi_hi4 = z_col[2];
    for bit in 3..6 {
        let om_z = b.ef_sub(one, z_col[bit]);
        lo_hi4 = b.ef_mul(lo_hi4, om_z);
        hi_hi4 = b.ef_mul(hi_hi4, z_col[bit]);
    }
    let bsh2 = b.ef_mul(beta_sh, beta_sh);
    let hi_term = b.ef_fma(bsh2, hi_hi4, lo_hi4);
    let n1_p0 = b.ef_mul(n1, p0);
    let col_w_beta = b.ef_mul(n1_p0, hi_term);

    let eq_r_z = c_eval_eq(b, r_zc, z_row, k.f2);
    let eq_rp_z = c_eval_eq(b, r_sh, z_row, k.f2);
    let t_wit1 = b.ef_mul(eq_r_z, col_w_gamma);
    let t_wit2 = b.ef_mul(eq_rp_z, col_w_beta);
    let wit_inner = b.ef_fma(eta, t_wit2, t_wit1);
    let om_z0 = b.ef_sub(one, z[0]);
    let wit_part = b.ef_mul(om_z0, wit_inner);

    // Unified B1 Libra mask table (`z[0] = 1`): `m0 = 16`, `LIBRA_LOG_SLOTS = 9` -> `mid_zero` = `b = 3..7`
    let mut mid_zero = b.ef_sub(one, z[3]);
    for bit in 4..7 {
        let om_zb = b.ef_sub(one, z[bit]);
        mid_zero = b.ef_mul(mid_zero, om_zb);
    }
    let om_z1 = b.ef_sub(one, z[1]);
    let om_z2 = b.ef_sub(one, z[2]);
    let l0 = b.ef_mul(om_z1, om_z2);
    let z1_omz2 = b.ef_mul(z[1], om_z2);
    let omz1_z2 = b.ef_mul(om_z1, z[2]);
    let l01 = b.ef_fma(b.ef_x, z1_omz2, l0);
    let lane_w = b.ef_fma(b.ef_x2, omz1_z2, l01);

    // Factored `eq_slots[0..278]` = `eq_hi[s >> 4] * eq_lo[s & 15]` (`342` rows vs `788`!)
    let n_libra_total = 1 + log_rows * DEG_ZC + 1 + log_rows * 2 + 6 + 5 * 36; // 278 slots!
    let eq_lo = c_build_eq_table(b, &z[7..11], 16);
    let eq_hi = c_build_eq_table(b, &z[11..16], 18);
    let mut eq_slots = Vec::with_capacity(n_libra_total);
    for s in 0..n_libra_total {
        eq_slots.push(b.ef_mul(eq_hi[s >> 4], eq_lo[s & 15]));
    }

    let mut mask_acc = b.zero;
    let mut slot = 0usize;
    let mut w_h = b.ef_mul(eta, eta);
    let mut w_v = b.ef_mul(w_h, eta);

    // Helper: accumulate one Libra block via Horner + chunked `sum_eq`!
    let mut eval_block = |b: &mut L1PlonkBuilder,
                          w_h: Wire3,
                          w_v: Wire3,
                          n_sc: Wire3,
                          h_sc: Wire3,
                          rs: &[Wire3],
                          deg: usize| {
        let c0 = b.ef_fma(w_h, n_sc, w_v);
        mask_acc = b.ef_fma(eq_slots[slot], c0, mask_acc);
        slot += 1;
        let start = slot;
        let end = start + rs.len() * deg;
        let sum_eq = c_sum_eq_range(b, &eq_slots, &eq_hi, start, end);
        let wh_half = b.ef_mul(w_h, h_sc);
        mask_acc = b.ef_fma(wh_half, sum_eq, mask_acc);
        let mut v_sum = b.zero;
        for &ri in rs {
            let mut h = eq_slots[slot + deg - 1];
            for d in (0..deg - 1).rev() {
                h = b.ef_fma(h, ri, eq_slots[slot + d]);
            }
            v_sum = b.ef_fma(h, ri, v_sum);
            slot += deg;
        }
        mask_acc = b.ef_fma(w_v, v_sum, mask_acc);
    };

    // 1. Libra ZC (`1 + 9*8 = 73` slots)
    eval_block(b, w_h, w_v, k.f512, k.f256, r_zc, DEG_ZC);

    // 2. Libra SH (`1 + 9*2 = 19` slots)
    w_h = b.ef_mul(w_v, eta);
    w_v = b.ef_mul(w_h, eta);
    eval_block(b, w_h, w_v, k.f512, k.f256, r_sh, 2);

    // 3. Libra GKR4 layers `1..=6` (`186` slots)
    for layer in 0..gkr_layers {
        w_h = b.ef_mul(w_v, eta);
        w_v = b.ef_mul(w_h, eta);
        eval_block(b, w_h, w_v, k.gkr_n_scale[layer], k.gkr_h_scale[layer], &gkr_r_scs[layer], GKR4_DEG);
    }
    debug_assert_eq!(slot, n_libra_total);

    let z0_mid = b.ef_mul(z[0], mid_zero);
    let z0_mid_l = b.ef_mul(z0_mid, lane_w);
    b.ef_fma(z0_mid_l, mask_acc, wit_part)
}

// ========================================================================= Top-Level `L0a -> L1_PLONK` Compiler

#[derive(Clone, Debug)]
pub struct L0aRowBreakdown {
    pub total_used: usize,
    pub after_consts: usize,
    pub after_pub_io: usize,
    pub after_transcript: usize,
    pub after_elf_zc: usize,
    pub after_whir_trees: usize,
    pub after_u12_checks: usize,
}

/// Compile a verified `L0a` (`RV32IM M16`) proof + public statement into an `L1_PLONK` (`32,768 × 32w + 8p`) trace!
pub fn build_l0a_plonk_trace(
    proof: &InnerRv32Proof,
    stmt: &PublicStatement,
    cfg: &InnerWhirConfig,
) -> Result<(L1PlonkTrace, L0aRowBreakdown), String> {
    let profile = cfg.profile;
    if profile != InnerProfile::L0A_M16 {
        return Err(format!("L1_PLONK L0a compiler requires L0a-M16, got {}", profile.name));
    }
    if stmt.profile != profile {
        return Err("stmt profile mismatch".into());
    }
    if proof.fold_pow_bits != cfg.fold_pow || proof.query_pow_bits != cfg.query_pow {
        return Err("proof PoW config mismatch".into());
    }
    let log_rows = profile.log_rows; // 9
    let gkr_layers = profile.gkr4_layers(); // 6
    let geoms = profile.round_geoms();

    let pub_stmt = PubStmtBytes::from_statement(stmt);
    let pub_words = pack_pub_stmt_16(&pub_stmt);

    let mut b = L1PlonkBuilder::new(pub_words);

    // ==================== PHASE 0: Pre-allocated Constants ====================
    let k = Consts::new(&mut b, cfg);
    let after_consts = b.used_rows();

    // ==================== PHASE 1: `PubStmt16` Consume + Unpack + `io_hash_gl16` ====================
    let pub_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));
    let pc_init_w = pub_w[5];

    // Unpack `exit_code` (u32 via 3 `u11`s: `11 + 11 + 10` bits, top `ec2 <= 1023`)
    let ec0 = b.witness_u11((pub_stmt.exit_code as u64) & 0x7ff);
    let ec1 = b.witness_u11(((pub_stmt.exit_code as u64) >> 11) & 0x7ff);
    let ec2 = b.witness_u11(((pub_stmt.exit_code as u64) >> 22) & 0x3ff);
    let ec2_rem = b.ef_sub(k.u10_max, ec2);
    b.range_u11_check_wire(ec2_rem);
    let ec_lo = b.ef_fma(ec1, k.pow2_11, ec0);
    let exit_code_w = b.ef_fma(ec2, k.pow2_22, ec_lo);

    // Witness `in_act[0..8]` and `out_act[0..8]` (boolean + monotonic prefix!)
    let mut in_act_f = [F::ZERO; MAX_PUB_IN];
    for i in 0..(pub_stmt.n_pub_in as usize) {
        in_act_f[i] = F::ONE;
    }
    let mut out_act_f = [F::ZERO; MAX_PUB_OUT];
    for i in 0..(pub_stmt.n_pub_out as usize) {
        out_act_f[i] = F::ONE;
    }
    let [ia_v0_r, ia_v1_r, ia_v2_r, oa_v0_r] = b.witness3_batch4([
        [in_act_f[0], in_act_f[1], in_act_f[2]],
        [in_act_f[3], in_act_f[4], in_act_f[5]],
        [in_act_f[6], in_act_f[7], F::ZERO],
        [out_act_f[0], out_act_f[1], out_act_f[2]],
    ]);
    let [oa_v1_r, oa_v2_r, _, _] = b.witness3_batch4([
        [out_act_f[3], out_act_f[4], out_act_f[5]],
        [out_act_f[6], out_act_f[7], F::ZERO],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    // Promote before `assert_bool3` (3 reads) + `unpack3` (1 read) = 4 reads!
    let ia_v0 = b.promote(ia_v0_r);
    let ia_v1 = b.promote(ia_v1_r);
    let ia_v2 = b.promote(ia_v2_r);
    let oa_v0 = b.promote(oa_v0_r);
    let oa_v1 = b.promote(oa_v1_r);
    let oa_v2 = b.promote(oa_v2_r);
    for &v in &[ia_v0, ia_v1, ia_v2, oa_v0, oa_v1, oa_v2] {
        b.assert_bool3(v);
    }
    let [ia0, ia1, ia2] = b.unpack3(ia_v0);
    let [ia3, ia4, ia5] = b.unpack3(ia_v1);
    let [ia6, ia7, _] = b.unpack3(ia_v2);
    let [oa0, oa1, oa2] = b.unpack3(oa_v0);
    let [oa3, oa4, oa5] = b.unpack3(oa_v1);
    let [oa6, oa7, _] = b.unpack3(oa_v2);
    let in_act: [Wire3; 8] = [
        b.promote(ia0), b.promote(ia1), ia2, b.promote(ia3),
        b.promote(ia4), ia5, b.promote(ia6), b.promote(ia7),
    ];
    let out_act: [Wire3; 8] = [
        b.promote(oa0), b.promote(oa1), oa2, b.promote(oa3),
        b.promote(oa4), oa5, b.promote(oa6), b.promote(oa7),
    ];
    for i in 0..7 {
        let om_i = b.ef_sub(b.one, in_act[i]);
        b.assert_ef_fma_eq(in_act[i + 1], om_i, b.zero, b.zero);
        let om_o = b.ef_sub(b.one, out_act[i]);
        b.assert_ef_fma_eq(out_act[i + 1], om_o, b.zero, b.zero);
    }
    let mut n_pub_in_w = in_act[0];
    let mut n_pub_out_w = out_act[0];
    for i in 1..8 {
        n_pub_in_w = b.ef_add(n_pub_in_w, in_act[i]);
        n_pub_out_w = b.ef_add(n_pub_out_w, out_act[i]);
    }
    let packed_6_a = b.ef_fma(n_pub_in_w, k.pow2_32, exit_code_w);
    b.assert_ef_fma_eq(n_pub_out_w, k.pow2_40, packed_6_a, pub_w[6]);

    // Witness `pub_in[0..8]` and `pub_out[0..8]` (24 F) packed 3-per-`Wire3` for `io_hash_gl16` (3 perms!)
    let mut io_elems = [F::ZERO; 25];
    io_elems[0] = DOMAIN_IO_PUB;
    for i in 0..8 {
        io_elems[1 + i] = F(pub_stmt.pub_in[i] as u64);
    }
    for i in 0..8 {
        io_elems[9 + 2 * i] = F(pub_stmt.pub_out[i].0 as u64);
        io_elems[9 + 2 * i + 1] = F(pub_stmt.pub_out[i].1 as u64);
    }
    let mut io_packed = Vec::with_capacity(9);
    let mut chunk_idx = 0;
    while chunk_idx < 3 {
        let off = chunk_idx * 11;
        let get = |pos: usize| if pos < 25 { io_elems[pos] } else { F::ZERO };
        let arr = [
            [get(off), get(off + 1), get(off + 2)],
            [get(off + 3), get(off + 4), get(off + 5)],
            [get(off + 6), get(off + 7), get(off + 8)],
            [get(off + 9), get(off + 10), F::ZERO],
        ];
        let mut ws = b.witness3_batch4(arr);
        ws[1] = b.promote(ws[1]); // slots 1, 2 have `+1` fanout; promote for 2nd read (`unpack3`)
        ws[2] = b.promote(ws[2]);
        io_packed.push(ws);
        chunk_idx += 1;
    }
    // Hash `io_elems` via `DM-GL16` (`3` perms!) and assert `S[0..5] == pub_w[7..12]` via `dm_add(0, 0)` (0 sink reads!)
    b.dm_io_hi_reset(b.zero, b.zero);
    for c_i in 0..3 {
        b.dm_io_lo(true, io_packed[c_i]);
        b.dm_permute_body();
    }
    let (io_a, io_b) = b.dm_add(b.zero, b.zero);
    b.end_sponge();
    let [is0, is1, is2] = b.unpack3(io_a);
    let [is3, is4, _] = b.unpack3(io_b);
    b.assert_eq(is0, pub_w[7]);
    b.assert_eq(is1, pub_w[8]);
    b.assert_eq(is2, pub_w[9]);
    b.assert_eq(is3, pub_w[10]);
    b.assert_eq(is4, pub_w[11]);

    // Unpack `io_packed` -> base-F wires `io_f[0..25]` (uses 2nd read of `+2` wires -> ZERO `promote()`!)
    let mut io_f = Vec::with_capacity(25);
    for c_i in 0..3 {
        for slot in 0..4 {
            let [u0, u1, u2] = b.unpack3(io_packed[c_i][slot]);
            let take = if slot < 3 { 3 } else { 2 };
            let arr = [u0, u1, u2];
            for j in 0..take {
                if io_f.len() < 25 {
                    io_f.push(b.promote(arr[j]));
                }
            }
        }
    }
    b.assert_eq(io_f[0], k.dom_io_pub);
    let pub_in_w: [Wire3; 8] = std::array::from_fn(|i| io_f[1 + i]);
    let pub_out_w: [(Wire3, Wire3); 8] = std::array::from_fn(|i| (io_f[9 + 2 * i], io_f[9 + 2 * i + 1]));
    for i in 0..8 {
        let om_in = b.ef_sub(b.one, in_act[i]);
        b.assert_ef_fma_eq(om_in, pub_in_w[i], b.zero, b.zero);
        let om_out = b.ef_sub(b.one, out_act[i]);
        b.assert_ef_fma_eq(om_out, pub_out_w[i].0, b.zero, b.zero);
        b.assert_ef_fma_eq(om_out, pub_out_w[i].1, b.zero, b.zero);
    }
    let after_pub_io = b.used_rows();

    // ==================== PHASE 2: Full `Gl16Transcript` Replay (Sponge Locked!) ====================
    let mut tr = CircuitGl16Transcript::init(&mut b, &k);
    tr.absorb_fs(&mut b, &k.header_elems);

    // Absorb `pub_stmt.to_transcript_elems()` (37 F)
    tr.absorb_fs(&mut b, &pub_w[0..5]);
    tr.absorb_fs(&mut b, &[pc_init_w, exit_code_w, n_pub_in_w, n_pub_out_w]);
    tr.absorb_fs(&mut b, &pub_in_w);
    for i in 0..8 {
        tr.absorb_fs(&mut b, &[pub_out_w[i].0, pub_out_w[i].1]);
    }
    tr.absorb_fs(&mut b, &pub_w[12..16]);

    // Witness & absorb `rt0_in` (5 F packed in 2 `Wire3`s: `rt0_a`, `rt0_b`)
    let [rt0_a_raw, rt0_b_raw, _, _] = b.witness3_batch4([
        [proof.rt0_in[0], proof.rt0_in[1], proof.rt0_in[2]],
        [proof.rt0_in[3], proof.rt0_in[4], F::ZERO],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let rt0_a = b.promote(rt0_a_raw);
    let [rt0_3, rt0_4, _] = b.unpack3(rt0_b_raw);
    let rt0_3p = b.promote(rt0_3);
    let rt0_4p = b.promote(rt0_4);
    let rt0_b = b.pack3(rt0_3p, rt0_4p, b.zero); // guarantees lane 2 == 0!
    tr.absorb_ef(&mut b, rt0_a);
    tr.absorb_fs(&mut b, &[rt0_3p, rt0_4p]);

    // 1. Verify Libra-Masked 6-Layer `4-ary GKR-LogUp`
    let gamma_lu = tr.squeeze_ef(&mut b, true);
    let beta_lu = tr.squeeze_ef(&mut b, true);

    let gkr_root_ws = witness_efs_promoted(
        &mut b,
        &[proof.gkr4.pl0, proof.gkr4.ql0, proof.gkr4.pr0, proof.gkr4.qr0, proof.gkr4.inv_den0],
    );
    let (pl0, ql0, pr0, qr0, inv_den0) = (
        gkr_root_ws[0],
        gkr_root_ws[1],
        gkr_root_ws[2],
        gkr_root_ws[3],
        gkr_root_ws[4],
    );
    let pl0_qr0 = b.ef_mul(pl0, qr0);
    b.assert_ef_fma_eq(pr0, ql0, pl0_qr0, b.zero);
    let den0 = b.ef_mul(ql0, qr0);
    b.assert_ef_fma_eq(den0, inv_den0, b.zero, b.one);

    tr.absorb_efs(&mut b, &[pl0, ql0, pr0, qr0]);
    let s0_0 = tr.squeeze_ef(&mut b, true);
    let mut gkr_lambda = tr.squeeze_ef(&mut b, true);

    let mut r_cur = vec![s0_0];
    let pr_m_pl = b.ef_sub(pr0, pl0);
    let qr_m_ql = b.ef_sub(qr0, ql0);
    let mut p_cur = b.ef_fma(s0_0, pr_m_pl, pl0);
    let mut q_cur = b.ef_fma(s0_0, qr_m_ql, ql0);
    let mut gkr_claim = b.ef_fma(gkr_lambda, q_cur, p_cur);

    let mut gkr_h_masks = Vec::with_capacity(gkr_layers);
    let mut gkr_v_masks = Vec::with_capacity(gkr_layers);
    let mut gkr_r_scs: Vec<Vec<Wire3>> = Vec::with_capacity(gkr_layers);

    for layer_idx in 0..gkr_layers {
        let lp = &proof.gkr4.layers[layer_idx];
        let n_vars = 2 * (layer_idx + 1) - 1;

        let h_m_raw = b.witness_ef(lp.h_mask.ok_or("missing GKR h_mask")?);
        let h_m = b.promote(h_m_raw);
        gkr_h_masks.push(h_m);
        tr.absorb_ef(&mut b, h_m);
        let rho_k = tr.squeeze_ef(&mut b, true);
        gkr_claim = b.ef_fma(rho_k, h_m, gkr_claim);

        let mut r_sc = Vec::with_capacity(n_vars);
        let mut flat_sc: Vec<EF> = Vec::with_capacity(n_vars * GKR4_DEG);
        for round in 0..n_vars {
            flat_sc.extend_from_slice(&lp.sc_polys[round]);
        }
        let sc_all = witness_efs_batch_fan2(&mut b, &flat_sc);
        for round in 0..n_vars {
            let send_ws = &sc_all[round * GKR4_DEG..(round + 1) * GKR4_DEG];
            tr.absorb_efs(&mut b, send_ws);
            let ri = tr.squeeze_ef(&mut b, true);
            r_sc.push(ri);
            gkr_claim = c_sc_step(&mut b, gkr_claim, send_ws, ri, k.neg2);
        }

        let ch = witness_efs_promoted(&mut b, &lp.children);
        let v_m_raw = b.witness_ef(lp.v_mask.ok_or("missing GKR v_mask")?);
        let v_m = b.promote(v_m_raw);
        gkr_v_masks.push(v_m);

        let (p_out, q_out) = c_combine4(
            &mut b,
            [ch[0], ch[2], ch[4], ch[6]],
            [ch[1], ch[3], ch[5], ch[7]],
        );
        let eq_v = c_eval_eq(&mut b, &r_cur, &r_sc, k.f2);
        let comb_pq = b.ef_fma(gkr_lambda, q_out, p_out);
        let expected_part = b.ef_mul(eq_v, comb_pq);
        b.assert_ef_fma_eq(rho_k, v_m, expected_part, gkr_claim);

        tr.absorb_efs(&mut b, &ch);
        tr.absorb_ef(&mut b, v_m);
        let s0 = tr.squeeze_ef(&mut b, true);
        let s1 = tr.squeeze_ef(&mut b, true);

        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        gkr_r_scs.push(r_sc);

        let om0 = b.ef_sub(b.one, s0);
        let om1 = b.ef_sub(b.one, s1);
        let w00 = b.ef_mul(om0, om1);
        let w10 = b.ef_mul(s0, om1);
        let w01 = b.ef_mul(om0, s1);
        let w11 = b.ef_mul(s0, s1);

        let p0 = b.ef_mul(w00, ch[0]);
        let p1 = b.ef_fma(w10, ch[2], p0);
        let p2 = b.ef_fma(w01, ch[4], p1);
        p_cur = b.ef_fma(w11, ch[6], p2);

        let q0 = b.ef_mul(w00, ch[1]);
        let q1 = b.ef_fma(w10, ch[3], q0);
        let q2 = b.ef_fma(w01, ch[5], q1);
        q_cur = b.ef_fma(w11, ch[7], q2);

        if layer_idx + 1 < gkr_layers {
            gkr_lambda = tr.squeeze_ef(&mut b, true);
            gkr_claim = b.ef_fma(gkr_lambda, q_cur, p_cur);
        }
    }
    let r_row_lu: Vec<Wire3> = r_cur[0..log_rows].to_vec();
    let r_group: [Wire3; LOG_GROUPS] = r_cur[log_rows..log_rows + LOG_GROUPS].try_into().unwrap();
    let p_leaf_gkr = p_cur;
    let q_leaf_gkr = q_cur;

    // 2. Batched Deg-8 Outer Zerocheck (transcript + SC replay; terminal AIR check deferred to Phase 3!)
    let h_zc_raw = b.witness_ef(proof.h_zc);
    let h_zc = b.promote(h_zc_raw);
    tr.absorb_ef(&mut b, h_zc);
    let alpha_air = tr.squeeze_ef(&mut b, true);
    let mut tau = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau.push(tr.squeeze_ef(&mut b, true));
    }
    let lambda_lu = tr.squeeze_ef(&mut b, true);
    let kappa = tr.squeeze_ef(&mut b, true);
    let rho_zc = tr.squeeze_ef(&mut b, true);

    let leaf_target = b.ef_fma(lambda_lu, q_leaf_gkr, p_leaf_gkr);
    let zc_t0 = b.ef_mul(kappa, leaf_target);
    let mut zc_claim = b.ef_fma(rho_zc, h_zc, zc_t0);
    let mut r_zc = Vec::with_capacity(log_rows);
    let mut flat_zc: Vec<EF> = Vec::with_capacity(log_rows * DEG_ZC);
    for round in 0..log_rows {
        flat_zc.extend_from_slice(&proof.zc_sc[round]);
    }
    let zc_sc_all = witness_efs_batch_fan2(&mut b, &flat_zc);
    for round in 0..log_rows {
        let send_ws = &zc_sc_all[round * DEG_ZC..(round + 1) * DEG_ZC];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_zc.push(ri);
        zc_claim = c_sc_step(&mut b, zc_claim, send_ws, ri, k.neg2);
    }

    let col_eval_vec = witness_efs_promoted(&mut b, &proof.col_eval);
    let col_eval: [Wire3; N_COLS] = col_eval_vec.try_into().unwrap();
    let next_eval_vec = witness_efs_promoted(&mut b, &proof.next_eval);
    let next_eval: [Wire3; N_NEXT] = next_eval_vec.try_into().unwrap();
    let v_g_zc_raw = b.witness_ef(proof.v_g_zc);
    let v_g_zc = b.promote(v_g_zc_raw);
    tr.absorb_efs(&mut b, &col_eval);
    tr.absorb_efs(&mut b, &next_eval);
    tr.absorb_ef(&mut b, v_g_zc);

    // 3. Deg-2 Outer Shift Sumcheck
    let h_sh_raw = b.witness_ef(proof.h_sh);
    let h_sh = b.promote(h_sh_raw);
    tr.absorb_ef(&mut b, h_sh);
    let beta_sh = tr.squeeze_ef(&mut b, true);
    let rho_sh = tr.squeeze_ef(&mut b, true);

    let mut sigma_next = next_eval[0];
    let mut bp = beta_sh;
    for j in 1..N_NEXT {
        sigma_next = b.ef_fma(bp, next_eval[j], sigma_next);
        if j + 1 < N_NEXT {
            bp = b.ef_mul(bp, beta_sh);
        }
    }
    let mut sh_claim = b.ef_fma(rho_sh, h_sh, sigma_next);
    let mut r_sh = Vec::with_capacity(log_rows);
    let mut flat_sh: Vec<EF> = Vec::with_capacity(log_rows * 2);
    for round in 0..log_rows {
        flat_sh.extend_from_slice(&proof.sh_sc[round]);
    }
    let sh_sc_all = witness_efs_batch_fan2(&mut b, &flat_sh);
    for round in 0..log_rows {
        let send_ws = &sh_sc_all[round * 2..(round + 1) * 2];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_sh.push(ri);
        sh_claim = c_sc_step(&mut b, sh_claim, send_ws, ri, k.neg2);
    }
    let sigma_shift_raw = b.witness_ef(proof.sigma_shift);
    let sigma_shift = b.promote(sigma_shift_raw);
    let v_g_sh_raw = b.witness_ef(proof.v_g_sh);
    let v_g_sh = b.promote(v_g_sh_raw);
    tr.absorb_efs(&mut b, &[sigma_shift, v_g_sh]);
    let t_shift_val = c_eval_shift_t(&mut b, &r_zc, &r_sh, k.f2);
    let sh_t0 = b.ef_mul(t_shift_val, sigma_shift);
    b.assert_ef_fma_eq(rho_sh, v_g_sh, sh_t0, sh_claim);

    // 4. Initial WHIR claim
    let gamma_col = tr.squeeze_ef(&mut b, true);
    let eta = tr.squeeze_ef(&mut b, true);
    let sigma_loc = c_eval_poly_horner(&mut b, &col_eval, gamma_col);
    let mut whir_claim = b.ef_fma(eta, sigma_shift, sigma_loc);
    let mut ep = b.ef_mul(eta, eta);
    for &m_val in &[h_zc, v_g_zc, h_sh, v_g_sh] {
        whir_claim = b.ef_fma(ep, m_val, whir_claim);
        ep = b.ef_mul(ep, eta);
    }
    for layer in 0..gkr_layers {
        whir_claim = b.ef_fma(ep, gkr_h_masks[layer], whir_claim);
        ep = b.ef_mul(ep, eta);
        whir_claim = b.ef_fma(ep, gkr_v_masks[layer], whir_claim);
        if layer + 1 < gkr_layers {
            ep = b.ef_mul(ep, eta);
        }
    }

    // 5. WHIR Round 0 (`k = 6`), Mid-Root, OOD, Round 1 (`k = 4`), `a_final` (`64`), Final SC (`mf = 6`)
    let mut alphas: Vec<Vec<Wire3>> = Vec::with_capacity(2);
    let mut round_sc_ws: Vec<Vec<[Wire3; 2]>> = Vec::with_capacity(2);

    // Round 0
    {
        let mut flat_r0 = Vec::with_capacity(geoms[0].k * 2);
        for s in 0..geoms[0].k {
            flat_r0.extend_from_slice(&proof.round_sc[0][s]);
        }
        let r0_ws = witness_efs_batch_fan2(&mut b, &flat_r0);
        let mut a0 = Vec::with_capacity(geoms[0].k);
        let mut sc0 = Vec::with_capacity(geoms[0].k);
        for s in 0..geoms[0].k {
            let pair = &r0_ws[2 * s..2 * s + 2];
            tr.absorb_efs(&mut b, pair);
            if s == 0 && cfg.fold_pow[0] > 0 {
                tr.check_pow(&mut b, &k, cfg.fold_pow[0], proof.round_fold_pow[0]);
            }
            a0.push(tr.squeeze_ef(&mut b, true));
            sc0.push([pair[0], pair[1]]);
        }
        alphas.push(a0);
        round_sc_ws.push(sc0);
    }
    // Mid root 0
    let [rt1_a_raw, rt1_b_raw, _, _] = b.witness3_batch4([
        [proof.mid_roots[0][0], proof.mid_roots[0][1], proof.mid_roots[0][2]],
        [proof.mid_roots[0][3], proof.mid_roots[0][4], F::ZERO],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let rt1_a = b.promote(rt1_a_raw);
    let [rt1_3, rt1_4, _] = b.unpack3(rt1_b_raw);
    let rt1_3p = b.promote(rt1_3);
    let rt1_4p = b.promote(rt1_4);
    let rt1_b = b.pack3(rt1_3p, rt1_4p, b.zero);
    tr.absorb_ef(&mut b, rt1_a);
    tr.absorb_fs(&mut b, &[rt1_3p, rt1_4p]);
    let ood_z0 = tr.squeeze_ef(&mut b, true);
    let mid_ood_y0_raw = b.witness_ef(proof.mid_ood_y[0]);
    let mid_ood_y0 = b.promote(mid_ood_y0_raw);
    tr.absorb_ef(&mut b, mid_ood_y0);
    if cfg.query_pow[0] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[0], proof.round_query_pow[0]);
    }
    let q0_lane_ws = tr.squeeze_indices(&mut b, geoms[0].q, geoms[0].tree_h);
    let gamma_0 = tr.squeeze_ef(&mut b, true);

    // Round 1
    {
        let mut flat_r1 = Vec::with_capacity(geoms[1].k * 2);
        for s in 0..geoms[1].k {
            flat_r1.extend_from_slice(&proof.round_sc[1][s]);
        }
        let r1_ws = witness_efs_batch_fan2(&mut b, &flat_r1);
        let mut a1 = Vec::with_capacity(geoms[1].k);
        let mut sc1 = Vec::with_capacity(geoms[1].k);
        for s in 0..geoms[1].k {
            let pair = &r1_ws[2 * s..2 * s + 2];
            tr.absorb_efs(&mut b, pair);
            if s == 0 && cfg.fold_pow[1] > 0 {
                tr.check_pow(&mut b, &k, cfg.fold_pow[1], proof.round_fold_pow[1]);
            }
            a1.push(tr.squeeze_ef(&mut b, true));
            sc1.push([pair[0], pair[1]]);
        }
        alphas.push(a1);
        round_sc_ws.push(sc1);
    }
    let a_final_ws = witness_efs_promoted(&mut b, &proof.a_final);
    tr.absorb_efs(&mut b, &a_final_ws);

    // Final sumcheck (`mf = 6`)
    let mut flat_fin = Vec::with_capacity(profile.m_final() * 2);
    for s in 0..profile.m_final() {
        flat_fin.extend_from_slice(&proof.fin_sc[s]);
    }
    let fin_ws = witness_efs_batch_fan2(&mut b, &flat_fin);
    let mut alphas_fin = Vec::with_capacity(profile.m_final());
    let mut fin_sc_ws = Vec::with_capacity(profile.m_final());
    for s in 0..profile.m_final() {
        let pair = &fin_ws[2 * s..2 * s + 2];
        tr.absorb_efs(&mut b, pair);
        alphas_fin.push(tr.squeeze_ef(&mut b, true));
        fin_sc_ws.push([pair[0], pair[1]]);
    }
    if cfg.query_pow[1] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[1], proof.round_query_pow[1]);
    }
    let q1_lane_ws = tr.squeeze_indices(&mut b, geoms[1].q, geoms[1].tree_h);
    b.end_sponge();
    let after_transcript = b.used_rows();

    // ==================== PHASE 3: Universal ELF `PROG_HASH_GL16` + `pub_elf[6]` + Zerocheck Terminal ====================
    let elf_elems = build_elf_stream_elems(stmt.pc_init, &stmt.rom, &stmt.elf_init);
    debug_assert_eq!(elf_elems.len(), ELF_STREAM_ELEMS);
    let n_elf_perms = (ELF_STREAM_ELEMS + RATE - 1) / RATE; // 292

    let mut elf_chunks = Vec::with_capacity(n_elf_perms);
    for c_i in 0..n_elf_perms {
        let off = c_i * RATE;
        let get = |p: usize| if p < ELF_STREAM_ELEMS { elf_elems[p] } else { F::ZERO };
        let arr = [
            [get(off), get(off + 1), get(off + 2)],
            [get(off + 3), get(off + 4), get(off + 5)],
            [get(off + 6), get(off + 7), get(off + 8)],
            [get(off + 9), get(off + 10), F::ZERO],
        ];
        let mut ws = b.witness3_batch4(arr);
        ws[1] = b.promote(ws[1]); // slots 1, 2 have `+1` fanout; promote for 2nd read (`unpack3`)
        ws[2] = b.promote(ws[2]);
        elf_chunks.push(ws);
    }
    b.dm_io_hi_reset(b.zero, b.zero);
    for c_i in 0..n_elf_perms {
        b.dm_io_lo(true, elf_chunks[c_i]);
        b.dm_permute_body();
    }
    let (elf_a, elf_b) = b.dm_add(b.zero, b.zero);
    b.end_sponge();
    let [ep0, ep1, ep2] = b.unpack3(elf_a);
    let [ep3, ep4, _] = b.unpack3(elf_b);
    b.assert_eq(ep0, pub_w[0]);
    b.assert_eq(ep1, pub_w[1]);
    b.assert_eq(ep2, pub_w[2]);
    b.assert_eq(ep3, pub_w[3]);
    b.assert_eq(ep4, pub_w[4]);

    // Unpack all `3,203` ELF stream elements (slots 0,1,3 use 2nd read of `+2` wires!)
    let mut elf_f: Vec<Wire3> = Vec::with_capacity(ELF_STREAM_ELEMS);
    for c_i in 0..n_elf_perms {
        for slot in 0..4 {
            let [u0, u1, u2] = b.unpack3(elf_chunks[c_i][slot]);
            let take = if slot < 3 { 3 } else { 2 };
            let arr = [u0, u1, u2];
            for j in 0..take {
                if elf_f.len() < ELF_STREAM_ELEMS {
                    elf_f.push(arr[j]);
                }
            }
        }
    }
    b.assert_eq(elf_f[0], k.dom_elf_prog);
    b.assert_eq(elf_f[1], pc_init_w);
    let n_elf_init_w = elf_f[2]; // slot 3 of `unpack3` -> arbitrary fanout!

    // Powers of `gamma_lu` (`gp[0..7]`)
    let mut gp = [b.one; 7];
    gp[1] = gamma_lu;
    for i in 2..7 {
        gp[i] = b.ef_mul(gp[i - 1], gamma_lu);
    }

    // Factored `eq[0..352]` = `eq_hi[hi] * eq_lo[lo]` (`16 + 22 = 38` EFs)
    let eq_lo = c_build_eq_table(&mut b, &r_zc[0..4], 16);
    let eq_hi = c_build_eq_table(&mut b, &r_zc[4..9], 22);

    // Compute `rom_active`, `rom_fp` over `MAX_ROM = 320` (`20 × 16`), offset `3`!
    let mut rom_active = b.zero;
    let mut rom_fp = b.zero;
    for hi in 0..20 {
        let mut s = [b.zero; 7];
        for lo in 0..16 {
            let i = hi * 16 + lo;
            let base = 3 + 7 * i;
            let w = eq_lo[lo];
            for f_idx in 0..7 {
                s[f_idx] = b.ef_fma(w, elf_f[base + f_idx], s[f_idx]);
            }
        }
        rom_active = b.ef_fma(eq_hi[hi], s[0], rom_active);
        let mut fp_hi = b.ef_mul(k.tag_rom, s[0]);
        for f_idx in 1..7 {
            fp_hi = b.ef_fma(gp[f_idx], s[f_idx], fp_hi);
        }
        rom_fp = b.ef_fma(eq_hi[hi], fp_hi, rom_fp);
    }

    // Compute `is_elf_init`, `elf_init_addr`, `ram_init_val` over `MAX_INIT = 320` (`hi = 2..22`), offset `3 + 7*MAX_ROM`!
    let mut is_elf_init = b.zero;
    let mut elf_init_addr = b.zero;
    let mut ram_init_val = b.zero;
    let init_off = 3 + 7 * MAX_ROM;
    for hi_idx in 0..20 {
        let hi = hi_idx + 2;
        let mut s_act = b.zero;
        let mut s_addr = b.zero;
        let mut s_val = b.zero;
        for lo in 0..16 {
            let idx_k = hi_idx * 16 + lo;
            let base = init_off + 3 * idx_k;
            let w = eq_lo[lo];
            s_act = b.ef_fma(w, elf_f[base], s_act);
            s_addr = b.ef_fma(w, elf_f[base + 1], s_addr);
            s_val = b.ef_fma(w, elf_f[base + 2], s_val);
        }
        is_elf_init = b.ef_fma(eq_hi[hi], s_act, is_elf_init);
        elf_init_addr = b.ef_fma(eq_hi[hi], s_addr, elf_init_addr);
        ram_init_val = b.ef_fma(eq_hi[hi], s_val, ram_init_val);
    }

    // `eq_last_elf_init = (n_elf_init != 0) * eq(r_zc, 31 + n_elf_init)` via 9 boolean bits (`~30` rows vs `~530`!)
    let n_init_val = stmt.elf_init.len() as u64;
    let last_idx_val = 31 + n_init_val;
    let nz_init_f = if n_init_val > 0 { F::ONE } else { F::ZERO };
    let inv_n_f = if n_init_val > 0 { F(n_init_val).inv() } else { F::ZERO };
    let bit_f = |j: usize| F((last_idx_val >> j) & 1);
    let [lb0_r, lb1_r, lb2_r, nz_r] = b.witness3_batch4([
        [bit_f(0), bit_f(1), bit_f(2)],
        [bit_f(3), bit_f(4), bit_f(5)],
        [bit_f(6), bit_f(7), bit_f(8)],
        [nz_init_f, inv_n_f, F::ZERO],
    ]);
    let lb0 = b.promote(lb0_r);
    let lb1 = b.promote(lb1_r);
    let lb2 = b.promote(lb2_r);
    b.assert_bool3(lb0);
    b.assert_bool3(lb1);
    b.assert_bool3(lb2);
    let [b0, b1, b2] = b.unpack3(lb0);
    let [b3, b4, b5] = b.unpack3(lb1);
    let [b6, b7, b8] = b.unpack3(lb2);
    let [nz_init_raw, inv_n_w, _] = b.unpack3(nz_r);
    let nz_init_w = b.promote(nz_init_raw);
    b.assert_ef_fma_eq(n_elf_init_w, inv_n_w, b.zero, nz_init_w);
    let om_nz = b.ef_sub(b.one, nz_init_w);
    b.assert_ef_fma_eq(om_nz, n_elf_init_w, b.zero, b.zero);
    // Note: `unpack3` has `[+1, +1, arb]`, so promote slots 0 & 1 for 2 reads!
    let bits_9 = [
        b.promote(b0), b.promote(b1), b2,
        b.promote(b3), b.promote(b4), b5,
        b.promote(b6), b.promote(b7), b8,
    ];
    let mut recon_last = bits_9[0];
    for j in 1..9 {
        recon_last = b.ef_fma(bits_9[j], k.pow2_small[j], recon_last);
    }
    let expected_last = b.ef_add(n_elf_init_w, k.f31);
    b.assert_eq(recon_last, expected_last);
    let eq_last_raw = c_eval_eq(&mut b, &r_zc, &bits_9, k.f2);
    let eq_last_elf_init = b.ef_mul(nz_init_w, eq_last_raw);

    // Complete `CircuitPubRow` + `CircuitRowCoords` + RV32IM AIR + 64-frac GKR leaf + ZC terminal check!
    let rc = c_eval_row_coords(&mut b, &r_zc, &k);
    let is_extra_ram = b.ef_sub(rc.is_ge32_exec, is_elf_init);
    let ie_p_last = b.ef_add(is_extra_ram, eq_last_elf_init);
    let is_ram_step = b.ef_sub(ie_p_last, rc.eq_last_exec);

    let mut pub_in_act_lo = b.zero;
    let mut pub_in_fp_lo = b.zero;
    let mut pub_out_act_lo = b.zero;
    let mut pub_out_fp_lo = b.zero;
    for i in 0..8 {
        let wi_act = b.ef_mul(eq_lo[i], in_act[i]);
        pub_in_act_lo = if i == 0 { wi_act } else { b.ef_add(pub_in_act_lo, wi_act) };
        let fp_in_0 = b.ef_fma(gp[1], k.small_f[i], k.tag_pub_in);
        let fp_in = b.ef_fma(gp[2], pub_in_w[i], fp_in_0);
        pub_in_fp_lo = b.ef_fma(wi_act, fp_in, pub_in_fp_lo);

        let wo_act = b.ef_mul(eq_lo[i], out_act[i]);
        pub_out_act_lo = if i == 0 { wo_act } else { b.ef_add(pub_out_act_lo, wo_act) };
        let fp_out_0 = b.ef_fma(gp[1], pub_out_w[i].0, k.tag_pub_out);
        let fp_out = b.ef_fma(gp[2], pub_out_w[i].1, fp_out_0);
        pub_out_fp_lo = b.ef_fma(wo_act, fp_out, pub_out_fp_lo);
    }
    let pub_in_active = b.ef_mul(eq_hi[0], pub_in_act_lo);
    let pub_in_fp = b.ef_mul(eq_hi[0], pub_in_fp_lo);
    let pub_out_active = b.ef_mul(eq_hi[2], pub_out_act_lo);
    let pub_out_fp = b.ef_mul(eq_hi[2], pub_out_fp_lo);

    let pub_row = CircuitPubRow {
        rom_active,
        rom_fp,
        is_elf_init,
        elf_init_addr,
        ram_init_val,
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    };

    let eq_tau_val = c_eval_eq(&mut b, &tau, &r_zc, k.f2);
    let eq_lu_val = c_eval_eq(&mut b, &r_row_lu, &r_zc, k.f2);
    let air_eval = c_eval_rv32im_air(&mut b, &rc, &col_eval, &next_eval, &pub_row, pc_init_w, exit_code_w, alpha_air, &k);
    let leaf_eval = c_eval_rv32im_leaf_combined(&mut b, &rc, &col_eval, &next_eval, &pub_row, &gp, beta_lu, &r_group, lambda_lu, &k);
    let t_air = b.ef_mul(eq_tau_val, air_eval);
    let t_leaf = b.ef_mul(eq_lu_val, leaf_eval);
    let t_zc = b.ef_fma(kappa, t_leaf, t_air);
    b.assert_ef_fma_eq(rho_zc, v_g_zc, t_zc, zc_claim);
    let after_elf_zc = b.used_rows();

    // ==================== PHASE 4: WHIR Trees (`Q = [18, 14]`), `a_final`, `eval_w0_rv32im`, Terminal ====================
    // Build `z_full = [alphas[0] (6), alphas[1] (4), alphas_fin (6)]`
    let mut z_full = Vec::with_capacity(16);
    z_full.extend_from_slice(&alphas[0]);
    z_full.extend_from_slice(&alphas[1]);
    z_full.extend_from_slice(&alphas_fin);

    // Round 0 sumcheck steps (`k = 6`)
    for s in 0..geoms[0].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &round_sc_ws[0][s], alphas[0][s], k.neg2);
    }

    // Tree 0 queries (`Q0 = 18`, `k = 6`, `leaf = 64 F + 2 salt = 66 F = 6 perms`, `d3 = 14`)
    // Precompute `two_z_m1` and `om_z` for `z_suffix_0` (saves `19 * 20 = 380` rows!)
    let z_suffix_0 = &z_full[geoms[0].k..]; // 10 vars
    let two_z0_m1: Vec<Wire3> = z_suffix_0.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z0: Vec<Wire3> = z_suffix_0.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();
    let mut sum_s0 = b.zero;
    let mut sum_w0 = b.zero;
    let mut gpow = b.ef_mul(gamma_0, gamma_0);
    let mut idx_merkle_pairs: Vec<(Wire3, Wire3, usize)> = Vec::with_capacity(geoms[0].q + geoms[1].q);

    // Pre-witness all `18` Tree-0 `y_base = w_H^{idx}` inverses in 5 `WIT4` rows (saves 13 WIT4 + 22 sink rows!)
    let w_t0 = F::two_adic_generator(geoms[0].log_n);
    let t0_ybase_vals: Vec<EF> = (0..geoms[0].q)
        .map(|j| {
            let lane_val = b.val_f(q0_lane_ws[j]).0;
            let idx = lane_val & ((1u64 << geoms[0].tree_h) - 1);
            EF::from_base(w_t0.pow(idx))
        })
        .collect();
    let t0_ybase_ws = witness_efs_promoted(&mut b, &t0_ybase_vals);

    for j in 0..geoms[0].q {
        let op = &proof.tree0_openings[j];
        let lane_val = b.val_f(q0_lane_ws[j]).0;
        let leaf_idx_val = (lane_val & ((1u64 << geoms[0].tree_h) - 1)) as usize;

        let mut buf = Vec::with_capacity(64 + SALT_ELEMS);
        buf.extend_from_slice(&op.leaf);
        buf.extend_from_slice(&op.salt);
        debug_assert_eq!(buf.len(), 66);

        let mut leaf_chunks = Vec::with_capacity(6);
        for c_i in 0..6 {
            let off = c_i * RATE;
            let arr = [
                [buf[off], buf[off + 1], buf[off + 2]],
                [buf[off + 3], buf[off + 4], buf[off + 5]],
                [buf[off + 6], buf[off + 7], buf[off + 8]],
                [buf[off + 9], buf[off + 10], F::ZERO],
            ];
            let mut ws = b.witness3_batch4(arr);
            ws[1] = b.promote(ws[1]);
            ws[2] = b.promote(ws[2]);
            leaf_chunks.push(ws);
        }
        b.dm_io_hi_reset(k.dom_leaf_66, b.zero);
        for c_i in 0..6 {
            b.dm_io_lo(true, leaf_chunks[c_i]);
            b.dm_permute_body();
        }
        let (ld_a, ld_b) = b.dm_add(b.zero, b.zero);
        let (idx_w, y_base_inv) = c_verify_merkle3_path(
            &mut b,
            ld_a,
            ld_b,
            rt0_a,
            rt0_b,
            leaf_idx_val,
            &op.sibs,
            &k.t0_wm1,
            &k.t0_idx_c,
            k.t0_idx_off,
            &k,
        );
        idx_merkle_pairs.push((q0_lane_ws[j], idx_w, geoms[0].tree_h));

        // Unpack `64` base-F leaf elems (skip chunk 5 slot 3 which holds salt[0..2]!)
        let mut leaf_ws = Vec::with_capacity(64);
        for c_i in 0..6 {
            let n_slots = if c_i == 5 { 3 } else { 4 };
            for slot in 0..n_slots {
                let [u0, u1, u2] = b.unpack3(leaf_chunks[c_i][slot]);
                let take = if slot < 3 { 3 } else { 2 };
                let arr = [u0, u1, u2];
                for t in 0..take {
                    if leaf_ws.len() < 64 {
                        leaf_ws.push(arr[t]);
                    }
                }
            }
        }
        let fv = c_fold_leaf_bf(&mut b, &leaf_ws, y_base_inv, &alphas[0], &k);

        // `u_j = (y_base_inv^{-1})^{64}` using batched `t0_ybase_ws[j]` (6 squarings!)
        let mut u_j = t0_ybase_ws[j];
        b.assert_ef_fma_eq(y_base_inv, u_j, b.zero, b.one);
        for _ in 0..6 {
            u_j = b.ef_mul(u_j, u_j);
        }
        let u_pows = c_pow_vec(&mut b, u_j, geoms[0].m_next);
        let eq_u = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &u_pows);

        sum_s0 = b.ef_fma(gpow, fv, sum_s0);
        sum_w0 = b.ef_fma(gpow, eq_u, sum_w0);
        if j + 1 < geoms[0].q {
            gpow = b.ef_mul(gpow, gamma_0);
        }
    }

    let ood_pows = c_pow_vec(&mut b, ood_z0, geoms[0].m_next);
    let eq_ood = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &ood_pows);
    let w_extra = b.ef_fma(gamma_0, eq_ood, sum_w0);
    let wc_ood = b.ef_fma(gamma_0, mid_ood_y0, whir_claim);
    whir_claim = b.ef_add(wc_ood, sum_s0);

    // Round 1 sumcheck steps (`k = 4`)
    for s in 0..geoms[1].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &round_sc_ws[1][s], alphas[1][s], k.neg2);
    }

    // Tree 1 queries (`Q1 = 14`, `k = 4`, `leaf = 16 EFs + 2 salt = 50 F = 6 EF-aligned RATE_EF=9 perms`, `d3 = 13`)
    let w_t1 = F::two_adic_generator(geoms[1].log_n);
    let t1_ybase_vals: Vec<EF> = (0..geoms[1].q)
        .map(|j| {
            let lane_val = b.val_f(q1_lane_ws[j]).0;
            let idx = lane_val & ((1u64 << geoms[1].tree_h) - 1);
            EF::from_base(w_t1.pow(idx))
        })
        .collect();
    let t1_ybase_ws = witness_efs_promoted(&mut b, &t1_ybase_vals);

    // Batch all `14` Tree-1 `salt` pairs `[s0, s1, 0]` into `4` `WIT4` rows!
    let mut t1_salts: Vec<Wire3> = Vec::with_capacity(geoms[1].q);
    {
        let mut s_i = 0;
        while s_i < geoms[1].q {
            let mut arr = [[F::ZERO; 3]; 4];
            for slot in 0..4 {
                if s_i + slot < geoms[1].q {
                    let op = &proof.tree_ef_openings[0][s_i + slot];
                    arr[slot] = [op.salt[0], op.salt[1], F::ZERO];
                }
            }
            let ws = b.witness3_batch4(arr);
            for slot in 0..4 {
                if s_i + slot < geoms[1].q {
                    // Mask lane 2 to 0 (`1` row, guarantees salt[2] == 0!)
                    t1_salts.push(b.lane_fma(ws[slot], k.mask110, b.zero));
                }
            }
            s_i += 4;
        }
    }

    for j in 0..geoms[1].q {
        let op = &proof.tree_ef_openings[0][j];
        let lane_val = b.val_f(q1_lane_ws[j]).0;
        let leaf_idx_val = (lane_val & ((1u64 << geoms[1].tree_h) - 1)) as usize;

        let leaf_ws = witness_efs_batch_fan2(&mut b, &op.leaf);

        // Hash `16 EFs + 2 salt = 50 F` via `RATE_EF = 9` (`6` aligned perms, ZERO `unpack3`/`pack3`!)
        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_50, z);
        for c_i in 0..5 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[15], t1_salts[j], z, z]);
        b.dm_permute_body();

        let (ld_a, ld_b) = b.dm_add(z, z);
        let (idx_w, y_base_inv) = c_verify_merkle3_path(
            &mut b,
            ld_a,
            ld_b,
            rt1_a,
            rt1_b,
            leaf_idx_val,
            &op.sibs,
            &k.t1_wm1,
            &k.t1_idx_c,
            k.t1_idx_off,
            &k,
        );
        idx_merkle_pairs.push((q1_lane_ws[j], idx_w, geoms[1].tree_h));

        // Fold `16` EFs (uses 2nd read of `leaf_ws`!)
        let fv = c_fold_leaf_bf(&mut b, &leaf_ws, y_base_inv, &alphas[1], &k);

        // `u_j = (y_base_inv^{-1})^{16}` using batched `t1_ybase_ws[j]` (4 squarings!)
        let mut u_j = t1_ybase_ws[j];
        b.assert_ef_fma_eq(y_base_inv, u_j, b.zero, b.one);
        for _ in 0..4 {
            u_j = b.ef_mul(u_j, u_j);
        }
        let a_eval = c_eval_poly_horner(&mut b, &a_final_ws, u_j);
        b.assert_eq(fv, a_eval);
    }
    b.end_sponge();

    // Final sumcheck (`mf = 6`) + `eval_w0_rv32im` + terminal WHIR equation
    for s in 0..profile.m_final() {
        whir_claim = c_sc_step(&mut b, whir_claim, &fin_sc_ws[s], alphas_fin[s], k.neg2);
    }
    let w0_val = c_eval_w0_rv32im(&mut b, &z_full, &r_zc, &r_sh, &gkr_r_scs, gamma_col, beta_sh, eta, &k);
    let w_final = b.ef_add(w0_val, w_extra);
    let f_fin = c_eval_mono_mle(&mut b, &a_final_ws, &alphas_fin);
    b.assert_ef_fma_eq(w_final, f_fin, b.zero, whir_claim);
    let after_whir_trees = b.used_rows();

    // ==================== PHASE 5: Batched Wrap-Free `MODE_U11` PoW & Query-Index Checks ====================
    // Step 5a (contiguous `MODE_U11` block — ONLY 1 `break_s_chain_for_b3()` instead of ~300!):
    // Pre-witness ALL `u11` limbs for ALL PoWs and ALL 32 queries first!
    struct PowLimbs {
        st0_w: Wire3,
        sc_w: Wire3,
        max_hi_w: Wire3,
        n_limbs: usize,
        hi_limbs: Vec<Wire3>,
        diff_limbs: Vec<Wire3>,
        pow_idx: usize,
    }
    let mut pow_batch: Vec<PowLimbs> = Vec::with_capacity(tr.deferred_pows.len());
    for (st0_w, bits) in tr.deferred_pows {
        let st0_val = b.val_f(st0_w).0;
        if host_checks() && (st0_val & ((1u64 << bits) - 1)) != 0 {
            return Err(format!("L0a PoW check failed (bits={})", bits));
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
        let mut hi_limbs = Vec::with_capacity(n_limbs);
        let mut diff_limbs = Vec::with_capacity(n_limbs);
        for l in 0..n_limbs {
            hi_limbs.push(b.witness_u11((hi_val >> (11 * l)) & 0x7ff));
        }
        for l in 0..n_limbs {
            diff_limbs.push(b.witness_u11((diff_val >> (11 * l)) & 0x7ff));
        }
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
        tree_h: usize,
        idx_lo: Wire3,
        idx_hi: Wire3,
        hi_l: [Wire3; 4],
        diff_l: [Wire3; 4],
    }
    let mut q_batch: Vec<QueryLimbs> = Vec::with_capacity(idx_merkle_pairs.len());
    for (lane_w, idx_w, tree_h) in idx_merkle_pairs {
        let lane_val = b.val_f(lane_w).0;
        let idx_val = b.val_f(idx_w).0;
        let mask = (1u64 << tree_h) - 1;
        if host_checks() && idx_val != (lane_val & mask) {
            return Err(format!("query idx mismatch: {} != {}", idx_val, lane_val & mask));
        }
        let hi_val = lane_val >> tree_h;
        let max_hi = ((P - 1) >> tree_h) - 1;
        if host_checks() && hi_val > max_hi {
            return Err("wrap-free query lane == P-1 guard triggered".into());
        }
        let idx_lo = b.witness_u11(idx_val & 0x7ff);
        let idx_hi = b.witness_u11(idx_val >> 11);
        let hi_l = std::array::from_fn(|l| b.witness_u11((hi_val >> (11 * l)) & 0x7ff));
        let diff_val = max_hi - hi_val;
        let diff_l = std::array::from_fn(|l| b.witness_u11((diff_val >> (11 * l)) & 0x7ff));
        q_batch.push(QueryLimbs {
            lane_w,
            idx_w,
            tree_h,
            idx_lo,
            idx_hi,
            hi_l,
            diff_l,
        });
    }

    // Step 5b (contiguous `MODE_EF` block — ZERO `break_s_chain_for_b3()`!):
    for pb in &pow_batch {
        let limb_scales = &k.pow_scales[pb.pow_idx].4;
        let mut hi_recon = pb.hi_limbs[0];
        for l in 1..pb.n_limbs {
            hi_recon = b.ef_fma(pb.hi_limbs[l], limb_scales[l], hi_recon);
        }
        b.assert_ef_fma_eq(hi_recon, pb.sc_w, b.zero, pb.st0_w);
        // Fused `hi_recon + sum(diff_limbs * scales) == max_hi_w`!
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

    let hi_scales_4 = [b.one, k.pow2_11, k.pow2_22, k.pow2_33];
    let mut t1_idx_rems: Vec<Wire3> = Vec::with_capacity(geoms[1].q);
    for qb in &q_batch {
        let (hi_sc, max_hi_w) = if qb.tree_h == geoms[0].tree_h {
            (k.t0_hi_scale, k.t0_max_hi_m1)
        } else {
            (k.t1_hi_scale, k.t1_max_hi_m1)
        };
        // Check `idx == idx_lo + idx_hi * 2^11` (Tree 0: exact 22 bits -> ZERO rem! Tree 1: `idx_hi <= 511`)
        b.assert_ef_fma_eq(qb.idx_hi, k.pow2_11, qb.idx_lo, qb.idx_w);
        if qb.tree_h == geoms[1].tree_h {
            t1_idx_rems.push(b.ef_sub(k.t1_idx_hi_max, qb.idx_hi));
        }
        // Check `hi == sum hi_l * 2^{11l}`, `hi + diff == max_hi`, and `lane == idx + hi * 2^{tree_h}`
        let mut hi_recon = qb.hi_l[0];
        for l in 1..4 {
            hi_recon = b.ef_fma(qb.hi_l[l], hi_scales_4[l], hi_recon);
        }
        let mut acc = b.ef_add(hi_recon, qb.diff_l[0]);
        acc = b.ef_fma(qb.diff_l[1], hi_scales_4[1], acc);
        acc = b.ef_fma(qb.diff_l[2], hi_scales_4[2], acc);
        b.assert_ef_fma_eq(qb.diff_l[3], hi_scales_4[3], acc, max_hi_w);
        b.assert_ef_fma_eq(hi_recon, hi_sc, qb.idx_w, qb.lane_w);
    }

    // Step 5c (contiguous `MODE_U11` block — 14 Tree-1 `idx_hi_rem` range checks, 1 break total!):
    for rem_w in t1_idx_rems {
        b.range_u11_check_wire(rem_w);
    }
    let after_u12_checks = b.used_rows();

    let trace = b.finish();
    let breakdown = L0aRowBreakdown {
        total_used: trace.used_rows,
        after_consts,
        after_pub_io,
        after_transcript,
        after_elf_zc,
        after_whir_trees,
        after_u12_checks,
    };
    Ok((trace, breakdown))
}

// ========================================================================= Tests

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_rv32im::{load_guest_instance, prove_inner_rv32, verify_inner_rv32, ProofDefect};
    use crate::l1_plonk::{failing_rows, verify_l1_plonk_trace_direct, with_record_only, L1P_N_ROWS};

    #[test]
    fn test_l1_plonk_l0a_fib_and_rollup_identical_rt_pre() {
        let cfg = InnerWhirConfig::dev_pow8(InnerProfile::L0A_M16);

        // 1. Fibonacci (`rom=25, init=25, cycles=77`)
        let (_fib_elf, _fib_exec, fib_stmt, fib_tr) =
            load_guest_instance("fib", Some(InnerProfile::L0A_M16));
        let fib_proof = prove_inner_rv32(&fib_tr, &fib_stmt, 0x1111, &cfg, ProofDefect::None);
        verify_inner_rv32(&fib_proof, &fib_stmt, &cfg).expect("native verify fib");

        let t0 = std::time::Instant::now();
        let (fib_trace, fib_bd) =
            build_l0a_plonk_trace(&fib_proof, &fib_stmt, &cfg).expect("build fib L1_PLONK trace");
        let build_ms = t0.elapsed().as_secs_f64() * 1000.0;
        println!(
            "[L1_PLONK L0a fib] used={}/{} ({:.1}%, spare={}) | consts={} pub_io={} tr={} elf_zc={} whir={} u12={} | wires={} | build={:.1}ms",
            fib_bd.total_used,
            L1P_N_ROWS,
            100.0 * fib_bd.total_used as f64 / L1P_N_ROWS as f64,
            L1P_N_ROWS - fib_bd.total_used,
            fib_bd.after_consts,
            fib_bd.after_pub_io - fib_bd.after_consts,
            fib_bd.after_transcript - fib_bd.after_pub_io,
            fib_bd.after_elf_zc - fib_bd.after_transcript,
            fib_bd.after_whir_trees - fib_bd.after_elf_zc,
            fib_bd.after_u12_checks - fib_bd.after_whir_trees,
            fib_trace.num_wires,
            build_ms
        );
        verify_l1_plonk_trace_direct(&fib_trace).expect("direct verify fib L1_PLONK");

        // 2. Rollup Transfer (`rom=306, init=306, cycles=390`)
        let (_rol_elf, _rol_exec, rol_stmt, rol_tr) =
            load_guest_instance("rollup", Some(InnerProfile::L0A_M16));
        let rol_proof = prove_inner_rv32(&rol_tr, &rol_stmt, 0x2222, &cfg, ProofDefect::None);
        verify_inner_rv32(&rol_proof, &rol_stmt, &cfg).expect("native verify rollup");

        let (rol_trace, rol_bd) =
            build_l0a_plonk_trace(&rol_proof, &rol_stmt, &cfg).expect("build rollup L1_PLONK trace");
        println!(
            "[L1_PLONK L0a rollup] used={}/{} ({:.1}%, spare={}) | wires={}",
            rol_bd.total_used,
            L1P_N_ROWS,
            100.0 * rol_bd.total_used as f64 / L1P_N_ROWS as f64,
            L1P_N_ROWS - rol_bd.total_used,
            rol_trace.num_wires
        );
        verify_l1_plonk_trace_direct(&rol_trace).expect("direct verify rollup L1_PLONK");

        // 3. CRITICAL STATIC-TOPOLOGY INVARIANT: `p_rows` (`RT_PRE`) MUST BE BIT-FOR-BIT IDENTICAL!
        assert_eq!(
            fib_trace.p_rows, rol_trace.p_rows,
            "RT_PRE mismatch between fib and rollup!"
        );
        assert_ne!(fib_trace.pub_words, rol_trace.pub_words);
        println!("[L1_PLONK L0a] PASS: fib.p_rows == rollup.p_rows (100% IDENTICAL RT_PRE!)");

        // 4. Adversarial inner L0a proof tamper MUST fail circuit construction!
        let mut bad_proof = fib_proof.clone();
        bad_proof.a_final[0] = bad_proof.a_final[0].add(EF::ONE);
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            build_l0a_plonk_trace(&bad_proof, &fib_stmt, &cfg)
        }));
        assert!(res.is_err() || res.unwrap().is_err(), "tampered inner L0a proof must be rejected!");

        // 5. The same kind of change must also be rejected by the circuit constraints themselves,
        //    with the builder's own value checks switched off.
        let ef1 = |x: &mut EF| *x = x.add(EF::ONE);
        type Change<'a> = (&'a str, Box<dyn Fn(&mut InnerRv32Proof, &mut PublicStatement) + 'a>);
        let cases: Vec<Change> = vec![
            ("prog_hash_gl16", Box::new(|_, s| s.prog_hash_gl16[0] = s.prog_hash_gl16[0].add(F::ONE))),
            ("exit_code", Box::new(|_, s| s.exit_code ^= 1)),
            ("ctx", Box::new(|_, s| s.ctx[0] = s.ctx[0].add(F::ONE))),
            ("rt0_in", Box::new(|p, _| p.rt0_in[0] = p.rt0_in[0].add(F::ONE))),
            ("mid_roots", Box::new(|p, _| p.mid_roots[0][0] = p.mid_roots[0][0].add(F::ONE))),
            ("gkr4_sumcheck", Box::new(|p, _| ef1(&mut p.gkr4.layers[0].sc_polys[0][0]))),
            ("gkr4_children", Box::new(|p, _| ef1(&mut p.gkr4.layers[0].children[0]))),
            ("h_zc", Box::new(|p, _| ef1(&mut p.h_zc))),
            ("zc_sc", Box::new(|p, _| ef1(&mut p.zc_sc[0][0]))),
            ("v_g_zc", Box::new(|p, _| ef1(&mut p.v_g_zc))),
            ("h_sh", Box::new(|p, _| ef1(&mut p.h_sh))),
            ("v_g_sh", Box::new(|p, _| ef1(&mut p.v_g_sh))),
            ("col_eval", Box::new(|p, _| ef1(&mut p.col_eval[0]))),
            ("next_eval", Box::new(|p, _| ef1(&mut p.next_eval[0]))),
            ("sh_sc", Box::new(|p, _| ef1(&mut p.sh_sc[0][0]))),
            ("sigma_shift", Box::new(|p, _| ef1(&mut p.sigma_shift))),
            ("round_sc", Box::new(|p, _| ef1(&mut p.round_sc[0][0][0]))),
            ("fold_pow", Box::new(|p, _| p.round_fold_pow[0] ^= 1)),
            ("query_pow", Box::new(|p, _| p.round_query_pow[0] ^= 1)),
            ("mid_ood_y", Box::new(|p, _| ef1(&mut p.mid_ood_y[0]))),
            ("a_final", Box::new(|p, _| ef1(&mut p.a_final[0]))),
            ("fin_sc", Box::new(|p, _| ef1(&mut p.fin_sc[0][0]))),
            ("tree0_leaf", Box::new(|p, _| p.tree0_openings[0].leaf[0] = p.tree0_openings[0].leaf[0].add(F::ONE))),
            ("tree1_leaf", Box::new(|p, _| ef1(&mut p.tree_ef_openings[0][0].leaf[0]))),
        ];
        for (name, change) in &cases {
            let (mut p, mut s) = (fib_proof.clone(), fib_stmt.clone());
            change(&mut p, &mut s);
            let (tr, _) = with_record_only(|| build_l0a_plonk_trace(&p, &s, &cfg))
                .unwrap_or_else(|e| panic!("{name}: builder stopped before the circuit check: {e}"));
            assert_eq!(tr.p_rows, fib_trace.p_rows, "{name}: circuit layout changed");
            assert!(verify_l1_plonk_trace_direct(&tr).is_err(), "{name}: accepted by the circuit constraints");
            eprintln!("[L0a circuit] {name:<16} rejected, {} failing rows", failing_rows(&tr).len());
        }
    }
}
