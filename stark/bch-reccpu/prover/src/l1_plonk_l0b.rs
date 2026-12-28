#![allow(dead_code)]
//! Direct 1-Hop **`L0B_1TREE_LB9_2R` (`8,192 × 64` RV32IM, `m0 = 19`, `130.98 b` Post-Quantum Verifiable Compute, Non-ZK `zk = false`, In-Trace `DM-GL16` Boot-Hash)
//! -> 100%-Unchanged On-Chain `L1_PLONK_32K` (`32,768 × 32w + 8p`, `128.441 b`, `95,986 B` on BCHN `v29.2.0`)**
//! Zero-Shortcut Circuit Compiler.
//!
//! Compiles 100% of `verify_inner_rv32(L0B_1TREE_LB9_2R)` directly into `L1PlonkBuilder` (`l1_plonk.rs`, 0 bytes changed!):
//! - **Static-Topology Invariant:** `p_rows` (`Tree_pre`, `RT_PRE`) is **100% BIT-FOR-BIT IDENTICAL** for
//!   `sha256_preimage.elf`, `rust_sha256.elf`, `rust_rollup_compact.elf`, and ANY `<= 6,144`-cycle,
//!   `<= 1,024`-ROM, `<= 1,024`-init RV32IM ELF!
//! - **E2E Conservative `[BCIKS20]` Johnson Soundness:**
//!   `-log2(2^-128.4413 + 2^-130.98 + 2^-188) = 128.212 bits >= 128.00 bits` (all `pow <= 28`, Non-ZK Verifiable Compute on Tier 0).
//! - **Canonical `PubStmt16` (`128 B`) Binding:** Consumes all `16` public words via `TAG_PUB` LogUp:
//!     * `[0..5]`:  `PROG_HASH_GL16` (proven directly inside RV32IM boot rows `6,144..8,191` via `512` `DM-GL16` perms,
//!       with `[DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]` loaded into **capacity lanes `st[11..16]`**!)
//!     * `[5]`:     `pc_init`
//!     * `[6]`:     `exit_code + (n_pub_in << 32) + (n_pub_out << 40)`
//!     * `[7..12]`: `io_hash_gl16` (`DM-GL16(DOMAIN_IO_PUB || pub_in[0..8] || pub_out[0..8])`, trailing 8 pad lanes pinned to 0!)
//!     * `[12..16]`: `ctx[0..4]` (`< 2^56`, range-checked & split into `8` `u32` words for `SYSCALL_READ_CTX` slots `8..15`!)
//! - **Zero Soundness Shortcuts:** Full `cap -> root` 3-ary folding (`cap_d3 = 2`, `cap0[6]` & `cap1[8]`),
//!   all `d3` trits enforced (`15` for Tree 0, `14` for Tree 1), full `Gl16Transcript` replay, `8`-layer 4-ary GKR-LogUp
//!   + Layer-0 zero-denom guard, `13`-rd deg-9 ZC + complete `RV32IM` AIR (`forbid_trap = true`) + complete `512×4` in-trace
//!   `DM-GL16` boot-hash AIR (`eq_first_boot` capacity lanes `st[11..16]`, `elf_max_addr < 2^32`, `n_elf_init <= 1024`,
//!   `sub 0` guards, shared `PR13`/`FR_A`/`FR_B`, `eq_last_boot == PROG_HASH_GL16`)
//!   + `64`-frac leaf (`fp4` ROM + boot ROM/Init supply/finalization + row-32 `elf_max_addr` anchor), `13`-rd deg-2 SH
//!   (`18` shifted cols), 2-round WHIR (`m0 = 19, lb0 = 10, K = [6, 5], ds = [2], ood = [1], Q = [22, 16], mf = 8, a_final[256]`,
//!   `fin_sc`-batched Tree 1), `eval_w0_rv32im`, terminal WHIR equation, and wrap-free `MODE_U11` PoW (incl. 6-limb top bound) & query checks!

use crate::dm_gl16::{
    empty_hashes_3ary, Digest5, DOMAIN_FS_IN, DOMAIN_GUEST_P2, DOMAIN_LEAF, RATE, RATE_EF,
    RC_FINAL, RC_INIT, RC_INT, T, TAG_POW,
};
use crate::emu::{CHUNK_PC_INIT, CHUNK_RW_BASE};
use crate::fft::bitrev;
use crate::field::{EF, F, INV_2, P};
use crate::gkr4_logup::{GKR4_DEG, GKR4_DEG_MASKED_R0};
use crate::inner_rv32im::{
    whir_coset_shift, InnerRv32Proof, InnerWhirConfig, PubStmtBytes, MAX_PUB_IN, MAX_PUB_OUT,
};
use crate::ivc_plonk::IvcPlonkProfile;
use crate::ivc_plonk_ver::c_hash_node_statement;
use crate::ivc_stmt::{NodeStatement, DOMAIN_IVC_NODE, NODE_STMT_ELEMS};
use crate::l1_plonk::{host_checks, L1PlonkBuilder, L1PlonkTrace, Wire3, L1P_N_ROWS};
use crate::l1_plonk_l0a::{pack_pub_stmt_16, DOMAIN_IO_PUB};
use crate::rv32im_air::{
    InnerProfile, PublicStatement, C_A0, C_B0, C_DT1_HI, C_DT2_HI, C_DTD_HI, C_FIN_TS, C_FIN_VAL,
    C_F_ARITH, C_F_BIT, C_F_CTRL, C_F_DIV, C_F_MEM, C_F_MUL, C_F_SHIFT, C_HALTED, C_IMM,
    C_M_SHAMT, C_M_U8, C_M_XOR4, C_NEW_RD, C_OLD_RD, C_PAUSED, C_PC, C_R0, C_RAM_ACTIVE,
    C_RAM_ADDR, C_RAM_STEP_HI, C_RD, C_RD_NZ, C_RS1, C_RS1_VAL, C_RS2, C_S0, C_S1, C_S2, C_TS1,
    C_TS2, C_TSD, C_U0, C_USE_IMM, C_V0, C_W0, C_X0, DEG_ZC_BOOT, DOMAIN_CONT_STATE,
    DOMAIN_ELF_META, INV_16, INV_4, LOG_GROUPS, N_COLS, N_GROUPS, N_NEXT_BOOT, POW2_31, POW2_32,
    STATE_VAL_COLS, TAG_BLIND, TAG_P2_CALL, TAG_P2_IN, TAG_PUB_IN, TAG_PUB_OUT, TAG_RAM, TAG_REG,
    TAG_ROM, TAG_SHAMT, TAG_U8, TAG_XOR4,
};

// ========================================================================= Pre-allocated Constants

struct ChunkConsts {
    dom_cont_state: Wire3,
    dom_ivc_node: Wire3,
    dom_leaf_34: Wire3, // [DOMAIN_LEAF, 34, 0] (Tree 0: 32 F + 2 salt = 4 RATE=11 perms)
    dom_leaf_42: Wire3, // [DOMAIN_LEAF, 42, 0] (NodeStatement: 14 EF = 5 RATE_EF=9 perms)
    chunk_pc_init: Wire3,
    rw_base_m128: Wire3, // 0x0002_0000 - 128
    tag_reg_m_ram: Wire3, // TAG_REG - TAG_RAM (mod P)
    neg_f24: Wire3,
    neg_f3: Wire3,
    pow2_19: Wire3,
    pow2_21: Wire3,
    max_hi32: Wire3, // 2^32 - 1
    emp13_a: Wire3,
    emp13_b: Wire3,
    y_cap0_4: [Wire3; 4],
    y_cap1_9: [Wire3; 9],
}

struct Consts {
    f2: Wire3,
    neg2: Wire3,
    f3: Wire3,
    f4: Wire3,
    f6: Wire3,
    f8: Wire3,
    f16: Wire3,
    f32: Wire3,
    f64: Wire3,
    f128: Wire3,
    f255: Wire3,
    f256: Wire3,
    f511: Wire3,
    f512: Wire3,
    f1023: Wire3,
    f1024: Wire3,
    f2048: Wire3,
    f4096: Wire3,
    f8192: Wire3,
    f16384: Wire3,
    f65536: Wire3,
    f16777216: Wire3,
    pow2_11: Wire3,
    pow2_13: Wire3,
    pow2_18: Wire3,
    pow2_22: Wire3,
    pow2_23: Wire3,
    pow2_31: Wire3,
    pow2_32: Wire3,
    pow2_40: Wire3,
    u32_max: Wire3,
    u32_mask_hi24: Wire3,
    u32_mask_hi16: Wire3,
    inv2: Wire3,
    inv4: Wire3,
    inv16: Wire3,
    inv32: Wire3,
    inv64: Wire3,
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
    tag_p2_call: Wire3,
    tag_p2_in: Wire3,
    dom_io_pub: Wire3,
    dom_elf_meta: Wire3,
    dom_guest_p2: Option<Wire3>,
    f254: Option<Wire3>,
    dom_fs_012: Wire3,
    dom_fs_3: Wire3,
    dom_leaf_66: Wire3, // [DOMAIN_LEAF, 66, 0] (Tree 0: 64 F + 2 salt = 6 RATE=11 perms)
    dom_leaf_98: Wire3, // [DOMAIN_LEAF, 98, 0] (Tree 1: 32 EF + 2 salt = 11 RATE_EF=9 perms)
    tag_pow: Wire3,
    header_elems: Vec<Wire3>,
    small_f: [Wire3; 16],
    pow2_pow2: [Wire3; 5],
    pow2_small: [Wire3; 15],
    bf_rots_p5: Vec<F>, // stage_k=6 (32 pairs)
    bf_rots_p4: Vec<F>, // stage_k=5 (16 pairs)
    bf_rots_p3: Vec<F>, // stage_k=4 (8 pairs)
    bf_rots_p2: Vec<F>, // stage_k=3 (4 pairs)
    bf_rots_p1: Vec<F>, // stage_k=2 (2 pairs)
    // Boot-hash Poseidon2 round constants (154 single-use F constants packed 3-per-const3 -> 52 Wire3!)
    rc_packed: [Wire3; 52],
    // Merkle3 bottom-path constants (`path_depth = [13, 12]`, `cap_d3 = 2`)
    t_wm1: [Vec<Wire3>; 2],
    t_idx_c: [Vec<Wire3>; 2],
    t_idx_off: [Wire3; 2],
    t_p3_top: [Wire3; 2], // 3^13, 3^12
    y_cap0: [Wire3; 6],
    y_cap1: [Wire3; 8],
    emp12_a: Wire3,
    emp12_b: Wire3,
    emp14_a: Wire3,
    emp14_b: Wire3,
    // Phase 5 PoW & query bounds: (bits, 2^bits, max_hi, max_hi_w, limb_scales, opt_top_max_w_for_6limbs)
    pow_scales: Vec<(u32, Wire3, u64, Wire3, Vec<Wire3>, Option<Wire3>)>,
    max_hi_q: [Wire3; 2], // tree_h=23 (hi30: 2^30-1), tree_h=22 (hi31: 2^31-1)
    chunk_c: Option<ChunkConsts>,
}

impl Consts {
    fn new(b: &mut L1PlonkBuilder, cfg: &InnerWhirConfig) -> Self {
        let profile = cfg.profile;
        assert!(
            profile == InnerProfile::L0B_1TREE_LB9_2R
                || profile == InnerProfile::L0B_1TREE_P2
                || profile == InnerProfile::L0B_M19_ZK_P2
                || profile == InnerProfile::L0B_CHUNK_P2,
            "unsupported L0b 1-tree profile {}",
            profile.name
        );
        assert_eq!(cfg.cap_d3, 2);
        assert!(!cfg.use_rt_elf);
        let use_p2 = profile.use_p2;
        let use_chunk = profile.use_chunk;
        let geoms = profile.round_geoms();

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
                     cap_len: usize,
                     coset_inv: F|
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
            let p3_wire = b.const_f(F(p3));
            let mut y_cap = Vec::with_capacity(cap_len);
            let mut w_step = coset_inv;
            for c in 0..cap_len {
                if c == 0 && coset_inv == F::ONE {
                    y_cap.push(b.ef_x2);
                } else {
                    y_cap.push(b.const3([F::ZERO, F::ZERO, w_step]));
                }
                w_step = w_step.mul(w_cur);
            }
            (wm1, idx_c, off_wire, p3_wire, y_cap)
        };

        let coset0_inv = whir_coset_shift(profile, 0).inv();
        let coset1_inv = whir_coset_shift(profile, 1).inv();
        let cap0_len = if use_chunk { 4 } else { 6 };
        let cap1_len = if use_chunk { 9 } else { 8 };
        let (m0_w, m0_c, m0_o, p3_0, yc0) =
            mk_m3(b, geoms[0].log_n, geoms[0].merkle3_depth - 2, cap0_len, coset0_inv);
        let (m1_w, m1_c, m1_o, p3_1, yc1) =
            mk_m3(b, geoms[1].log_n, geoms[1].merkle3_depth - 2, cap1_len, coset1_inv);

        let emps = empty_hashes_3ary(15);
        let mk_dig = |b: &mut L1PlonkBuilder, d: Digest5| -> (Wire3, Wire3) {
            (b.const3([d[0], d[1], d[2]]), b.const3([d[3], d[4], F::ZERO]))
        };
        let (emp12_a, emp12_b) = mk_dig(b, emps[12]);
        let (emp14_a, emp14_b) = mk_dig(b, emps[14]);

        let header_f = cfg.header_elems();
        let header_elems: Vec<Wire3> = header_f.iter().map(|&v| b.const_f(v)).collect();

        let small_f: [Wire3; 16] = std::array::from_fn(|i| match i {
            0 => b.zero,
            1 => b.one,
            _ => b.const_f(F(i as u64)),
        });
        let pow2_pow2: [Wire3; 5] = std::array::from_fn(|i| b.const_f(F(1u64 << (1usize << i))));
        let pow2_small: [Wire3; 15] = std::array::from_fn(|i| match i {
            0 => b.one,
            1 => small_f[2],
            2 => small_f[4],
            3 => small_f[8],
            _ => b.const_f(F(1u64 << i)),
        });

        // Pack all 154 single-use boot-hash Poseidon2 constants into 52 `const3` rows (unpacked in Phase 3 -> 0 bridge rows!)
        let mut rc_flat = Vec::with_capacity(154);
        for r in 0..4 {
            for j in 0..T {
                rc_flat.push(RC_INIT[r][j]);
            }
        }
        for &r in &[0usize, 1, 3] {
            for j in 0..T {
                rc_flat.push(RC_FINAL[r][j]);
            }
        }
        for k_i in 0..13 {
            rc_flat.push(RC_INT[k_i]);
        }
        for k_i in 0..13 {
            rc_flat.push(RC_INT[13 + k_i].sub(RC_INT[k_i]));
        }
        for j in 0..T {
            rc_flat.push(RC_FINAL[2][j].sub(RC_INIT[2][j]));
        }
        debug_assert_eq!(rc_flat.len(), 154);
        let rc_packed: [Wire3; 52] = std::array::from_fn(|i| {
            let g = |idx: usize| if idx < rc_flat.len() { rc_flat[idx] } else { F::ZERO };
            b.const3([g(3 * i), g(3 * i + 1), g(3 * i + 2)])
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
                lsc.push(if l == 0 {
                    b.one
                } else if l == 1 {
                    pow2_small[11]
                } else {
                    b.const_f(F(1u64 << (11 * l)))
                });
            }
            // Critic 2 M2: For 1 <= bits <= 8 (n_limbs == 6), bound top limb (hi_limbs[5], diff_limbs[5])
            // to max_hi >> 55 so hi_recon + diff_recon can NEVER wrap mod P!
            let top_max_w = if n_limbs == 6 {
                let top_max = max_hi >> 55;
                Some(if top_max < 16 { small_f[top_max as usize] } else { b.const_f(F(top_max)) })
            } else {
                None
            };
            pow_scales.push((bits, sc, max_hi, max_hi_w, lsc, top_max_w));
        }

        let f2048 = pow2_small[11];
        let pow2_22 = b.const_f(F(1u64 << 22));
        let (y_cap0_6, y_cap1_8, chunk_c) = if use_chunk {
            let (emp13_a, emp13_b) = mk_dig(b, emps[13]);
            let cc = ChunkConsts {
                dom_cont_state: b.const_f(DOMAIN_CONT_STATE),
                dom_ivc_node: b.const_f(DOMAIN_IVC_NODE),
                dom_leaf_34: b.const3([DOMAIN_LEAF, F(34), F::ZERO]),
                dom_leaf_42: b.const3([DOMAIN_LEAF, F(NODE_STMT_ELEMS as u64), F::ZERO]),
                chunk_pc_init: b.const_f(F(CHUNK_PC_INIT as u64)),
                rw_base_m128: b.const_f(F((CHUNK_RW_BASE - 128) as u64)),
                tag_reg_m_ram: b.const_f(F(TAG_REG).sub(F(TAG_RAM))),
                neg_f24: b.const_f(F(24).neg()),
                neg_f3: b.const_f(F(3).neg()),
                pow2_19: b.const_f(F(1u64 << 19)),
                pow2_21: b.const_f(F(1u64 << 21)),
                max_hi32: b.const_f(F(0xFFFF_FFFF)),
                emp13_a,
                emp13_b,
                y_cap0_4: yc0.try_into().unwrap(),
                y_cap1_9: yc1.try_into().unwrap(),
            };
            ([b.zero; 6], [b.zero; 8], Some(cc))
        } else {
            (yc0.try_into().unwrap(), yc1.try_into().unwrap(), None)
        };

        Self {
            f2: small_f[2],
            neg2: b.const_f(F(2).neg()),
            f3: small_f[3],
            f4: small_f[4],
            f6: small_f[6],
            f8: small_f[8],
            f16: pow2_small[4],
            f32: pow2_small[5],
            f64: pow2_small[6],
            f128: pow2_small[7],
            f255: b.const_f(F(255)),
            f256: pow2_small[8],
            f511: b.const_f(F(511)),
            f512: pow2_small[9],
            f1023: b.const_f(F(1023)),
            f1024: pow2_small[10],
            f2048,
            f4096: pow2_small[12],
            f8192: pow2_small[13],
            f16384: pow2_small[14],
            f65536: b.const_f(F(65536)),
            f16777216: b.const_f(F(16777216)),
            pow2_11: f2048,
            pow2_13: pow2_small[13],
            pow2_18: b.const_f(F(1u64 << 18)),
            pow2_22,
            pow2_23: b.const_f(F(1u64 << 23)),
            pow2_31: b.const_f(F(POW2_31)),
            pow2_32: b.const_f(F(POW2_32)),
            pow2_40: b.const_f(F(1u64 << 40)),
            u32_max: b.const_f(F(0xFFFF_FFFF)),
            u32_mask_hi24: b.const_f(F(0xFFFF_FF00)),
            u32_mask_hi16: b.const_f(F(0xFFFF_0000)),
            inv2: b.const_f(F(INV_2)),
            inv4: b.const_f(F(INV_4)),
            inv16: b.const_f(F(INV_16)),
            inv32: b.const_f(F(32).inv()),
            inv64: b.const_f(F(64).inv()),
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
            tag_p2_call: small_f[TAG_P2_CALL as usize],
            tag_p2_in: small_f[TAG_P2_IN as usize],
            dom_io_pub: b.const_f(DOMAIN_IO_PUB),
            dom_elf_meta: b.const_f(DOMAIN_ELF_META),
            dom_guest_p2: if use_p2 { Some(b.const_f(DOMAIN_GUEST_P2)) } else { None },
            f254: if use_p2 { Some(b.const_f(F(254))) } else { None },
            dom_fs_012: b.const3([DOMAIN_FS_IN[0], DOMAIN_FS_IN[1], DOMAIN_FS_IN[2]]),
            dom_fs_3: b.const_f(DOMAIN_FS_IN[3]),
            dom_leaf_66: b.const3([DOMAIN_LEAF, F(66), F::ZERO]),
            dom_leaf_98: b.const3([DOMAIN_LEAF, F(98), F::ZERO]),
            tag_pow: b.const_f(TAG_POW),
            header_elems,
            small_f,
            pow2_pow2,
            pow2_small,
            bf_rots_p5: mk_bf_rots(6),
            bf_rots_p4: mk_bf_rots(5),
            bf_rots_p3: mk_bf_rots(4),
            bf_rots_p2: mk_bf_rots(3),
            bf_rots_p1: mk_bf_rots(2),
            rc_packed,
            t_wm1: [m0_w, m1_w],
            t_idx_c: [m0_c, m1_c],
            t_idx_off: [m0_o, m1_o],
            t_p3_top: [p3_0, p3_1],
            y_cap0: y_cap0_6,
            y_cap1: y_cap1_8,
            emp12_a,
            emp12_b,
            emp14_a,
            emp14_b,
            pow_scales,
            max_hi_q: [
                b.const_f(F((1u64 << 30) - 1)),
                b.const_f(F((1u64 << 31) - 1)),
            ],
            chunk_c,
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

    fn absorb_digest(&mut self, b: &mut L1PlonkBuilder, d_a: Wire3, d_b: Wire3) {
        let [d3, d4, _] = b.unpack3(d_b);
        self.absorb_ef(b, d_a);
        self.absorb_fs(b, &[d3, d4]);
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
                out.push(b.promote(ws[j]));
            }
        }
        i += 4;
    }
    out
}

fn witness_cap_slice(
    b: &mut L1PlonkBuilder,
    cap: &[Digest5],
    n: usize,
    mask110: Wire3,
) -> (Vec<Wire3>, Vec<Wire3>) {
    let mut vals = Vec::with_capacity(2 * n);
    for i in 0..n {
        let d = cap[i];
        vals.push(EF([d[0], d[1], d[2]]));
        vals.push(EF([d[3], d[4], F::ZERO]));
    }
    let ws = witness_efs_promoted(b, &vals);
    let mut ca = Vec::with_capacity(n);
    let mut cb = Vec::with_capacity(n);
    for i in 0..n {
        ca.push(ws[2 * i]);
        cb.push(b.lane_fma(ws[2 * i + 1], mask110, b.zero));
    }
    (ca, cb)
}

/// In-circuit 3-ary Davies-Meyer `compress3([ch0, ch1, ch2]) -> (out_a, out_b)` (guaranteed `out_b[2] == 0`)!
fn c_compress3(
    b: &mut L1PlonkBuilder,
    c0a: Wire3,
    c0b: Wire3,
    c1a: Wire3,
    c1b: Wire3,
    c2a: Wire3,
    c2b: Wire3,
) -> (Wire3, Wire3) {
    let [c1_0, c1_1, c1_2] = b.unpack3(c1a);
    let [c1_3, c1_4, _] = b.unpack3(c1b);
    let [c2_0, c2_1, c2_2] = b.unpack3(c2a);
    let [c2_3, c2_4, _] = b.unpack3(c2b);
    let p0 = c0a;
    let p1 = b.ef_fma(c1_0, b.ef_x2, c0b);
    let p2 = b.pack3(c1_1, c1_2, c1_3);
    let p3 = b.ef_fma(c2_0, b.ef_x, c1_4);
    let h0 = b.pack3(c2_1, c2_2, c2_3);
    let h1 = c2_4;
    b.dm_io_lo(false, [p0, p1, p2, p3]);
    b.dm_io_hi_merkle3(h0, h1, c0a, c0b);
    b.dm_permute_body();
    let (oa_raw, ob) = b.dm_add(p0, p1);
    let oa = b.promote(oa_raw);
    (oa, ob)
}

/// Fold `4` non-empty cap digests + `5` constant `empty[12]` (`9 -> 3 -> 1`, `3` `compress3` calls!).
fn c_fold_cap4_to_root(b: &mut L1PlonkBuilder, ca: &[Wire3], cb: &[Wire3], k: &Consts) -> (Wire3, Wire3) {
    debug_assert_eq!(ca.len(), 4);
    let cc = k.chunk_c.as_ref().unwrap();
    let g0 = c_compress3(b, ca[0], cb[0], ca[1], cb[1], ca[2], cb[2]);
    let g1 = c_compress3(b, ca[3], cb[3], k.emp12_a, k.emp12_b, k.emp12_a, k.emp12_b);
    c_compress3(b, g0.0, g0.1, g1.0, g1.1, cc.emp13_a, cc.emp13_b)
}

/// Fold `9` non-empty cap digests (`9 -> 3 -> 1`, `4` `compress3` calls!).
fn c_fold_cap9_to_root(b: &mut L1PlonkBuilder, ca: &[Wire3], cb: &[Wire3]) -> (Wire3, Wire3) {
    debug_assert_eq!(ca.len(), 9);
    let g0 = c_compress3(b, ca[0], cb[0], ca[1], cb[1], ca[2], cb[2]);
    let g1 = c_compress3(b, ca[3], cb[3], ca[4], cb[4], ca[5], cb[5]);
    let g2 = c_compress3(b, ca[6], cb[6], ca[7], cb[7], ca[8], cb[8]);
    c_compress3(b, g0.0, g0.1, g1.0, g1.1, g2.0, g2.1)
}

/// Fold `6` non-empty cap digests + `3` constant `empty[13]` (`9 -> 3 -> 1`, `3` `compress3` calls!).
fn c_fold_cap6_to_root(b: &mut L1PlonkBuilder, ca: &[Wire3], cb: &[Wire3], k: &Consts) -> (Wire3, Wire3) {
    debug_assert_eq!(ca.len(), 6);
    let g0 = c_compress3(b, ca[0], cb[0], ca[1], cb[1], ca[2], cb[2]);
    let g1 = c_compress3(b, ca[3], cb[3], ca[4], cb[4], ca[5], cb[5]);
    c_compress3(b, g0.0, g0.1, g1.0, g1.1, k.emp14_a, k.emp14_b)
}

/// Fold `8` non-empty cap digests + `1` constant `empty[12]` (`9 -> 3 -> 1`, `4` `compress3` calls!).
fn c_fold_cap8_to_root(b: &mut L1PlonkBuilder, ca: &[Wire3], cb: &[Wire3], k: &Consts) -> (Wire3, Wire3) {
    debug_assert_eq!(ca.len(), 8);
    let g0 = c_compress3(b, ca[0], cb[0], ca[1], cb[1], ca[2], cb[2]);
    let g1 = c_compress3(b, ca[3], cb[3], ca[4], cb[4], ca[5], cb[5]);
    let g2 = c_compress3(b, ca[6], cb[6], ca[7], cb[7], k.emp12_a, k.emp12_b);
    c_compress3(b, g0.0, g0.1, g1.0, g1.1, g2.0, g2.1)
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

fn c_eval_eq_precomp(b: &mut L1PlonkBuilder, two_x_m1: &[Wire3], om_x: &[Wire3], y: &[Wire3]) -> Wire3 {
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
    let s0 = b.promote(send[0]);
    let r_m1 = b.ef_sub(r, one);
    let t0 = b.ef_fma(neg2, s0, claim);
    let t1 = b.ef_fma(r_m1, sum_q, t0);
    b.ef_fma(t1, r, s0)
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

// ========================================================================= In-Circuit Poseidon2 EF Helpers (Boot-Hash AIR)

#[inline]
fn c_sbox7(b: &mut L1PlonkBuilder, x: Wire3) -> Wire3 {
    let x2 = b.ef_mul(x, x);
    let x4 = b.ef_mul(x2, x2);
    let x3 = b.ef_mul(x2, x);
    b.ef_mul(x4, x3)
}

fn c_apply_me(b: &mut L1PlonkBuilder, st: &mut [Wire3; T], k: &Consts) {
    for g in 0..4 {
        let base = 4 * g;
        let (x0, x1, x2, x3) = (st[base], st[base + 1], st[base + 2], st[base + 3]);
        let t01 = b.ef_add(x0, x1);
        let t23 = b.ef_add(x2, x3);
        let t0123 = b.ef_add(t01, t23);
        let t01123 = b.ef_add(t0123, x1);
        let t01233 = b.ef_add(t0123, x3);
        st[base] = b.ef_add(t01123, t01);
        st[base + 1] = b.ef_fma(x2, k.f2, t01123);
        st[base + 2] = b.ef_add(t01233, t23);
        st[base + 3] = b.ef_fma(x0, k.f2, t01233);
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

fn c_apply_mi(b: &mut L1PlonkBuilder, st: &mut [Wire3; T], k: &Consts) {
    let mut sum = st[0];
    for i in 1..T {
        sum = b.ef_add(sum, st[i]);
    }
    st[0] = b.ef_fma(st[0], k.neg2, sum);
    st[1] = b.ef_add(st[1], sum);
    for i in 2..T {
        st[i] = b.ef_fma(st[i], k.pow2_small[i - 1], sum);
    }
}

// ========================================================================= RV32IM AIR + Boot-Hash + 64-Frac Leaf

struct CircuitRowCoords {
    x0: Wire3,
    x1: Wire3,
    x2: Wire3,
    x12: Wire3,
    row_val: Wire3,
    eq_zero: Wire3,
    eq_last_exec: Wire3,
    is_exec: Wire3,
    is_exec_trans: Wire3,
    is_lo32: Wire3,
    is_ge32_exec: Wire3,
    is_lo256: Wire3,
    is_blind: Wire3,
    is_blind_gkr: Wire3,
    is_boot: Wire3,
    is_p2_io: Wire3,
    p2_s0: Wire3,
    p2_s3: Wire3,
    p2_io_0: Wire3,
    is_p2_io_trans: Wire3,
    // Multi-chunk `L0B_CHUNK_P2` selectors (all `b.zero` when `!use_chunk`, ZERO extra gates!)
    state_s0: Wire3,
    state_in_s0: Wire3,
    state_out_s0: Wire3,
    eq_first_state_in: Wire3,
    eq_last_state_in: Wire3,
    eq_first_state_out: Wire3,
    eq_last_state_out: Wire3,
    is_reg_blk: Wire3,
    blk_lo: Wire3,
    blk_hi: Wire3,
    dm_act: Wire3,
    dm_s0: Wire3,
    dm_s1: Wire3,
    dm_s2: Wire3,
    block_base: Wire3,
    io_pair_base: Wire3,
    eq_row32: Wire3,
    eq_first_boot: Wire3,
    eq_last_boot: Wire3,
    b_s0: Wire3,
    b_s1: Wire3,
    b_s2: Wire3,
    a4_val: Wire3,
    b4_val: Wire3,
    xor4_val: Wire3,
    pow2_sh_val: Wire3,
}

fn c_eval_row_coords_boot(
    b: &mut L1PlonkBuilder,
    x: &[Wire3],
    k: &Consts,
    use_p2: bool,
    is_zk: bool,
    use_chunk: bool,
) -> CircuitRowCoords {
    let l = x.len();
    debug_assert_eq!(l, if is_zk { 12 } else { 13 });
    let one = b.one;
    let mut om_x = Vec::with_capacity(l);
    for i in 0..l {
        om_x.push(b.ef_sub(one, x[i]));
    }
    let mut row_val = x[0];
    for bit in 1..l {
        row_val = b.ef_fma(x[bit], k.pow2_small[bit], row_val);
    }

    if is_zk {
        // Stage 5 Full-ZK + P2 binary-aligned 4,096-row partition (`log_rows = 12`):
        //   0..2,047     (b11=0):             EXEC (2,048 cycles)
        //   2,048..2,559 (b11=1,b10=0,b9=0):  P2 (64 × 8 rows)
        //   2,560..3,071 (b11=1,b10=0,b9=1):  B2 BLIND (256 GKR-blind + 256 scale-blind)
        //   3,072..4,095 (b11=1,b10=1):       BOOT (256 × 4 perms = 512 ROM + 512 init)
        let mut eq_lo5 = om_x[0];
        for bit in 1..5 {
            eq_lo5 = b.ef_mul(eq_lo5, om_x[bit]);
        }
        let mut eq_hi6_10 = om_x[6];
        for bit in 7..10 {
            eq_hi6_10 = b.ef_mul(eq_hi6_10, om_x[bit]);
        }
        let eq_hi6_11 = b.ef_mul(eq_hi6_10, om_x[10]);
        let eq_hi6_12 = b.ef_mul(eq_hi6_11, om_x[11]);
        let eq_lo5_hi6 = b.ef_mul(eq_lo5, eq_hi6_12);
        let eq_zero = b.ef_mul(eq_lo5_hi6, om_x[5]);
        let eq_row32 = b.ef_mul(eq_lo5_hi6, x[5]);

        let is_exec = om_x[11];
        let is_boot = b.ef_mul(x[11], x[10]);
        let b11_om10 = b.ef_mul(x[11], om_x[10]);
        let is_p2 = b.ef_mul(b11_om10, om_x[9]);
        let is_blind = b.ef_mul(b11_om10, x[9]);
        let is_blind_gkr = b.ef_mul(is_blind, om_x[8]);

        let mut x_lo10 = x[0];
        for bit in 1..10 {
            x_lo10 = b.ef_mul(x_lo10, x[bit]);
        }
        let x_lo11 = b.ef_mul(x_lo10, x[10]);
        let eq_last_exec = b.ef_mul(is_exec, x_lo11); // eq(x, 2047)
        let is_exec_trans = b.ef_sub(is_exec, eq_last_exec);

        let eq_lo6 = b.ef_mul(eq_lo5, om_x[5]);
        let eq_lo10 = b.ef_mul(eq_lo6, eq_hi6_10);
        let eq_first_boot = b.ef_mul(is_boot, eq_lo10); // eq(x, 3072)
        let eq_last_boot = b.ef_mul(is_boot, x_lo10); // eq(x, 4095)

        let is_boot_nx1 = b.ef_mul(is_boot, om_x[1]);
        let is_boot_x1 = b.ef_mul(is_boot, x[1]);
        let b_s0 = b.ef_mul(is_boot_nx1, om_x[0]);
        let b_s1 = b.ef_mul(is_boot_nx1, x[0]);
        let b_s2 = b.ef_mul(is_boot_x1, om_x[0]);

        let is_p2_perm = b.ef_mul(is_p2, om_x[2]);
        let is_p2_io = b.ef_mul(is_p2, x[2]);
        let p2p_nx1 = b.ef_mul(is_p2_perm, om_x[1]);
        let p2p_x1 = b.ef_mul(is_p2_perm, x[1]);
        let p2_s0 = b.ef_mul(p2p_nx1, om_x[0]);
        let p2_s3 = b.ef_mul(p2p_x1, x[0]);
        let p2io_nx1 = b.ef_mul(is_p2_io, om_x[1]);
        let p2io_x1 = b.ef_mul(is_p2_io, x[1]);
        let p2_io_0 = b.ef_mul(p2io_nx1, om_x[0]);
        let p2_s7 = b.ef_mul(p2io_x1, x[0]);
        let is_p2_io_trans = b.ef_sub(is_p2_io, p2_s7);

        // CRITIC FIX 1: dm_act = is_boot + is_p2_perm = x[11]*(x[10] + (1-x[10])*(1-x[9])*(1-x[2]))
        let dm_act = b.ef_add(is_boot, is_p2_perm);
        let dm_nx1 = b.ef_mul(dm_act, om_x[1]);
        let dm_x1 = b.ef_mul(dm_act, x[1]);
        let dm_s0 = b.ef_mul(dm_nx1, om_x[0]);
        let dm_s1 = b.ef_mul(dm_nx1, x[0]);
        let dm_s2 = b.ef_mul(dm_x1, om_x[0]);

        let low_g = b.ef_fma(x[1], k.f2, x[0]);
        let x2_4 = b.ef_mul(x[2], k.f4);
        let rv_m_x2 = b.ef_sub(row_val, x2_4);
        let block_base = b.ef_sub(rv_m_x2, low_g);
        let io_pair_base = b.ef_add(rv_m_x2, low_g);

        let is_lo32 = b.ef_mul(om_x[5], eq_hi6_12);
        let is_ge32_exec = b.ef_sub(is_exec, is_lo32);
        let mut is_lo256 = om_x[8];
        for bit in 9..l {
            is_lo256 = b.ef_mul(is_lo256, om_x[bit]);
        }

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
            let two_xb_m1 = b.ef_fma(xb, k.f2, b.neg_one);
            let one_m_2xb = b.ef_neg(two_xb_m1);
            let xab = b.ef_fma(xa, one_m_2xb, xb);
            xor4_val = if bit == 0 { xab } else { b.ef_fma(xab, w, xor4_val) };
        }
        let mut pow2_sh_val = one;
        for bit in 0..5 {
            let mult_m1 = b.ef_sub(k.pow2_pow2[bit], one);
            let fac = b.ef_fma(x[bit], mult_m1, one);
            pow2_sh_val = if bit == 0 { fac } else { b.ef_mul(pow2_sh_val, fac) };
        }

        return CircuitRowCoords {
            x0: x[0],
            x1: x[1],
            x2: x[2],
            x12: x[11], // top row bit for 4,096-row partition!
            row_val,
            eq_zero,
            eq_last_exec,
            is_exec,
            is_exec_trans,
            is_lo32,
            is_ge32_exec,
            is_lo256,
            is_blind,
            is_blind_gkr,
            is_boot,
            is_p2_io,
            p2_s0,
            p2_s3,
            p2_io_0,
            is_p2_io_trans,
            state_s0: b.zero,
            state_in_s0: b.zero,
            state_out_s0: b.zero,
            eq_first_state_in: b.zero,
            eq_last_state_in: b.zero,
            eq_first_state_out: b.zero,
            eq_last_state_out: b.zero,
            is_reg_blk: b.zero,
            blk_lo: b.zero,
            blk_hi: b.zero,
            dm_act,
            dm_s0,
            dm_s1,
            dm_s2,
            block_base,
            io_pair_base,
            eq_row32,
            eq_first_boot,
            eq_last_boot,
            b_s0,
            b_s1,
            b_s2,
            a4_val,
            b4_val,
            xor4_val,
            pow2_sh_val,
        };
    }

    // Share prefix products for eq_zero, eq_row32, eq_first_boot!
    let mut eq_lo5 = om_x[0];
    for bit in 1..5 {
        eq_lo5 = b.ef_mul(eq_lo5, om_x[bit]);
    }
    let mut eq_hi6 = om_x[6];
    for bit in 7..11 {
        eq_hi6 = b.ef_mul(eq_hi6, om_x[bit]);
    }
    let eq_hi6_12 = b.ef_mul(eq_hi6, om_x[11]);
    let eq_hi6_13 = b.ef_mul(eq_hi6_12, om_x[12]);
    let eq_lo5_hi6 = b.ef_mul(eq_lo5, eq_hi6_13);
    let eq_zero = b.ef_mul(eq_lo5_hi6, om_x[5]);
    let eq_row32 = b.ef_mul(eq_lo5_hi6, x[5]);

    // Non-ZK (`zk = false`): rows 6,144..8,191 = boot-hash rows
    let is_boot = b.ef_mul(x[12], x[11]);
    let is_blind_gkr = b.zero;

    let (
        is_exec,
        eq_last_exec,
        is_exec_trans,
        eq_first_boot,
        eq_last_boot,
        b_s0,
        b_s1,
        b_s2,
        is_p2_io,
        p2_s0,
        p2_s3,
        p2_io_0,
        is_p2_io_trans,
        dm_act,
        dm_s0,
        dm_s1,
        dm_s2,
        block_base,
        io_pair_base,
        state_s0,
        state_in_s0,
        state_out_s0,
        eq_first_state_in,
        eq_last_state_in,
        eq_first_state_out,
        eq_last_state_out,
        is_reg_blk,
        blk_lo,
        blk_hi,
    ) = if use_chunk {
        let t_b1 = b.ef_mul(x[12], om_x[11]);
        let t_b2 = b.ef_mul(x[10], x[9]);
        let mut x_lo7 = x[0];
        for bit in 1..7 {
            x_lo7 = b.ef_mul(x_lo7, x[bit]);
        }
        let x_78 = b.ef_mul(x[7], x[8]);
        let x_lo9 = b.ef_mul(x_lo7, x_78);
        let x_lo11 = b.ef_mul(x_lo9, t_b2);

        let eq_lo6 = b.ef_mul(eq_lo5, om_x[5]);
        let eq_lo11 = b.ef_mul(eq_lo6, eq_hi6);
        let eq_first_boot = b.ef_mul(is_boot, eq_lo11);
        let eq_last_boot = b.ef_mul(is_boot, x_lo11);

        let nx10 = b.ef_mul(om_x[1], om_x[0]);
        let b_s0 = b.ef_mul(is_boot, nx10);
        let is_boot_nx1 = b.ef_mul(is_boot, om_x[1]);
        let is_boot_x1 = b.ef_mul(is_boot, x[1]);
        let b_s1 = b.ef_mul(is_boot_nx1, x[0]);
        let b_s2 = b.ef_mul(is_boot_x1, om_x[0]);

        let is_exec = om_x[12];
        let om12_x11 = b.ef_mul(om_x[12], x[11]);
        let eq_last_exec = b.ef_mul(om12_x11, x_lo11); // eq(x, 4095)
        let is_exec_trans = b.ef_sub(is_exec, eq_last_exec);

        let is_p2 = b.ef_mul(t_b1, om_x[10]);
        let is_p2_perm = b.ef_mul(is_p2, om_x[2]);
        let is_p2_io = b.ef_mul(is_p2, x[2]);
        let p2p_x1 = b.ef_mul(is_p2_perm, x[1]);
        let p2_s0 = b.ef_mul(is_p2_perm, nx10);
        let p2_s3 = b.ef_mul(p2p_x1, x[0]);
        let p2io_x1 = b.ef_mul(is_p2_io, x[1]);
        let p2_io_0 = b.ef_mul(is_p2_io, nx10);
        let p2_s7 = b.ef_mul(p2io_x1, x[0]);
        let is_p2_io_trans = b.ef_sub(is_p2_io, p2_s7);

        let is_state = b.ef_mul(t_b1, x[10]);
        let is_state_in = b.ef_mul(is_state, om_x[9]);
        let is_state_out = b.ef_mul(is_state, x[9]);
        let state_s0 = b.ef_mul(is_state, nx10);
        let state_in_s0 = b.ef_mul(is_state_in, nx10);
        let state_out_s0 = b.ef_mul(is_state_out, nx10);

        let mut eq_lo9 = om_x[6];
        for bit in 7..9 {
            eq_lo9 = b.ef_mul(eq_lo9, om_x[bit]);
        }
        let prod_zero_9 = b.ef_mul(eq_lo6, eq_lo9);
        let eq_first_state_in = b.ef_mul(is_state_in, prod_zero_9);
        let eq_last_state_in = b.ef_mul(is_state_in, x_lo9);
        let eq_first_state_out = b.ef_mul(is_state_out, prod_zero_9);
        let eq_last_state_out = b.ef_mul(is_state_out, x_lo9);

        let blk_lo = b.ef_fma(x[3], k.f2, x[2]);
        let bh1 = b.ef_fma(x[5], k.f2, x[4]);
        let bh2 = b.ef_fma(x[6], k.f4, bh1);
        let bh3 = b.ef_fma(x[7], k.f8, bh2);
        let blk_hi = b.ef_fma(x[8], k.f16, bh3);
        let om45 = b.ef_mul(om_x[4], om_x[5]);
        let is_reg_blk = b.ef_mul(om45, eq_lo9);

        // dm_act = x12 * (1 - (1 - x11) * (1 - x10) * x2) = x12 - is_p2_io!
        let dm_act = b.ef_sub(x[12], is_p2_io);
        let dm_nx1 = b.ef_mul(dm_act, om_x[1]);
        let dm_x1 = b.ef_mul(dm_act, x[1]);
        let dm_s0 = b.ef_mul(dm_nx1, om_x[0]);
        let dm_s1 = b.ef_mul(dm_nx1, x[0]);
        let dm_s2 = b.ef_mul(dm_x1, om_x[0]);

        let low_g = b.ef_fma(x[1], k.f2, x[0]);
        let x2_4 = b.ef_mul(x[2], k.f4);
        let rv_m_x2 = b.ef_sub(row_val, x2_4);
        let block_base = b.ef_sub(rv_m_x2, low_g);
        let io_pair_base = b.ef_add(rv_m_x2, low_g);
        (
            is_exec,
            eq_last_exec,
            is_exec_trans,
            eq_first_boot,
            eq_last_boot,
            b_s0,
            b_s1,
            b_s2,
            is_p2_io,
            p2_s0,
            p2_s3,
            p2_io_0,
            is_p2_io_trans,
            dm_act,
            dm_s0,
            dm_s1,
            dm_s2,
            block_base,
            io_pair_base,
            state_s0,
            state_in_s0,
            state_out_s0,
            eq_first_state_in,
            eq_last_state_in,
            eq_first_state_out,
            eq_last_state_out,
            is_reg_blk,
            blk_lo,
            blk_hi,
        )
    } else if use_p2 {
        let t_b1 = b.ef_mul(x[12], om_x[11]);
        let t_b2 = b.ef_mul(x[10], x[9]);
        let mut x_lo7 = x[0];
        for bit in 1..7 {
            x_lo7 = b.ef_mul(x_lo7, x[bit]);
        }
        let x_78 = b.ef_mul(x[7], x[8]);
        let x_78910 = b.ef_mul(x_78, t_b2);
        let x_lo11 = b.ef_mul(x_lo7, x_78910);

        // eq_first_boot = is_boot * eq_lo5 * om_x[5] * eq_hi6
        let eq_lo6 = b.ef_mul(eq_lo5, om_x[5]);
        let eq_lo11 = b.ef_mul(eq_lo6, eq_hi6);
        let eq_first_boot = b.ef_mul(is_boot, eq_lo11);

        // eq_last_boot = is_boot * x_lo11
        let eq_last_boot = b.ef_mul(is_boot, x_lo11);

        // Sub-row boot selectors
        let is_boot_nx1 = b.ef_mul(is_boot, om_x[1]);
        let is_boot_x1 = b.ef_mul(is_boot, x[1]);
        let b_s0 = b.ef_mul(is_boot_nx1, om_x[0]);
        let b_s1 = b.ef_mul(is_boot_nx1, x[0]);
        let b_s2 = b.ef_mul(is_boot_x1, om_x[0]);

        let is_exec = om_x[12];
        let om12_x11 = b.ef_mul(om_x[12], x[11]);
        let eq_last_exec = b.ef_mul(om12_x11, x_lo11); // eq(x, 4095)
        let is_p2 = t_b1; // x[12] * (1 - x[11])
        let is_p2_perm = b.ef_mul(is_p2, om_x[2]);
        let is_p2_io = b.ef_mul(is_p2, x[2]);
        let p2p_nx1 = b.ef_mul(is_p2_perm, om_x[1]);
        let p2p_x1 = b.ef_mul(is_p2_perm, x[1]);
        let p2_s0 = b.ef_mul(p2p_nx1, om_x[0]);
        let p2_s3 = b.ef_mul(p2p_x1, x[0]);
        let p2io_nx1 = b.ef_mul(is_p2_io, om_x[1]);
        let p2io_x1 = b.ef_mul(is_p2_io, x[1]);
        let p2_io_0 = b.ef_mul(p2io_nx1, om_x[0]);
        let p2_s7 = b.ef_mul(p2io_x1, x[0]);
        let is_p2_io_trans = b.ef_sub(is_p2_io, p2_s7);
        let dm_act = b.ef_add(is_boot, is_p2_perm);
        let dm_nx1 = b.ef_mul(dm_act, om_x[1]);
        let dm_x1 = b.ef_mul(dm_act, x[1]);
        let dm_s0 = b.ef_mul(dm_nx1, om_x[0]);
        let dm_s1 = b.ef_mul(dm_nx1, x[0]);
        let dm_s2 = b.ef_mul(dm_x1, om_x[0]);
        let low_g = b.ef_fma(x[1], k.f2, x[0]);
        let x2_4 = b.ef_mul(x[2], k.f4);
        let rv_m_x2 = b.ef_sub(row_val, x2_4);
        let block_base = b.ef_sub(rv_m_x2, low_g);
        let io_pair_base = b.ef_add(rv_m_x2, low_g);
        let is_exec_trans = b.ef_sub(is_exec, eq_last_exec);
        (
            is_exec,
            eq_last_exec,
            is_exec_trans,
            eq_first_boot,
            eq_last_boot,
            b_s0,
            b_s1,
            b_s2,
            is_p2_io,
            p2_s0,
            p2_s3,
            p2_io_0,
            is_p2_io_trans,
            dm_act,
            dm_s0,
            dm_s1,
            dm_s2,
            block_base,
            io_pair_base,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
        )
    } else {
        // Exact HEAD gate emission order for bit-identical published `RT_PRE_3B_{PROD,DEV8}_HEX`!
        let is_exec = b.ef_sub(one, is_boot);
        let t_b1 = b.ef_mul(x[12], om_x[11]);
        let t_b2 = b.ef_mul(x[10], x[9]);
        let mut x_lo7 = x[0];
        for bit in 1..7 {
            x_lo7 = b.ef_mul(x_lo7, x[bit]);
        }
        let x_78 = b.ef_mul(x[7], x[8]);
        let x_78910 = b.ef_mul(x_78, t_b2);
        let x_lo11 = b.ef_mul(x_lo7, x_78910);
        let eq_last_exec = b.ef_mul(t_b1, x_lo11); // eq(x, 6143)
        let is_exec_trans = b.ef_sub(is_exec, eq_last_exec);

        let eq_lo6 = b.ef_mul(eq_lo5, om_x[5]);
        let eq_lo11 = b.ef_mul(eq_lo6, eq_hi6);
        let eq_first_boot = b.ef_mul(is_boot, eq_lo11);
        let eq_last_boot = b.ef_mul(is_boot, x_lo11);

        let is_boot_nx1 = b.ef_mul(is_boot, om_x[1]);
        let is_boot_x1 = b.ef_mul(is_boot, x[1]);
        let b_s0 = b.ef_mul(is_boot_nx1, om_x[0]);
        let b_s1 = b.ef_mul(is_boot_nx1, x[0]);
        let b_s2 = b.ef_mul(is_boot_x1, om_x[0]);
        (
            is_exec,
            eq_last_exec,
            is_exec_trans,
            eq_first_boot,
            eq_last_boot,
            b_s0,
            b_s1,
            b_s2,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            is_boot,
            b_s0,
            b_s1,
            b_s2,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
        )
    };

    // is_lo32 = om_x[5] * eq_hi6_13
    let is_lo32 = b.ef_mul(om_x[5], eq_hi6_13);
    let is_ge32_exec = b.ef_sub(is_exec, is_lo32);

    // is_lo256 = prod_{8..13} om_x[b]
    let mut is_lo256 = om_x[8];
    for bit in 9..l {
        is_lo256 = b.ef_mul(is_lo256, om_x[bit]);
    }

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
        let two_xb_m1 = b.ef_fma(xb, k.f2, b.neg_one);
        let one_m_2xb = b.ef_neg(two_xb_m1);
        let xab = b.ef_fma(xa, one_m_2xb, xb);
        xor4_val = if bit == 0 { xab } else { b.ef_fma(xab, w, xor4_val) };
    }

    let mut pow2_sh_val = one;
    for bit in 0..5 {
        let mult_m1 = b.ef_sub(k.pow2_pow2[bit], one);
        let fac = b.ef_fma(x[bit], mult_m1, one);
        pow2_sh_val = if bit == 0 { fac } else { b.ef_mul(pow2_sh_val, fac) };
    }

    CircuitRowCoords {
        x0: x[0],
        x1: x[1],
        x2: x[2],
        x12: x[12],
        row_val,
        eq_zero,
        eq_last_exec,
        is_exec,
        is_exec_trans,
        is_lo32,
        is_ge32_exec,
        is_lo256,
        is_blind: b.zero,
        is_blind_gkr,
        is_boot,
        is_p2_io,
        p2_s0,
        p2_s3,
        p2_io_0,
        is_p2_io_trans,
        state_s0,
        state_in_s0,
        state_out_s0,
        eq_first_state_in,
        eq_last_state_in,
        eq_first_state_out,
        eq_last_state_out,
        is_reg_blk,
        blk_lo,
        blk_hi,
        dm_act,
        dm_s0,
        dm_s1,
        dm_s2,
        block_base,
        io_pair_base,
        eq_row32,
        eq_first_boot,
        eq_last_boot,
        b_s0,
        b_s1,
        b_s2,
        a4_val,
        b4_val,
        xor4_val,
        pow2_sh_val,
    }
}

struct CircuitPubRow {
    is_elf_init: Wire3,
    elf_init_addr: Wire3,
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

struct CircuitChunkBoundary {
    pc_in: Wire3,
    pc_out: Wire3,
    halted_in: Wire3,
    halted_out: Wire3,
    exit_code_in: Wire3,
    exit_code_out: Wire3,
    state_in_hash: [Wire3; 5],
    state_out_hash: [Wire3; 5],
}

/// Complete `RV32IM` AIR (`forbid_trap = true`) + In-Trace `DM-GL16` Boot-Hash AIR (Section 11),
/// exact parity with `eval_rv32im_air_ext(..., forbid_trap = true, use_boot_hash = true)`!
fn c_eval_rv32im_air_l0b_boot(
    b: &mut L1PlonkBuilder,
    rc: &CircuitRowCoords,
    col: &[Wire3; N_COLS],
    next_full: &[Wire3; N_NEXT_BOOT],
    pr: &CircuitPubRow,
    pc_init: Wire3,
    exit_code: Wire3,
    elf_max_addr: Wire3,
    n_elf_init: Wire3,
    prog_hash: &[Wire3; 5],
    alpha_air: Wire3,
    k: &Consts,
    use_p2: bool,
    is_zk: bool,
    chunk_opt: Option<&CircuitChunkBoundary>,
) -> Wire3 {
    let one = b.one;
    let pc = col[C_PC];
    let halted = col[C_HALTED];
    let paused = if chunk_opt.is_some() { col[C_PAUSED] } else { b.zero };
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
    let om_hp = if chunk_opt.is_some() { b.ef_sub(om_halted, paused) } else { om_halted };
    let f_sys = b.ef_sub(om_hp, sum_f7);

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
    let next_pc = next_full[0];
    let next_halted = next_full[1];
    let next_ram_active = next_full[16];
    let next_paused = next_full[17];

    let ie = rc.is_exec;
    let iet = rc.is_exec_trans;
    let act = b.ef_mul(ie, om_hp);

    let mut c: Vec<Wire3> = Vec::with_capacity(280);

    // 1. Boundaries, Booleanity, HALT/PAUSE Freeze
    if let Some(cb) = chunk_opt {
        let pc_m_in = b.ef_sub(pc, cb.pc_in);
        let h_m_hi = b.ef_sub(halted, cb.halted_in);
        let bc_hi = c_bool_chk(b, cb.halted_in);
        let bc_ho = c_bool_chk(b, cb.halted_out);
        let eco_m_eci = b.ef_sub(cb.exit_code_out, cb.exit_code_in);
        let eq0_hi = b.ef_mul(rc.eq_zero, cb.halted_in);
        let om_ho = b.ef_sub(one, cb.halted_out);
        let eq0_omho = b.ef_mul(rc.eq_zero, om_ho);
        let pc_m_out = b.ef_sub(pc, cb.pc_out);
        let h_m_ho = b.ef_sub(halted, cb.halted_out);
        let bc_p = c_bool_chk(b, paused);
        let ie_p = b.ef_mul(ie, paused);
        let iet_p = b.ef_mul(iet, paused);
        let om_np = b.ef_sub(one, next_paused);
        let npc_m_pc_p = b.ef_sub(next_pc, pc);
        let iet_h_p = b.ef_mul(iet, halted);

        c.push(b.ef_mul(rc.eq_zero, pc_m_in));
        c.push(b.ef_mul(rc.eq_zero, h_m_hi));
        c.push(b.ef_mul(rc.eq_zero, paused));
        c.push(b.ef_mul(rc.eq_zero, bc_hi));
        c.push(b.ef_mul(rc.eq_zero, bc_ho));
        c.push(b.ef_mul(eq0_hi, eco_m_eci));
        c.push(b.ef_mul(eq0_omho, cb.exit_code_out));
        c.push(b.ef_mul(rc.eq_last_exec, om_hp));
        c.push(b.ef_mul(rc.eq_last_exec, pc_m_out));
        c.push(b.ef_mul(rc.eq_last_exec, h_m_ho));
        c.push(b.ef_mul(ie, bc_p));
        c.push(b.ef_mul(ie_p, halted));
        c.push(b.ef_mul(ie_p, sum_f7));
        c.push(b.ef_mul(iet_p, om_np));
        c.push(b.ef_mul(iet_p, npc_m_pc_p));
        c.push(b.ef_mul(iet_h_p, next_paused));
    } else {
        let pc_m_init = b.ef_sub(pc, pc_init);
        c.push(b.ef_mul(rc.eq_zero, pc_m_init));
        c.push(b.ef_mul(rc.eq_zero, halted));
        c.push(b.ef_mul(rc.eq_last_exec, om_halted));
    }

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
    let om_v0_p2 = if use_p2 { Some(b.ef_sub(one, v0)) } else { None };
    let is_halt_ecall = if let Some(om_v0) = om_v0_p2 {
        let t = b.ef_mul(is_ecall, om_u01);
        b.ef_mul(t, om_v0)
    } else {
        b.ef_mul(is_ecall, om_u01)
    };
    let t_seq = b.ef_sub(om_hp, f_ctrl);
    let is_normal_seq = b.ef_sub(t_seq, is_halt_ecall);
    let iet_nh = b.ef_mul(iet, om_hp);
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
    let u3_m_128w2 = b.ef_fma(w2, neg_f128, u3);
    let eq_u2 = b.ef_fma(u3_m_128w2, k.neg2, u2);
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
    if chunk_opt.is_some() {
        c.push(b.ef_mul(fmem_st, col[C_X0 + 3]));
        let x2_m2 = b.ef_sub(col[C_X0 + 2], k.f2);
        c.push(b.ef_mul(fmem_st, x2_m2));
    }

    // 9. Class 7: f_sys (`forbid_trap = true`: `fsys * s1 == 0`)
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
    let nrd_m_ord = if use_p2 {
        let nrd_m_ord = b.ef_sub(new_rd, old_rd);
        c.push(b.ef_mul(fsys, bc_v0));
        c.push(b.ef_mul(ffence, v0));
        let fec_v0 = b.ef_mul(fec, v0);
        c.push(b.ef_mul(fec_v0, u0));
        c.push(b.ef_mul(fec_v0, u1));
        let a7_01 = b.ef_fma(u1, k.f2, u0);
        let a7_exp = b.ef_fma(v0, k.f4, a7_01);
        let rs1_m_a7 = b.ef_sub(rs1_val, a7_exp);
        c.push(b.ef_mul(fec, rs1_m_a7));
        let ec_halt_01 = b.ef_mul(fec, om_u01);
        let ec_halt = b.ef_mul(ec_halt_01, om_v0_p2.unwrap());
        let ord_m_ec = b.ef_sub(old_rd, exit_code);
        c.push(b.ef_mul(ec_halt, ord_m_ec));
        c.push(b.ef_mul(ec_halt, nrd_m_ord));

        let ec_p2 = b.ef_mul(fsys, v0);
        let rw_m_ord = b.ef_sub(r_word, old_rd);
        let x0_4 = b.ef_mul(col[C_X0], k.f4);
        let eq_al_in = b.ef_sub(x0_4, col[C_R0]);
        let x1_4 = b.ef_mul(col[C_X0 + 1], k.f4);
        let eq_al_out = b.ef_sub(x1_4, col[C_B0]);
        let f254 = k.f254.unwrap();
        let x2_p_r3 = b.ef_add(col[C_X0 + 2], col[C_R0 + 3]);
        let eq_bnd_in = b.ef_sub(x2_p_r3, f254);
        let x3_p_b3 = b.ef_add(col[C_X0 + 3], col[C_B0 + 3]);
        let eq_bnd_out = b.ef_sub(x3_p_b3, f254);
        c.push(b.ef_mul(ec_p2, nrd_m_ord));
        c.push(b.ef_mul(ec_p2, rw_m_ord));
        c.push(b.ef_mul(ec_p2, eq_al_in));
        c.push(b.ef_mul(ec_p2, eq_al_out));
        c.push(b.ef_mul(ec_p2, eq_bnd_in));
        c.push(b.ef_mul(ec_p2, eq_bnd_out));
        if chunk_opt.is_some() {
            c.push(b.ef_mul(ec_p2, col[C_B0 + 3]));
            let b2_m2 = b.ef_sub(col[C_B0 + 2], k.f2);
            c.push(b.ef_mul(ec_p2, b2_m2));
        }
        nrd_m_ord
    } else {
        // Exact HEAD gate emission order for bit-identical published `RT_PRE_3B_{PROD,DEV8}_HEX`!
        let a7_exp = b.ef_fma(u1, k.f2, u0);
        let rs1_m_a7 = b.ef_sub(rs1_val, a7_exp);
        c.push(b.ef_mul(fec, rs1_m_a7));
        let ec_halt = b.ef_mul(fec, om_u01);
        let ord_m_ec = b.ef_sub(old_rd, exit_code);
        c.push(b.ef_mul(ec_halt, ord_m_ec));
        let nrd_m_ord = b.ef_sub(new_rd, old_rd);
        c.push(b.ef_mul(ec_halt, nrd_m_ord));
        nrd_m_ord
    };
    let fec_u3 = b.ef_mul(fec, u3);
    c.push(b.ef_mul(fec_u3, nrd_m_ord));
    if let Some(cb) = chunk_opt {
        c.push(b.ef_mul(fec_u3, cb.halted_in));
        let om_ho = b.ef_sub(one, cb.halted_out);
        c.push(b.ef_mul(fec_u3, om_ho));
    }
    let om_u0_u1 = b.ef_mul(om_u0, u1);
    let ec_wit = b.ef_mul(fec, om_u0_u1);
    c.push(b.ef_mul(ec_wit, nrd_m_rw));
    c.push(b.ef_mul(fsys, s1));

    // 10. RAM Init/Final Slot Constraints (row 32 anchor = elf_max_addr, rows 33..6,143 extra RAM)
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

    // ==================== 11. In-Trace DM-GL16 Boot-Hash Constraints (rows 6,144..8,191) ====================
    let mut rc_u = Vec::with_capacity(156);
    for &pw in &k.rc_packed {
        let [u0, u1, u2] = b.unpack3(pw);
        rc_u.push(u0);
        rc_u.push(u1);
        rc_u.push(u2);
    }
    let rc_init: [[Wire3; T]; 4] =
        std::array::from_fn(|r| std::array::from_fn(|j| rc_u[r * T + j]));
    let rc_final_0: [Wire3; T] = std::array::from_fn(|j| rc_u[64 + j]);
    let rc_final_1: [Wire3; T] = std::array::from_fn(|j| rc_u[80 + j]);
    let rc_final_3: [Wire3; T] = std::array::from_fn(|j| rc_u[96 + j]);
    let rc_int_lo: [Wire3; 13] = std::array::from_fn(|idx| rc_u[112 + idx]);
    let rc_int_diff: [Wire3; 13] = std::array::from_fn(|idx| rc_u[125 + idx]);
    let rc_f2_m_i2: [Wire3; T] = std::array::from_fn(|j| rc_u[138 + j]);

    let b_s0 = rc.b_s0;
    let dm_act = rc.dm_act;
    let dm_s0 = rc.dm_s0;
    let dm_s1 = rc.dm_s1;
    let dm_s2 = rc.dm_s2;
    let dm_s13 = b.ef_mul(dm_act, rc.x0);
    let dm_pr = b.ef_add(dm_s1, dm_s2);
    let nx0 = b.ef_sub(one, rc.x0);
    let nx1 = b.ef_sub(one, rc.x1);

    // 11a. Initial sponge state on row 6,144 (eq_first_boot) — Critic 1 Fix #1:
    // Rate lanes S[0..11] == 0; Capacity lanes S[11..16] == [DOMAIN_ELF_META, pc_init, elf_max_addr, n_elf_init, 0]
    // (or `[DOMAIN_ELF_META, CHUNK_PC_INIT, 0, 0, 1]` in chunk mode)!
    for j in 0..11 {
        c.push(b.ef_mul(rc.eq_first_boot, col[j]));
    }
    let d11 = b.ef_sub(col[11], k.dom_elf_meta);
    if chunk_opt.is_some() {
        c.push(b.ef_mul(rc.eq_first_boot, d11));
        let cc = k.chunk_c.as_ref().unwrap();
        let d12 = b.ef_sub(col[12], cc.chunk_pc_init);
        let d15 = b.ef_sub(col[15], one);
        c.push(b.ef_mul(rc.eq_first_boot, d12));
        c.push(b.ef_mul(rc.eq_first_boot, col[13]));
        c.push(b.ef_mul(rc.eq_first_boot, col[14]));
        c.push(b.ef_mul(rc.eq_first_boot, d15));
    } else {
        let d12 = b.ef_sub(col[12], pc_init);
        let d13 = b.ef_sub(col[13], elf_max_addr);
        let d14 = b.ef_sub(col[14], n_elf_init);
        c.push(b.ef_mul(rc.eq_first_boot, d11));
        c.push(b.ef_mul(rc.eq_first_boot, d12));
        c.push(b.ef_mul(rc.eq_first_boot, d13));
        c.push(b.ef_mul(rc.eq_first_boot, d14));
        c.push(b.ef_mul(rc.eq_first_boot, col[15]));
    }

    // 11b. Sub-row 0 boolean flags + inactive m_rom == 0 guards (STRICTLY on b_s0!)
    for &idx in &[32usize, 36, 40, 43] {
        let bc = c_bool_chk(b, col[idx]);
        c.push(b.ef_mul(b_s0, bc));
    }
    let om_r0a = b.ef_sub(one, col[32]);
    let bs0_nr0 = b.ef_mul(b_s0, om_r0a);
    c.push(b.ef_mul(bs0_nr0, col[46]));
    let om_r1a = b.ef_sub(one, col[36]);
    let bs0_nr1 = b.ef_mul(b_s0, om_r1a);
    c.push(b.ef_mul(bs0_nr1, col[47]));

    if let Some(cb) = chunk_opt {
        let cc = k.chunk_c.as_ref().unwrap();
        let d_ro0 = b.ef_sub(col[48], col[42]);
        let d_ro1 = b.ef_sub(col[50], col[45]);
        c.push(b.ef_mul(b_s0, d_ro0));
        c.push(b.ef_mul(b_s0, d_ro1));

        for j in 0..11 {
            c.push(b.ef_mul(rc.eq_first_state_in, col[j]));
            c.push(b.ef_mul(rc.eq_first_state_out, col[j]));
        }
        let d_dom = b.ef_sub(col[11], cc.dom_cont_state);
        let d_pci = b.ef_sub(col[12], cb.pc_in);
        let d_hi = b.ef_sub(col[13], cb.halted_in);
        let d_eci = b.ef_sub(col[14], cb.exit_code_in);
        c.push(b.ef_mul(rc.eq_first_state_in, d_dom));
        c.push(b.ef_mul(rc.eq_first_state_in, d_pci));
        c.push(b.ef_mul(rc.eq_first_state_in, d_hi));
        c.push(b.ef_mul(rc.eq_first_state_in, d_eci));
        c.push(b.ef_mul(rc.eq_first_state_in, col[15]));
        c.push(b.ef_mul(rc.eq_first_state_in, col[32]));

        let d_pco = b.ef_sub(col[12], cb.pc_out);
        let d_ho = b.ef_sub(col[13], cb.halted_out);
        let d_eco = b.ef_sub(col[14], cb.exit_code_out);
        c.push(b.ef_mul(rc.eq_first_state_out, d_dom));
        c.push(b.ef_mul(rc.eq_first_state_out, d_pco));
        c.push(b.ef_mul(rc.eq_first_state_out, d_ho));
        c.push(b.ef_mul(rc.eq_first_state_out, d_eco));
        c.push(b.ef_mul(rc.eq_first_state_out, col[15]));
        c.push(b.ef_mul(rc.eq_first_state_out, col[32]));

        for &zc in &[36usize, 40, 42, 43, 44, 45] {
            c.push(b.ef_mul(rc.state_s0, col[zc]));
        }
        for j in 0..8 {
            c.push(b.ef_mul(rc.state_in_s0, col[48 + j]));
        }
    }

    if use_p2 {
        let dom_p2 = k.dom_guest_p2.unwrap();
        let c32_m_dom = b.ef_sub(col[32], dom_p2);
        c.push(b.ef_mul(rc.p2_s0, c32_m_dom));
        for j in 33..46 {
            c.push(b.ef_mul(rc.p2_s0, col[j]));
        }
        let bc46 = c_bool_chk(b, col[46]);
        c.push(b.ef_mul(rc.p2_s0, bc46));
    }

    // 11c. Shared PR13 chain (sub 1: PR0..12, sub 2: PR13..25)
    for j in 0..T {
        let dj = b.ef_sub(col[32 + j], col[j]);
        c.push(b.ef_mul(dm_s2, dj));
    }
    let mut pr_st: [Wire3; T] = std::array::from_fn(|j| col[32 + j]);
    for r in 0..13 {
        let rc_r = b.ef_fma(rc.x1, rc_int_diff[r], rc_int_lo[r]);
        let arg = b.ef_add(pr_st[0], rc_r);
        let sb = c_sbox7(b, arg);
        let y_r = col[48 + r];
        let diff = b.ef_sub(y_r, sb);
        c.push(b.ef_mul(dm_pr, diff));
        pr_st[0] = y_r;
        c_apply_mi(b, &mut pr_st, k);
    }
    for j in 0..T {
        let dj = b.ef_sub(next_full[j], pr_st[j]);
        c.push(b.ef_mul(dm_s1, dj));
    }

    // 11d. Shared FR_A -> T0 (cols 16..32)
    let mut s0_in: [Wire3; T] = std::array::from_fn(|j| col[j]);
    let fl1 = b.ef_fma(col[36], k.f2, col[32]);
    let fl2 = b.ef_fma(col[40], k.f4, fl1);
    let flags = b.ef_fma(col[43], k.f8, fl2);
    s0_in[0] = b.ef_add(s0_in[0], flags);
    s0_in[1] = b.ef_add(s0_in[1], col[33]);
    s0_in[2] = b.ef_add(s0_in[2], col[34]);
    s0_in[3] = b.ef_add(s0_in[3], col[35]);
    s0_in[4] = b.ef_add(s0_in[4], col[37]);
    s0_in[5] = b.ef_add(s0_in[5], col[38]);
    s0_in[6] = b.ef_add(s0_in[6], col[39]);
    s0_in[7] = b.ef_add(s0_in[7], col[41]);
    s0_in[8] = b.ef_add(s0_in[8], col[42]);
    s0_in[9] = b.ef_add(s0_in[9], col[44]);
    s0_in[10] = b.ef_add(s0_in[10], col[45]);
    c_apply_me(b, &mut s0_in, k);

    let mut t_a = [b.zero; T];
    for j in 0..T {
        let a0 = b.ef_add(s0_in[j], rc_init[0][j]);
        let u0_j = c_sbox7(b, a0);
        let rc13 = b.ef_fma(rc.x1, rc_f2_m_i2[j], rc_init[2][j]);
        let a13 = b.ef_add(col[j], rc13);
        let u13_j = c_sbox7(b, a13);
        let a2 = b.ef_add(pr_st[j], rc_final_0[j]);
        let u2_j = c_sbox7(b, a2);
        let p0 = b.ef_mul(dm_s0, u0_j);
        let p1 = b.ef_fma(dm_s13, u13_j, p0);
        t_a[j] = b.ef_fma(dm_s2, u2_j, p1);
    }
    c_apply_me(b, &mut t_a, k);
    for j in 0..T {
        let lhs = b.ef_mul(dm_act, col[16 + j]);
        c.push(b.ef_sub(lhs, t_a[j]));
    }

    // 11e. Shared FR_B -> T1 / nxt / PROG_HASH_GL16 (row 8,191)
    let w00 = b.ef_mul(nx1, nx0);
    let w01 = b.ef_mul(nx1, rc.x0);
    let w10 = b.ef_mul(rc.x1, nx0);
    let w11 = b.ef_mul(rc.x1, rc.x0);
    let mut t_b = [b.zero; T];
    for j in 0..T {
        let r0 = b.ef_mul(w00, rc_init[1][j]);
        let r1 = b.ef_fma(w01, rc_init[3][j], r0);
        let r2 = b.ef_fma(w10, rc_final_1[j], r1);
        let rc_b = b.ef_fma(w11, rc_final_3[j], r2);
        let arg = b.ef_add(col[16 + j], rc_b);
        t_b[j] = c_sbox7(b, arg);
    }
    c_apply_me(b, &mut t_b, k);

    let eq_dm_end = if chunk_opt.is_some() {
        let t = b.ef_add(rc.eq_last_boot, rc.eq_last_state_in);
        b.ef_add(t, rc.eq_last_state_out)
    } else {
        rc.eq_last_boot
    };
    let dm_no_last = b.ef_sub(dm_act, eq_dm_end);
    let dm_to_nxt = b.ef_sub(dm_no_last, dm_s1);
    if use_p2 {
        let dm_to_nxt_hi = b.ef_sub(dm_to_nxt, rc.p2_s3);
        let dm_act_no_p2s3 = b.ef_sub(dm_act, rc.p2_s3);
        let dm_no_last_no_p2s3 = b.ef_sub(dm_no_last, rc.p2_s3);
        for j in 0..T {
            let p0 = b.ef_mul(dm_s1, col[32 + j]);
            if j < 4 {
                let p1 = b.ef_fma(dm_to_nxt, next_full[j], p0);
                let mut p2 = b.ef_fma(rc.eq_last_boot, prog_hash[j], p1);
                if let Some(cb) = chunk_opt {
                    p2 = b.ef_fma(rc.eq_last_state_in, cb.state_in_hash[j], p2);
                    p2 = b.ef_fma(rc.eq_last_state_out, cb.state_out_hash[j], p2);
                }
                let rhs = b.ef_mul(dm_act, t_b[j]);
                c.push(b.ef_sub(p2, rhs));
            } else if j == 4 {
                let p1 = b.ef_fma(dm_to_nxt_hi, next_full[4], p0);
                let mut p2 = b.ef_fma(rc.eq_last_boot, prog_hash[4], p1);
                if let Some(cb) = chunk_opt {
                    p2 = b.ef_fma(rc.eq_last_state_in, cb.state_in_hash[4], p2);
                    p2 = b.ef_fma(rc.eq_last_state_out, cb.state_out_hash[4], p2);
                }
                let rhs = b.ef_mul(dm_act_no_p2s3, t_b[4]);
                c.push(b.ef_sub(p2, rhs));
            } else {
                let p1 = b.ef_fma(dm_to_nxt_hi, next_full[j], p0);
                let rhs = b.ef_mul(dm_no_last_no_p2s3, t_b[j]);
                c.push(b.ef_sub(p1, rhs));
            }
        }

        // ==================== 12. P2 I/O Sub-Rows (sub = 4..7) ====================
        let is_p2_io = rc.is_p2_io;
        let is_p2_io_trans = rc.is_p2_io_trans;
        let is_active = col[11];
        let p2_io_act = b.ef_mul(is_p2_io, is_active);
        let p2_io_trans_act = b.ef_mul(is_p2_io_trans, is_active);
        let p2_io_0_act = b.ef_mul(rc.p2_io_0, is_active);

        let bc_act = c_bool_chk(b, is_active);
        c.push(b.ef_mul(is_p2_io, bc_act));
        let d_act = b.ef_sub(next_full[11], is_active);
        c.push(b.ef_mul(is_p2_io_trans, d_act));

        for j in 0..8 {
            let dj = b.ef_sub(next_full[j], col[j]);
            c.push(b.ef_mul(is_p2_io_trans, dj));
        }
        let d_in0 = b.ef_sub(next_full[8], col[8]);
        let d_in = b.ef_sub(d_in0, k.f16);
        let d_out0 = b.ef_sub(next_full[9], col[9]);
        let d_out = b.ef_sub(d_out0, k.f8);
        let d_ts = b.ef_sub(next_full[10], col[10]);
        c.push(b.ef_mul(p2_io_trans_act, d_in));
        c.push(b.ef_mul(p2_io_trans_act, d_out));
        c.push(b.ef_mul(p2_io_trans_act, d_ts));

        let dom_p2 = k.dom_guest_p2.unwrap();
        let dm0_a = b.ef_add(col[0], col[12]);
        let dm0_b = b.ef_add(dm0_a, dom_p2);
        let dm0_d = b.ef_sub(col[4], dm0_b);
        c.push(b.ef_mul(p2_io_0_act, dm0_d));
        for k_dm in 1..4 {
            let sum_k = b.ef_add(col[k_dm], col[12 + k_dm]);
            let diff_k = b.ef_sub(col[4 + k_dm], sum_k);
            c.push(b.ef_mul(p2_io_0_act, diff_k));
        }

        let s0 = b.ef_mul(w00, col[4]);
        let s1 = b.ef_fma(w01, col[5], s0);
        let s2 = b.ef_fma(w10, col[6], s1);
        let s_out_sel = b.ef_fma(w11, col[7], s2);
        let is_hi_max = col[24];
        let inv_hi = col[25];
        let hi_m_max = b.ef_sub(b_word, k.u32_max);
        let bc_hm = c_bool_chk(b, is_hi_max);
        c.push(b.ef_mul(p2_io_act, bc_hm));
        let p2_hm = b.ef_mul(p2_io_act, is_hi_max);
        c.push(b.ef_mul(p2_hm, hi_m_max));
        let om_hm = b.ef_sub(one, is_hi_max);
        let neg_om_hm = b.ef_neg(om_hm);
        let eq_inv_hi = b.ef_fma(hi_m_max, inv_hi, neg_om_hm);
        c.push(b.ef_mul(p2_io_act, eq_inv_hi));
        c.push(b.ef_mul(p2_hm, a_word));
        let recon_sout = b.ef_fma(b_word, k.pow2_32, a_word);
        let eq_sout = b.ef_sub(s_out_sel, recon_sout);
        c.push(b.ef_mul(p2_io_act, eq_sout));

        // 13. Stage 5 4-Quadrant B2 Blinding Pair A/B/C Linear Equality Guards (`is_blind_gkr`, deg <= 2, ZERO cost when !is_zk!)
        if is_zk {
            let bg = rc.is_blind_gkr;
            // Pair A (TAG_ROM): col[37..40] == col[33..36]
            let d_a0 = b.ef_sub(col[37], col[33]);
            let d_a1 = b.ef_sub(col[38], col[34]);
            let d_a2 = b.ef_sub(col[39], col[35]);
            c.push(b.ef_mul(bg, d_a0));
            c.push(b.ef_mul(bg, d_a1));
            c.push(b.ef_mul(bg, d_a2));
            // Pair B (TAG_RAM): col[44] == col[9], col[50] == col[22], col[51] == col[20]
            let d_b0 = b.ef_sub(col[44], col[9]);
            let d_b1 = b.ef_sub(col[50], col[22]);
            let d_b2 = b.ef_sub(col[51], col[20]);
            c.push(b.ef_mul(bg, d_b0));
            c.push(b.ef_mul(bg, d_b1));
            c.push(b.ef_mul(bg, d_b2));
            // Pair C (TAG_RAM): col[47] == col[9] + 4, col[48] == col[21], col[23] == a_word
            let c9_p4 = b.ef_add(col[9], k.f4);
            let d_c0 = b.ef_sub(col[47], c9_p4);
            let d_c1 = b.ef_sub(col[48], col[21]);
            let d_c2 = b.ef_sub(col[23], a_word);
            c.push(b.ef_mul(bg, d_c0));
            c.push(b.ef_mul(bg, d_c1));
            c.push(b.ef_mul(bg, d_c2));
        }
    } else {
        for j in 0..T {
            let p0 = b.ef_mul(dm_s1, col[32 + j]);
            let p1 = b.ef_fma(dm_to_nxt, next_full[j], p0);
            if j < 5 {
                let p2 = b.ef_fma(rc.eq_last_boot, prog_hash[j], p1);
                let rhs = b.ef_mul(dm_act, t_b[j]);
                c.push(b.ef_sub(p2, rhs));
            } else {
                let rhs = b.ef_mul(dm_no_last, t_b[j]);
                c.push(b.ef_sub(p1, rhs));
            }
        }
    }

    c_eval_poly_horner(b, &c, alpha_air)
}

/// Complete 64-fraction GKR-LogUp leaf (`use_boot_hash = true`, optional `use_p2` and Stage 5 `is_zk` 4-quadrant blinding!).
fn c_eval_rv32im_leaf_l0b_boot(
    b: &mut L1PlonkBuilder,
    rc: &CircuitRowCoords,
    col: &[Wire3; N_COLS],
    next_full: &[Wire3; N_NEXT_BOOT],
    pr: &CircuitPubRow,
    gp: &[Wire3; 4],
    beta: Wire3,
    r_group: &[Wire3; LOG_GROUPS],
    lambda_lu: Wire3,
    k: &Consts,
    use_p2: bool,
    is_zk: bool,
    use_chunk: bool,
) -> Wire3 {
    let one = b.one;
    let ie = rc.is_exec;
    let halted = col[C_HALTED];
    let paused = if use_chunk { col[C_PAUSED] } else { b.zero };
    let om_halted = b.ef_sub(one, halted);
    let om_hp = if use_chunk { b.ef_sub(om_halted, paused) } else { om_halted };
    let act = b.ef_mul(ie, om_hp);
    let neg_act = b.ef_neg(act);
    let not_boot = b.ef_sub(one, rc.is_boot);
    let (is_boot_or_blind, not_boot_or_blind) = if is_zk {
        let ibb = b.ef_add(rc.is_boot, rc.is_blind);
        let nbb = b.ef_sub(one, ibb);
        (ibb, nbb)
    } else {
        (rc.is_boot, not_boot)
    };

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
    let f_sys = b.ef_sub(om_hp, sum_f7);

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
    let mut ctl_reg = b.ef_fma(col[C_RD], k.pow2_13, ctl);
    ctl_reg = b.ef_fma(col[C_RS1], k.pow2_18, ctl_reg);
    ctl_reg = b.ef_fma(col[C_RS2], k.pow2_23, ctl_reg);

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

    let ram_addr_diff = b.ef_sub(next_full[17], col[C_RAM_ADDR]);
    let ram_step_q = b.ef_mul(ram_addr_diff, k.inv4);
    let ram_step_m1 = b.ef_sub(ram_step_q, one);
    let ram_step_lo = b.ef_fma(col[C_RAM_STEP_HI], neg_f256, ram_step_m1);
    let rsn_pos = b.ef_mul(pr.is_ram_step, next_full[16]);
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

    let d_fp2 = |b: &mut L1PlonkBuilder, tag: Wire3, x: Wire3| -> Wire3 {
        let fp = b.ef_fma(gp[1], x, tag);
        b.ef_sub(beta, fp)
    };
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
    let mux_boot_d = |b: &mut L1PlonkBuilder, d_exec: Wire3, d_boot: Wire3| -> Wire3 {
        let t0 = b.ef_mul(not_boot, d_exec);
        b.ef_fma(rc.is_boot, d_boot, t0)
    };
    let mux_boot_or_blind_d = |b: &mut L1PlonkBuilder, d_exec: Wire3, d_boot: Wire3| -> Wire3 {
        let t0 = b.ef_mul(not_boot_or_blind, d_exec);
        b.ef_fma(is_boot_or_blind, d_boot, t0)
    };

    let mut ps = [b.zero; N_GROUPS];
    let mut qs = [b.zero; N_GROUPS];

    // P2 helper wires (ZERO extra gates when !use_p2!)
    let (
        x12,
        nx12,
        x12_nx2,
        x12_x2,
        p2_io_act,
        p2_io_0_act,
        p2_s0_act,
        ec_p2,
        ts_r_io,
        ts_w_io,
        r_dt_lo,
        w_dt_lo,
    ) = if use_p2 {
        let x12 = rc.x12;
        let nx12 = b.ef_sub(one, x12);
        let nx2 = b.ef_sub(one, rc.x2);
        let x12_nx2 = b.ef_mul(x12, nx2);
        let x12_x2 = b.ef_mul(x12, rc.x2);
        let p2_io_act = b.ef_mul(rc.is_p2_io, col[11]);
        let p2_io_0_act = b.ef_mul(rc.p2_io_0, col[11]);
        let p2_s0_act = b.ef_mul(rc.p2_s0, col[46]);
        let ie_fsys_p2 = b.ef_mul(ie, f_sys);
        let ec_p2 = b.ef_mul(ie_fsys_p2, col[C_V0]);
        let ts_call_io = col[10];
        let ts_r_io = b.ef_add(ts_call_io, one);
        let ts_w_io = b.ef_add(ts_call_io, k.f2);
        let r_dt_lo: [Wire3; 4] = std::array::from_fn(|j| {
            let d = b.ef_sub(ts_call_io, col[16 + j]);
            b.ef_fma(col[C_X0 + j], neg_f256, d)
        });
        let w_dt_lo: [Wire3; 2] = std::array::from_fn(|j| {
            let d = b.ef_sub(ts_r_io, col[20 + j]);
            b.ef_fma(col[C_U0 + j], neg_f256, d)
        });
        (
            x12,
            nx12,
            x12_nx2,
            x12_x2,
            p2_io_act,
            p2_io_0_act,
            p2_s0_act,
            ec_p2,
            ts_r_io,
            ts_w_io,
            r_dt_lo,
            w_dt_lo,
        )
    } else {
        (
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            b.zero,
            [b.zero; 4],
            [b.zero; 2],
        )
    };
    let mux12 = |b: &mut L1PlonkBuilder, v_exec: Wire3, v_p2: Wire3| -> Wire3 {
        let diff = b.ef_sub(v_p2, v_exec);
        b.ef_fma(x12, diff, v_exec)
    };

    let (state_num, d_state) = if use_chunk {
        let cc = k.chunk_c.as_ref().unwrap();
        let sn = b.ef_sub(rc.state_in_s0, rc.state_out_s0);
        let om_reg = b.ef_sub(one, rc.is_reg_blk);
        let tag_st = b.ef_fma(rc.is_reg_blk, cc.tag_reg_m_ram, k.tag_ram);
        let b0 = b.ef_mul(om_reg, cc.rw_base_m128);
        let b1 = b.ef_fma(rc.blk_hi, k.f128, b0);
        let blo_scale = b.ef_fma(rc.is_reg_blk, cc.neg_f24, k.f32);
        let base_addr = b.ef_fma(rc.blk_lo, blo_scale, b1);
        let step_addr = b.ef_fma(rc.is_reg_blk, cc.neg_f3, k.f4);
        let ds: [Wire3; 8] = std::array::from_fn(|j| {
            let addr_j = if j == 0 {
                base_addr
            } else {
                b.ef_fma(step_addr, k.small_f[j], base_addr)
            };
            d_fp4(b, tag_st, addr_j, col[STATE_VAL_COLS[j]], col[48 + j])
        });
        (sn, ds)
    } else {
        (b.zero, [b.zero; 8])
    };

    // G0: ROM fetch + boot ROM0 supply (+ Pair A Q0 `+is_blind_gkr`) + Reg P1 read/write
    let d_g0_0 = d_fp4(b, k.tag_rom, col[C_PC], ctl_reg, col[C_IMM]);
    let d_g0_1 = d_fp4(b, k.tag_rom, col[33], col[34], col[35]);
    let d_g0_2 = d_fp4(b, k.tag_reg, col[C_RS1], col[C_RS1_VAL], col[C_TS1]);
    let d_g0_3 = d_fp4(b, k.tag_reg, col[C_RS1], col[C_RS1_VAL], ts0);
    let n_g0_1 = if is_zk {
        b.ef_fma(rc.b_s0, col[46], rc.is_blind_gkr)
    } else {
        b.ef_mul(rc.b_s0, col[46])
    };
    (ps[0], qs[0]) = c_combine4(b, [neg_act, n_g0_1, neg_act, act], [d_g0_0, d_g0_1, d_g0_2, d_g0_3]);

    // G1 (+ Pair C Q0 `+is_blind_gkr` on slot 3, OR chunk `d_state[6]`)
    let d_g1_0 = d_fp4(b, k.tag_reg, col[C_RS2], rs2_val_eff, col[C_TS2]);
    let d_g1_1 = d_fp4(b, k.tag_reg, col[C_RD], col[C_OLD_RD], col[C_TSD]);
    let d_g1_2 = d_fp4(b, k.tag_reg, col[C_RD], col[C_NEW_RD], ts2);
    let d_g1_3_ram = d_fp4(b, k.tag_ram, col[C_V0], a_word, col[C_V0 + 1]);
    let (n_g1_3, d_g1_3) = if use_chunk {
        (b.ef_add(neg_act_mem, state_num), mux12(b, d_g1_3_ram, d_state[6]))
    } else if is_zk {
        (b.ef_add(neg_act_mem, rc.is_blind_gkr), d_g1_3_ram)
    } else {
        (neg_act_mem, d_g1_3_ram)
    };
    (ps[1], qs[1]) = c_combine4(b, [neg_act, neg_act, act, n_g1_3], [d_g1_0, d_g1_1, d_g1_2, d_g1_3]);

    // G2
    let d_g2_0 = d_fp4(b, k.tag_reg, col[C_RS2], rs2_val_eff, ts1);
    let d_g2_1 = d_fp4(b, k.tag_ram, col[C_V0], r_word, ts3);
    if use_chunk {
        (ps[2], qs[2]) = c_combine4(
            b,
            [act, act_mem, state_num, state_num],
            [d_g2_0, d_g2_1, d_state[0], d_state[1]],
        );
    } else {
        let d_g2_2 = d_fp2(b, k.tag_reg, rc.row_val);
        let d_g2_3 = d_fp4(b, k.tag_reg, rc.row_val, col[C_FIN_VAL], col[C_FIN_TS]);
        let neg_lo32 = b.ef_neg(rc.is_lo32);
        (ps[2], qs[2]) = c_combine4(b, [act, act_mem, rc.is_lo32, neg_lo32], [d_g2_0, d_g2_1, d_g2_2, d_g2_3]);
    }

    // G3: Extra RAM Init (init_val == 0) + Extra RAM Final (OR chunk `d_state[2..4]`) + (P2: TAG_P2_CALL) + T_SHAMT
    if use_chunk {
        let (n_g3_2, d_g3_2) = {
            let n2 = b.ef_sub(ec_p2, p2_io_0_act);
            let d_ex = d_fp4(b, k.tag_p2_call, col[C_OLD_RD], b_word, ts0);
            let d_p2 = d_fp4(b, k.tag_p2_call, col[8], col[9], col[10]);
            (n2, mux12(b, d_ex, d_p2))
        };
        let d_g3_3 = d_fp3(b, k.tag_shamt, col[C_B0], col[C_V0]);
        (ps[3], qs[3]) = c_combine4(
            b,
            [state_num, state_num, n_g3_2, neg_act_shift],
            [d_state[2], d_state[3], d_g3_2, d_g3_3],
        );
    } else {
        let ram_slot_num = b.ef_mul(pr.is_extra_ram, col[C_RAM_ACTIVE]);
        let neg_ram_slot = b.ef_neg(ram_slot_num);
        let d_g3_0 = d_fp2(b, k.tag_ram, col[C_RAM_ADDR]);
        let d_g3_1 = d_fp4(b, k.tag_ram, col[C_RAM_ADDR], col[C_FIN_VAL], col[C_FIN_TS]);
        let (n_g3_2, d_g3_2) = if use_p2 {
            let n2 = b.ef_sub(ec_p2, p2_io_0_act);
            let d_ex = d_fp4(b, k.tag_p2_call, col[C_OLD_RD], b_word, ts0);
            let d_p2 = d_fp4(b, k.tag_p2_call, col[8], col[9], col[10]);
            (n2, mux12(b, d_ex, d_p2))
        } else {
            (
                rc.is_blind_gkr,
                d_fp4(b, k.tag_blind, col[C_A0], col[C_A0 + 1], col[C_A0 + 2]),
            )
        };
        let d_g3_3 = d_fp3(b, k.tag_shamt, col[C_B0], col[C_V0]);
        (ps[3], qs[3]) = c_combine4(
            b,
            [ram_slot_num, neg_ram_slot, n_g3_2, neg_act_shift],
            [d_g3_0, d_g3_1, d_g3_2, d_g3_3],
        );
    }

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
    let d_g5_3_dt1 = d_u8(b, dt1_lo);
    let (n_g5_3, d_g5_3) = if use_chunk {
        (b.ef_add(neg_act, state_num), mux12(b, d_g5_3_dt1, d_state[7]))
    } else {
        (neg_act, d_g5_3_dt1)
    };
    (ps[5], qs[5]) = c_combine4(b, [n_g5_0, n_g5_1, n_g5_2, n_g5_3], [d_g5_0, d_g5_1, d_g5_2, d_g5_3]);

    // G6: slot 0 muxed with boot ROM1 supply (+b_s0 * col[47] - is_blind_gkr for Pair A Q1)
    let g6_n0_base = b.ef_fma(rc.b_s0, col[47], neg_act);
    let g6_n0 = if is_zk { b.ef_sub(g6_n0_base, rc.is_blind_gkr) } else { g6_n0_base };
    let d_g6_exec = d_u8(b, col[C_DT1_HI]);
    let d_g6_boot = d_fp4(b, k.tag_rom, col[37], col[38], col[39]);
    let g6_d0 = if is_zk {
        mux_boot_or_blind_d(b, d_g6_exec, d_g6_boot)
    } else {
        mux_boot_d(b, d_g6_exec, d_g6_boot)
    };
    let neg_act_p2 = if use_p2 { b.ef_sub(neg_act, p2_io_act) } else { neg_act };
    if use_p2 {
        let v1 = mux12(b, dt2_lo, r_dt_lo[0]);
        let v2 = mux12(b, col[C_DT2_HI], r_dt_lo[1]);
        let v3 = mux12(b, dtd_lo, r_dt_lo[2]);
        let d6 = [g6_d0, d_u8(b, v1), d_u8(b, v2), d_u8(b, v3)];
        (ps[6], qs[6]) = c_combine4(b, [g6_n0, neg_act_p2, neg_act_p2, neg_act_p2], d6);
    } else {
        let d6 = [g6_d0, d_u8(b, dt2_lo), d_u8(b, col[C_DT2_HI]), d_u8(b, dtd_lo)];
        (ps[6], qs[6]) = c_combine4(b, [g6_n0, neg_act, neg_act, neg_act], d6);
    }

    // G7: slot 0 muxed with boot Init0 RAM init (+b_s0 * col[40])
    let bs0_i0 = b.ef_mul(rc.b_s0, col[40]);
    let g7_n0 = b.ef_add(neg_act, bs0_i0);
    let d_g7_exec = d_u8(b, col[C_DTD_HI]);
    let d_g7_boot = d_fp3(b, k.tag_ram, col[41], col[42]);
    let g7_d0 = mux_boot_d(b, d_g7_exec, d_g7_boot);
    let rsn_p2 = if use_p2 { b.ef_sub(ram_step_num, p2_io_act) } else { ram_step_num };
    if use_p2 {
        let neg_mem_p2 = b.ef_sub(neg_act_mem, p2_io_act);
        let v1 = mux12(b, dtm_lo, r_dt_lo[3]);
        let v2 = mux12(b, col[C_V0 + 2], w_dt_lo[0]);
        let v3 = mux12(b, ram_step_lo, w_dt_lo[1]);
        let d7 = [g7_d0, d_u8(b, v1), d_u8(b, v2), d_u8(b, v3)];
        (ps[7], qs[7]) = c_combine4(b, [g7_n0, neg_mem_p2, neg_mem_p2, rsn_p2], d7);
    } else {
        let d7 = [g7_d0, d_u8(b, dtm_lo), d_u8(b, col[C_V0 + 2]), d_u8(b, ram_step_lo)];
        (ps[7], qs[7]) = c_combine4(b, [g7_n0, neg_act_mem, neg_act_mem, ram_step_num], d7);
    }

    // G8: slot 0 muxed with boot Init0 RAM final (-b_s0 * col[40])
    let g8_n0_base = b.ef_sub(neg_act, bs0_i0);
    let g8_n0 = if use_p2 { b.ef_sub(g8_n0_base, p2_io_act) } else { g8_n0_base };
    let d_g8_exec = d_u8(b, col[C_A0]);
    let d_g8_boot = d_fp4(b, k.tag_ram, col[41], col[48], col[49]);
    let g8_d0 = mux_boot_d(b, d_g8_exec, d_g8_boot);
    let d8 = [g8_d0, d_u8(b, col[C_A0 + 1]), d_u8(b, col[C_A0 + 2]), d_u8(b, col[C_A0 + 3])];
    (ps[8], qs[8]) = c_combine4(b, [g8_n0, neg_act_p2, neg_act_p2, neg_act_p2], d8);

    // G9: slot 0 muxed with boot Init1 RAM init (+b_s0 * col[43])
    let bs0_i1 = b.ef_mul(rc.b_s0, col[43]);
    let g9_n0_base = b.ef_add(neg_act, bs0_i1);
    let g9_n0 = if use_p2 { b.ef_sub(g9_n0_base, p2_io_act) } else { g9_n0_base };
    let d_g9_exec = d_u8(b, col[C_B0]);
    let d_g9_boot = d_fp3(b, k.tag_ram, col[44], col[45]);
    let g9_d0 = mux_boot_d(b, d_g9_exec, d_g9_boot);
    let d9 = [g9_d0, d_u8(b, col[C_B0 + 1]), d_u8(b, col[C_B0 + 2]), d_u8(b, col[C_B0 + 3])];
    (ps[9], qs[9]) = c_combine4(b, [g9_n0, neg_act_p2, neg_act_p2, neg_act_p2], d9);

    // G10: slot 0 muxed with boot Init1 RAM final (-b_s0 * col[43] + is_blind_gkr for Pair B Q2)
    let g10_n0_base = b.ef_sub(neg_act, bs0_i1);
    let g10_n0 = if is_zk { b.ef_add(g10_n0_base, rc.is_blind_gkr) } else { g10_n0_base };
    let d_g10_exec = d_u8(b, col[C_R0]);
    let d_g10_boot = d_fp4(b, k.tag_ram, col[44], col[50], col[51]);
    let g10_d0 = if is_zk {
        mux_boot_or_blind_d(b, d_g10_exec, d_g10_boot)
    } else {
        mux_boot_d(b, d_g10_exec, d_g10_boot)
    };
    if use_chunk {
        let g10_n12 = b.ef_add(neg_act, state_num);
        let d_r1 = d_u8(b, col[C_R0 + 1]);
        let d_r2 = d_u8(b, col[C_R0 + 2]);
        let d10 = [
            g10_d0,
            mux12(b, d_r1, d_state[4]),
            mux12(b, d_r2, d_state[5]),
            d_u8(b, col[C_R0 + 3]),
        ];
        (ps[10], qs[10]) = c_combine4(b, [g10_n0, g10_n12, g10_n12, neg_act], d10);
    } else {
        let d10 = [g10_d0, d_u8(b, col[C_R0 + 1]), d_u8(b, col[C_R0 + 2]), d_u8(b, col[C_R0 + 3])];
        (ps[10], qs[10]) = c_combine4(b, [g10_n0, neg_act, neg_act, neg_act], d10);
    }

    // G11: x0..x3 in T_U8 (+ P2 r_dt_hi[0..4])
    let d11 = [
        d_u8(b, col[C_X0]),
        d_u8(b, col[C_X0 + 1]),
        d_u8(b, col[C_X0 + 2]),
        d_u8(b, col[C_X0 + 3]),
    ];
    (ps[11], qs[11]) = c_combine4(b, [neg_act_p2; 4], d11);

    // G12: T_XOR4 low nibbles (+ P2 p2_s0 TAG_P2_IN k=0..3 + is_p2_io TAG_RAM 4 read consumes)
    let d12_exec: [Wire3; 4] = std::array::from_fn(|i| {
        d_fp4(b, k.tag_xor4, col[C_U0 + i], col[C_V0 + i], col[C_W0 + i])
    });
    if use_p2 {
        let nb_p_s0 = b.ef_add(nb, p2_s0_act);
        let n12 = b.ef_sub(nb_p_s0, p2_io_act);
        let in_addrs = [
            col[8],
            b.ef_add(col[8], k.f4),
            b.ef_add(col[8], k.f8),
            b.ef_add(col[8], k.small_f[12]),
        ];
        let d12: [Wire3; 4] = std::array::from_fn(|j| {
            let idx_j = if j == 0 { rc.block_base } else { b.ef_add(rc.block_base, k.small_f[j]) };
            let d_s0 = d_fp4(b, k.tag_p2_in, idx_j, col[2 * j], col[2 * j + 1]);
            let d_io = d_fp4(b, k.tag_ram, in_addrs[j], col[12 + j], col[16 + j]);
            let t0 = b.ef_mul(nx12, d12_exec[j]);
            let t1 = b.ef_fma(x12_nx2, d_s0, t0);
            b.ef_fma(x12_x2, d_io, t1)
        });
        (ps[12], qs[12]) = c_combine4(b, [n12; 4], d12);

        // G13: T_XOR4 high nibbles (+ P2 p2_s0 TAG_P2_IN k=4..7 + is_p2_io TAG_RAM 4 read produces)
        let n13 = b.ef_add(nb_p_s0, p2_io_act);
        let d13: [Wire3; 4] = std::array::from_fn(|j| {
            let da = b.ef_sub(col[C_A0 + j], col[C_U0 + j]);
            let db = b.ef_sub(col[C_B0 + j], col[C_V0 + j]);
            let dx = b.ef_sub(col[C_X0 + j], col[C_W0 + j]);
            let ha = b.ef_mul(da, k.inv16);
            let hb = b.ef_mul(db, k.inv16);
            let hx = b.ef_mul(dx, k.inv16);
            let d_ex = d_fp4(b, k.tag_xor4, ha, hb, hx);
            let idx_j = b.ef_add(rc.block_base, k.small_f[4 + j]);
            let d_s0 = d_fp4(b, k.tag_p2_in, idx_j, col[8 + 2 * j], col[9 + 2 * j]);
            let d_io = d_fp4(b, k.tag_ram, in_addrs[j], col[12 + j], ts_r_io);
            let t0 = b.ef_mul(nx12, d_ex);
            let t1 = b.ef_fma(x12_nx2, d_s0, t0);
            b.ef_fma(x12_x2, d_io, t1)
        });
        (ps[13], qs[13]) = c_combine4(b, [n13; 4], d13);

        // G14: u0..u1 (+ P2 w_dt_hi[0..2]), u2..u3 (+ P2 TAG_P2_IN 2 consumes)
        let n14 = b.ef_sub(act_u, p2_io_act);
        let d14_2_p2 = d_fp4(b, k.tag_p2_in, rc.io_pair_base, col[12], col[13]);
        let io_pb1 = b.ef_add(rc.io_pair_base, one);
        let d14_3_p2 = d_fp4(b, k.tag_p2_in, io_pb1, col[14], col[15]);
        let d14_2_exec = d_u8(b, col[C_U0 + 2]);
        let d14_3_exec = d_u8(b, col[C_U0 + 3]);
        let d14 = [
            d_u8(b, col[C_U0]),
            d_u8(b, col[C_U0 + 1]),
            mux12(b, d14_2_exec, d14_2_p2),
            mux12(b, d14_3_exec, d14_3_p2),
        ];
        (ps[14], qs[14]) = c_combine4(b, [n14; 4], d14);

        // G15: P2 TAG_RAM 2 write consumes (slots 0..1) + 2 write produces (slots 2..3)
        let neg_128 = b.ef_neg(k.f128);
        let a_lo7 = b.ef_fma(col[C_W0], neg_128, col[C_A0 + 3]);
        let b_lo7 = b.ef_fma(col[C_W0 + 1], neg_128, col[C_B0 + 3]);
        let a_lo7_x2 = b.ef_mul(a_lo7, k.f2);
        let b_lo7_x2 = b.ef_mul(b_lo7, k.f2);
        let out_p4 = b.ef_add(col[9], k.f4);
        let d_wc0 = d_fp4(b, k.tag_ram, col[9], col[22], col[20]);
        let d_wc1 = d_fp4(b, k.tag_ram, out_p4, col[23], col[21]);
        let d_wp0 = d_fp4(b, k.tag_ram, col[9], a_word, ts_w_io);
        let d_wp1 = d_fp4(b, k.tag_ram, out_p4, b_word, ts_w_io);
        let n15_0 = if is_zk { b.ef_sub(rsn_p2, rc.is_blind_gkr) } else { rsn_p2 };
        let n15_1_base = b.ef_sub(act_a_msb, p2_io_act);
        let n15_1 = if is_zk { b.ef_sub(n15_1_base, rc.is_blind_gkr) } else { n15_1_base };
        let n15_2 = b.ef_add(act_b_msb, p2_io_act);
        let d15_0_exec = d_u8(b, col[C_RAM_STEP_HI]);
        let d15_1_exec = d_u8(b, a_lo7_x2);
        let d15_2_exec = d_u8(b, b_lo7_x2);
        let d15 = [
            mux12(b, d15_0_exec, d_wc0),
            mux12(b, d15_1_exec, d_wc1),
            mux12(b, d15_2_exec, d_wp0),
            d_wp1,
        ];
        (ps[15], qs[15]) = c_combine4(b, [n15_0, n15_1, n15_2, p2_io_act], d15);
    } else {
        (ps[12], qs[12]) = c_combine4(b, [nb; 4], d12_exec);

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

        // G14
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
    }

    let eq_g = c_build_eq_table(b, r_group, N_GROUPS);
    let mut acc = b.zero;
    for g in 0..N_GROUPS {
        let comb = b.ef_fma(lambda_lu, qs[g], ps[g]);
        acc = b.ef_fma(eq_g[g], comb, acc);
    }
    acc
}

// ========================================================================= Capped Merkle3 (`cap_len = 6` & `8`) + Leaf Fold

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
    (cur[0], y)
}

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

#[inline]
fn c_mux3(b: &mut L1PlonkBuilder, v0: Wire3, v1: Wire3, v2: Wire3, t1: Wire3, t2: Wire3) -> Wire3 {
    let d1 = b.ef_sub(v1, v0);
    let d2 = b.ef_sub(v2, v0);
    let m1 = b.ef_fma(t1, d1, v0);
    b.ef_fma(t2, d2, m1)
}

/// Verify `12`-step Merkle3 path + exact `Cap4` mux (`top_idx = b0 + 2*b1 ∈ 0..4`), returning `(idx_wire, y_base_inv)`.
fn c_verify_merkle3_to_cap4(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_a: &[Wire3],
    cap_bp: &[Wire3],
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_top: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    let p3_u = 531_441usize; // 3^12
    let top_idx = leaf_idx_val / p3_u;
    debug_assert!(top_idx < 4);
    let b0_v = top_idx & 1;
    let b1_v = (top_idx >> 1) & 1;
    let [w_lo_r, _, _, _] = b.witness3_batch4([
        [
            if b0_v == 1 { F::ONE } else { F::ZERO },
            if b1_v == 1 { F::ONE } else { F::ZERO },
            F::ZERO,
        ],
        [F::ZERO; 3],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let w_lo = b.promote(w_lo_r);
    b.assert_bool3(w_lo);
    let [b0_r, b1_r, _] = b.unpack3(w_lo);
    let b0 = b.promote(b0_r);
    let b1 = b.promote(b1_r);

    let top_val = b.ef_fma(b1, k.f2, b0);
    let [_, ia1, ia2] = b.unpack3(idx_acc);
    let ia12 = b.ef_add(ia1, ia2);
    let idx_lo = b.ef_add(ia12, idx_off_const);
    let idx_wire = b.ef_fma(top_val, p3_top, idx_lo);

    let da0 = b.ef_sub(cap_a[1], cap_a[0]);
    let ga0 = b.ef_fma(b0, da0, cap_a[0]);
    let da1 = b.ef_sub(cap_a[3], cap_a[2]);
    let ga1 = b.ef_fma(b0, da1, cap_a[2]);
    let ga_d = b.ef_sub(ga1, ga0);
    b.assert_ef_fma_eq(b1, ga_d, ga0, cur_a);

    let db0 = b.ef_sub(cap_bp[1], cap_bp[0]);
    let gb0 = b.ef_fma(b0, db0, cap_bp[0]);
    let db1 = b.ef_sub(cap_bp[3], cap_bp[2]);
    let gb1 = b.ef_fma(b0, db1, cap_bp[2]);
    let gb_d = b.ef_sub(gb1, gb0);
    let sel_b = b.ef_fma(b1, gb_d, gb0);
    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

/// Verify `10`-step Merkle3 path + exact `Cap9` mux (`top_idx = t0 + 3*t1 ∈ 0..9`), returning `(idx_wire, y_base_inv)`.
fn c_verify_merkle3_to_cap9(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_a: &[Wire3],
    cap_bp: &[Wire3],
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_top: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    let p3_u = 59_049usize; // 3^10
    let top_idx = leaf_idx_val / p3_u;
    debug_assert!(top_idx < 9);
    let t0 = top_idx % 3;
    let t1 = top_idx / 3;
    let [w0_r, w1_r, _, _] = b.witness3_batch4([
        [
            if t0 == 1 { F::ONE } else { F::ZERO },
            if t0 == 2 { F::ONE } else { F::ZERO },
            if t1 == 1 { F::ONE } else { F::ZERO },
        ],
        [
            if t1 == 2 { F::ONE } else { F::ZERO },
            F::ZERO,
            F::ZERO,
        ],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let w0 = b.promote(w0_r);
    let w1 = b.promote(w1_r);
    b.assert_bool3(w0);
    b.assert_bool3(w1);
    let [a1_r, a2_r, b1] = b.unpack3(w0);
    let [b2_r, _, _] = b.unpack3(w1);
    let a1 = b.promote(a1_r);
    let a2 = b.promote(a2_r);
    let b2 = b.promote(b2_r);
    b.assert_ef_fma_eq(a1, a2, b.zero, b.zero); // t0 ∈ {0,1,2}
    b.assert_ef_fma_eq(b1, b2, b.zero, b.zero); // t1 ∈ {0,1,2}

    let tv1 = b.ef_fma(a2, k.f2, a1);
    let tv2 = b.ef_fma(b1, k.f3, tv1);
    let top_val = b.ef_fma(b2, k.f6, tv2);
    let [_, ia1, ia2] = b.unpack3(idx_acc);
    let ia12 = b.ef_add(ia1, ia2);
    let idx_lo = b.ef_add(ia12, idx_off_const);
    let idx_wire = b.ef_fma(top_val, p3_top, idx_lo);

    let ga0 = c_mux3(b, cap_a[0], cap_a[1], cap_a[2], a1, a2);
    let ga1 = c_mux3(b, cap_a[3], cap_a[4], cap_a[5], a1, a2);
    let ga2 = c_mux3(b, cap_a[6], cap_a[7], cap_a[8], a1, a2);
    let sel_a = c_mux3(b, ga0, ga1, ga2, b1, b2);
    b.assert_eq(sel_a, cur_a);

    let gb0 = c_mux3(b, cap_bp[0], cap_bp[1], cap_bp[2], a1, a2);
    let gb1 = c_mux3(b, cap_bp[3], cap_bp[4], cap_bp[5], a1, a2);
    let gb2 = c_mux3(b, cap_bp[6], cap_bp[7], cap_bp[8], a1, a2);
    let sel_b = c_mux3(b, gb0, gb1, gb2, b1, b2);
    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

/// Verify `13`-step Merkle3 path + exact `Cap6` mux (`top_idx = t0 + 3*b0 ∈ 0..6`), returning `(idx_wire, y_base_inv)`.
/// Enforces ALL 15 trits (13 bottom + 2 top via `t0 ∈ {0,1,2}` and `b0 ∈ {0,1}` -> `top_idx ∈ 0..5`)!
fn c_verify_merkle3_to_cap6(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_a: &[Wire3],
    cap_bp: &[Wire3],
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_top: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    let p3_u = 1_594_323usize; // 3^13
    let top_idx = leaf_idx_val / p3_u;
    debug_assert!(top_idx < 6);
    let t_mod3 = top_idx % 3;
    let b0_v = top_idx / 3;
    let [w_lo_r, _, _, _] = b.witness3_batch4([
        [
            if t_mod3 == 1 { F::ONE } else { F::ZERO },
            if t_mod3 == 2 { F::ONE } else { F::ZERO },
            if b0_v == 1 { F::ONE } else { F::ZERO },
        ],
        [F::ZERO; 3],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let w_lo = b.promote(w_lo_r);
    b.assert_bool3(w_lo);
    let [t1_r, t2_r, b0] = b.unpack3(w_lo);
    let t1 = b.promote(t1_r);
    let t2 = b.promote(t2_r);
    b.assert_ef_fma_eq(t1, t2, b.zero, b.zero); // trit ∈ {0, 1, 2}!

    let top_a = b.ef_fma(t2, k.f2, t1);
    let top_val = b.ef_fma(b0, k.f3, top_a);
    let [_, ia1, ia2] = b.unpack3(idx_acc);
    let ia12 = b.ef_add(ia1, ia2);
    let idx_lo = b.ef_add(ia12, idx_off_const);
    let idx_wire = b.ef_fma(top_val, p3_top, idx_lo);

    let ga0 = c_mux3(b, cap_a[0], cap_a[1], cap_a[2], t1, t2);
    let ga1 = c_mux3(b, cap_a[3], cap_a[4], cap_a[5], t1, t2);
    let ga_d = b.ef_sub(ga1, ga0);
    b.assert_ef_fma_eq(b0, ga_d, ga0, cur_a);

    let gb0 = c_mux3(b, cap_bp[0], cap_bp[1], cap_bp[2], t1, t2);
    let gb1 = c_mux3(b, cap_bp[3], cap_bp[4], cap_bp[5], t1, t2);
    let gb_d = b.ef_sub(gb1, gb0);
    let sel_b = b.ef_fma(b0, gb_d, gb0);
    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

/// Verify `12`-step Merkle3 path + exact `Cap8` mux (`top_idx = t0 + 3*t1 ∈ 0..8`), returning `(idx_wire, y_base_inv)`.
/// Enforces ALL 14 trits (12 bottom + 2 top via `t0, t1 ∈ {0,1,2}` and `a2*b2 == 0` -> `top_idx ∈ 0..7`)!
fn c_verify_merkle3_to_cap8(
    b: &mut L1PlonkBuilder,
    leaf_digest_a: Wire3,
    leaf_digest_b: Wire3,
    cap_a: &[Wire3],
    cap_bp: &[Wire3],
    leaf_idx_val: usize,
    sibs: &[[Digest5; 2]],
    wm1_consts: &[Wire3],
    idx_c_consts: &[Wire3],
    idx_off_const: Wire3,
    p3_top: Wire3,
    k: &Consts,
) -> (Wire3, Wire3) {
    let (cur_a, cur_b, idx_acc, y12) = c_merkle3_bottom_path(
        b,
        leaf_digest_a,
        leaf_digest_b,
        leaf_idx_val,
        sibs,
        wm1_consts,
        idx_c_consts,
        k,
    );

    let p3_u = 531_441usize; // 3^12
    let top_idx = leaf_idx_val / p3_u;
    debug_assert!(top_idx < 8);
    let t0 = top_idx % 3;
    let t1 = top_idx / 3;
    let [w0_r, w1_r, _, _] = b.witness3_batch4([
        [
            if t0 == 1 { F::ONE } else { F::ZERO },
            if t0 == 2 { F::ONE } else { F::ZERO },
            if t1 == 1 { F::ONE } else { F::ZERO },
        ],
        [
            if t1 == 2 { F::ONE } else { F::ZERO },
            F::ZERO,
            F::ZERO,
        ],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    let w0 = b.promote(w0_r);
    let w1 = b.promote(w1_r);
    b.assert_bool3(w0);
    b.assert_bool3(w1);
    let [a1_r, a2_r, b1] = b.unpack3(w0);
    let [b2_r, _, _] = b.unpack3(w1);
    let a1 = b.promote(a1_r);
    let a2 = b.promote(a2_r);
    let b2 = b.promote(b2_r);
    b.assert_ef_fma_eq(a1, a2, b.zero, b.zero); // t0 ∈ {0,1,2}
    b.assert_ef_fma_eq(b1, b2, b.zero, b.zero); // t1 ∈ {0,1,2}
    b.assert_ef_fma_eq(a2, b2, b.zero, b.zero); // forbid top_idx == 8 (empty slot)!

    let tv1 = b.ef_fma(a2, k.f2, a1);
    let tv2 = b.ef_fma(b1, k.f3, tv1);
    let top_val = b.ef_fma(b2, k.f6, tv2);
    let [_, ia1, ia2] = b.unpack3(idx_acc);
    let ia12 = b.ef_add(ia1, ia2);
    let idx_lo = b.ef_add(ia12, idx_off_const);
    let idx_wire = b.ef_fma(top_val, p3_top, idx_lo);

    let ga0 = c_mux3(b, cap_a[0], cap_a[1], cap_a[2], a1, a2);
    let ga1 = c_mux3(b, cap_a[3], cap_a[4], cap_a[5], a1, a2);
    let ga2 = c_mux3(b, cap_a[6], cap_a[7], k.emp12_a, a1, a2);
    let sel_a = c_mux3(b, ga0, ga1, ga2, b1, b2);
    b.assert_eq(sel_a, cur_a);

    let gb0 = c_mux3(b, cap_bp[0], cap_bp[1], cap_bp[2], a1, a2);
    let gb1 = c_mux3(b, cap_bp[3], cap_bp[4], cap_bp[5], a1, a2);
    let gb2 = c_mux3(b, cap_bp[6], cap_bp[7], k.emp12_b, a1, a2);
    let sel_b = c_mux3(b, gb0, gb1, gb2, b1, b2);
    let [_, _, y_top] = b.unpack3(sel_b);
    b.assert_ef_fma_eq(y_top, b.ef_x2, cur_b, sel_b);

    let [_, y1, y2] = b.unpack3(y12);
    let y_lo = b.ef_mul(y1, y2);
    let y_base_inv = b.ef_mul(y_lo, y_top);
    (idx_wire, y_base_inv)
}

// ========================================================================= `eval_w0_rv32im` (`L0B_1TREE_LB9_2R` Non-ZK `m0 = 19` Column-LSB!)

fn c_eval_w0_l0b_boot(
    b: &mut L1PlonkBuilder,
    z: &[Wire3],
    r_zc: &[Wire3],
    r_sh: &[Wire3],
    gamma_col: Wire3,
    beta_sh: Wire3,
    eta: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    let m0 = 19usize;
    // Direct `m0 = 19` Non-ZK Column-LSB layout (`z[0..6] = col`, `z[6..19] = row`)
    let z_col = &z[0..6];
    let z_row = &z[6..m0];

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

    // NEXT_COLS_BOOT = [0..16, 60, 61]:
    //   0..16: (1-z4)(1-z5) * prod_{b=0..4} ((1-zb) + beta^{2^b}*zb)
    //   60,61: z5*z4*z3*z2*(1-z1) * beta^16 * ((1-z0) + beta*z0)
    let om_z4 = b.ef_sub(one, z_col[4]);
    let om_z5 = b.ef_sub(one, z_col[5]);
    let mut lo16 = b.ef_mul(om_z4, om_z5);
    let mut bp = beta_sh;
    let mut p0_b = one;
    for bit in 0..4 {
        let zb = z_col[bit];
        let bp_m1 = b.ef_sub(bp, one);
        let fac = b.ef_fma(zb, bp_m1, one);
        if bit == 0 {
            p0_b = fac;
        }
        lo16 = b.ef_mul(lo16, fac);
        bp = b.ef_mul(bp, bp);
    }
    let z54 = b.ef_mul(z_col[5], z_col[4]);
    let z32 = b.ef_mul(z_col[3], z_col[2]);
    let z5432 = b.ef_mul(z54, z32);
    let om_z1 = b.ef_sub(one, z_col[1]);
    let h_a = b.ef_mul(z5432, om_z1);
    let h_b = b.ef_mul(h_a, bp);
    let col_w_beta = b.ef_fma(h_b, p0_b, lo16);

    let two_zrow_m1: Vec<Wire3> = z_row.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_zrow: Vec<Wire3> = z_row.iter().map(|&zi| b.ef_sub(one, zi)).collect();
    let eq_r_z = c_eval_eq_precomp(b, &two_zrow_m1, &om_zrow, r_zc);
    let eq_rp_z = c_eval_eq_precomp(b, &two_zrow_m1, &om_zrow, r_sh);
    let t_wit1 = b.ef_mul(eq_r_z, col_w_gamma);
    let t_wit2 = b.ef_mul(eq_rp_z, col_w_beta);
    b.ef_fma(eta, t_wit2, t_wit1)
}

/// Stage 5 `4+4+4` Block-Aligned Factored `eval_w0_rv32im` for `L0B_M19_ZK_P2` (`m0 = 19`, `log_rows = 12`):
/// - `X_0 = 0` (`z[0] = 0`): `z[1..7] = col[0..6]`, `z[7..19] = row[0..12]`
/// - `X_0 = 1` (`z[0] = 1`): `addr = 1 | (lane << 1) | (0 << 3) | (d << 7) | (loc << 11) | (blk << 15)`
///   * `blk = 0`: ZC (nv=12, deg=9), `blk = 1`: SH (nv=12, deg=2),
///   * `blk = 2..=7`: GKR4 internal layers 1..=6 (loc=0 deg=9, loc=1..nv deg=5), `blk = 8`: GKR4 leaf layer 7 (deg=5),
///   * `blk = 9`: Libra §4.3 child masks `m_k[0..8]` (loc=k ∈ 0..6, d=c ∈ 0..8), subtracted from `blk = 3..=8`!
fn c_eval_w0_rv32im_zk(
    b: &mut L1PlonkBuilder,
    z: &[Wire3],
    r_zc: &[Wire3],
    r_sh: &[Wire3],
    gkr_r_scs: &[Vec<Wire3>],
    gkr_s_ws: &[[Wire3; 4]],
    gkr_lambdas: &[Wire3],
    gamma_col: Wire3,
    beta_sh: Wire3,
    eta: Wire3,
    k: &Consts,
) -> Wire3 {
    let one = b.one;
    debug_assert_eq!(z.len(), 19);
    debug_assert_eq!(r_zc.len(), 12);
    debug_assert_eq!(r_sh.len(), 12);
    debug_assert_eq!(gkr_r_scs.len(), 7);
    debug_assert_eq!(gkr_s_ws.len(), 6);
    debug_assert_eq!(gkr_lambdas.len(), 7);

    let z_col = &z[1..7];
    let z_row = &z[7..19];

    // 1. Witness half (`X_0 = 0`): exact same column weights as `c_eval_w0_l0b_boot`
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
    let om_z5 = b.ef_sub(one, z_col[4]); // 1 - z[5]
    let om_z6 = b.ef_sub(one, z_col[5]); // 1 - z[6]
    let om_z56 = b.ef_mul(om_z5, om_z6);
    let mut lo16 = om_z56;
    let mut bp = beta_sh;
    let mut p0_b = one;
    for bit in 0..4 {
        let zb = z_col[bit];
        let bp_m1 = b.ef_sub(bp, one);
        let fac = b.ef_fma(zb, bp_m1, one);
        if bit == 0 {
            p0_b = fac;
        }
        lo16 = b.ef_mul(lo16, fac);
        bp = b.ef_mul(bp, bp);
    }
    let z54 = b.ef_mul(z_col[5], z_col[4]);
    let z32 = b.ef_mul(z_col[3], z_col[2]);
    let z5432 = b.ef_mul(z54, z32);
    let om_z2 = b.ef_sub(one, z_col[1]); // 1 - z[2]
    let h_a = b.ef_mul(z5432, om_z2);
    let h_b = b.ef_mul(h_a, bp);
    let col_w_beta = b.ef_fma(h_b, p0_b, lo16);

    let two_zrow_m1: Vec<Wire3> = z_row.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_zrow: Vec<Wire3> = z_row.iter().map(|&zi| b.ef_sub(one, zi)).collect();
    let eq_r_z = c_eval_eq_precomp(b, &two_zrow_m1, &om_zrow, r_zc);
    let eq_rp_z = c_eval_eq_precomp(b, &two_zrow_m1, &om_zrow, r_sh);
    let t_wit1 = b.ef_mul(eq_r_z, col_w_gamma);
    let t_wit2 = b.ef_mul(eq_rp_z, col_w_beta);
    let wit_inner = b.ef_fma(eta, t_wit2, t_wit1);
    let om_z0 = b.ef_sub(one, z[0]);
    let wit_part = b.ef_mul(om_z0, wit_inner);

    // 2. Factored `4+4+4` Libra half (`X_0 = 1`):
    let om_z1 = b.ef_sub(one, z[1]);
    let l0 = b.ef_mul(om_z1, om_z2);
    let l1 = b.ef_mul(z[1], om_z2);
    let l2 = b.ef_mul(om_z1, z[2]);
    let lane_01 = b.ef_fma(b.ef_x, l1, l0);
    let lane_w = b.ef_fma(b.ef_x2, l2, lane_01);

    let om_z3 = b.ef_sub(one, z[3]);
    let om_z4 = b.ef_sub(one, z[4]);
    let om_z34 = b.ef_mul(om_z3, om_z4);
    let mid_zero = b.ef_mul(om_z34, om_z56);
    let z0_mid = b.ef_mul(z[0], mid_zero);
    let mask_prefix = b.ef_mul(z0_mid, lane_w);

    let eq_deg = c_build_eq_table(b, &z[7..11], 10);
    let eq_loc = c_build_eq_table(b, &z[11..15], 14);
    let eq_blk = c_build_eq_table(b, &z[15..19], 10);

    let eq_c0 = b.ef_mul(eq_loc[0], eq_deg[0]);
    let s_deg_2 = b.ef_add(eq_deg[1], eq_deg[2]);
    let s_deg_3 = b.ef_add(s_deg_2, eq_deg[3]);
    let s_deg_4 = b.ef_add(s_deg_3, eq_deg[4]);
    let s_deg_5 = b.ef_add(s_deg_4, eq_deg[5]);
    let s_deg_67 = b.ef_add(eq_deg[6], eq_deg[7]);
    let s_deg_89 = b.ef_add(eq_deg[8], eq_deg[9]);
    let s_deg_69 = b.ef_add(s_deg_67, s_deg_89);
    let s_deg_9 = b.ef_add(s_deg_5, s_deg_69);
    let eq_loc0_s69 = b.ef_mul(eq_loc[0], s_deg_69);

    // Prefix sums s_loc[nv] for nv = 1..=14
    let mut s_loc = vec![b.zero; 15];
    s_loc[1] = eq_loc[0];
    for i in 1..14 {
        s_loc[i + 1] = b.ef_add(s_loc[i], eq_loc[i]);
    }

    let eval_p_deg = |b: &mut L1PlonkBuilder, rv: Wire3, deg: usize| -> Wire3 {
        let mut acc = eq_deg[deg];
        for d in (1..deg).rev() {
            acc = b.ef_fma(acc, rv, eq_deg[d]);
        }
        b.ef_mul(acc, rv)
    };

    let eval_block = |b: &mut L1PlonkBuilder,
                      r_vec: &[Wire3],
                      deg: usize,
                      s_deg_val: Wire3|
     -> (Wire3, Wire3) {
        let nv = r_vec.len();
        let h_0 = b.ef_mul(eq_c0, k.pow2_small[nv]);
        let sl_sd = b.ef_mul(s_loc[nv], s_deg_val);
        let h_c = b.ef_fma(sl_sd, k.pow2_small[nv - 1], h_0);
        let mut v_c = eq_c0;
        for (loc, &rv) in r_vec.iter().enumerate() {
            let p_deg = eval_p_deg(b, rv, deg);
            v_c = b.ef_fma(eq_loc[loc], p_deg, v_c);
        }
        (h_c, v_c)
    };

    let eval_block_r0_deg9 = |b: &mut L1PlonkBuilder, r_vec: &[Wire3]| -> (Wire3, Wire3) {
        let nv = r_vec.len();
        let h_0 = b.ef_mul(eq_c0, k.pow2_small[nv]);
        let sl_sd = b.ef_fma(s_loc[nv], s_deg_5, eq_loc0_s69);
        let h_c = b.ef_fma(sl_sd, k.pow2_small[nv - 1], h_0);
        let p0 = eval_p_deg(b, r_vec[0], GKR4_DEG_MASKED_R0);
        let mut v_c = b.ef_fma(eq_loc[0], p0, eq_c0);
        for loc in 1..nv {
            let p_deg = eval_p_deg(b, r_vec[loc], GKR4_DEG);
            v_c = b.ef_fma(eq_loc[loc], p_deg, v_c);
        }
        (h_c, v_c)
    };

    let mut blk_terms = [b.zero; 9];
    let (h0, v0) = eval_block(b, r_zc, DEG_ZC_BOOT, s_deg_9);
    let hv0 = b.ef_fma(eta, v0, h0);
    blk_terms[0] = b.ef_mul(eq_blk[0], hv0);

    let (h1, v1) = eval_block(b, r_sh, 2, s_deg_2);
    let hv1 = b.ef_fma(eta, v1, h1);
    blk_terms[1] = b.ef_mul(eq_blk[1], hv1);

    for layer_idx in 0..7 {
        let (hk, vk) = if layer_idx < 6 {
            eval_block_r0_deg9(b, &gkr_r_scs[layer_idx])
        } else {
            eval_block(b, &gkr_r_scs[layer_idx], GKR4_DEG, s_deg_5)
        };
        let hvk = b.ef_fma(eta, vk, hk);
        let mut term = b.ef_mul(eq_blk[2 + layer_idx], hvk);
        if layer_idx >= 1 {
            // Subtract Libra §4.3 `blk=9` child-mask handoff `M_lin_{prev}` from `h_pad_{layer_idx}`!
            let prev = layer_idx - 1;
            let r0_prev = gkr_r_scs[prev][0];
            let om_r0 = b.ef_sub(one, r0_prev);
            let delta_prev = b.ef_mul(r0_prev, om_r0);
            let [w00, w10, w01, w11] = gkr_s_ws[prev];
            let ep0 = b.ef_mul(w00, eq_deg[0]);
            let ep1 = b.ef_fma(w10, eq_deg[2], ep0);
            let ep2 = b.ef_fma(w01, eq_deg[4], ep1);
            let e_p = b.ef_fma(w11, eq_deg[6], ep2);
            let eq0 = b.ef_mul(w00, eq_deg[1]);
            let eq1 = b.ef_fma(w10, eq_deg[3], eq0);
            let eq2 = b.ef_fma(w01, eq_deg[5], eq1);
            let e_q = b.ef_fma(w11, eq_deg[7], eq2);
            let e_comb = b.ef_fma(gkr_lambdas[layer_idx], e_q, e_p);
            let b9_loc = b.ef_mul(eq_blk[9], eq_loc[prev]);
            let b9_d = b.ef_mul(b9_loc, delta_prev);
            let m_term = b.ef_mul(b9_d, e_comb);
            term = b.ef_sub(term, m_term);
        }
        blk_terms[2 + layer_idx] = term;
    }

    let eta2 = b.ef_mul(eta, eta);
    let mut mask_acc = blk_terms[8];
    for blk in (0..8).rev() {
        mask_acc = b.ef_fma(mask_acc, eta2, blk_terms[blk]);
    }
    let mask_scaled = b.ef_mul(mask_acc, eta2);
    b.ef_fma(mask_prefix, mask_scaled, wit_part)
}

// ========================================================================= Top-Level `L0B_1TREE_LB9_2R -> L1_PLONK_32K` Compiler

#[derive(Clone, Debug)]
pub struct L0bL1Breakdown {
    pub total_used: usize,
    pub spare_rows: usize,
    pub after_consts: usize,
    pub after_pub_io: usize,
    pub after_transcript: usize,
    pub after_air_zc: usize,
    pub after_whir: usize,
    pub after_phase5: usize,
}

/// Compile a verified `L0B_1TREE_LB9_2R` (`8,192 × 64` RV32IM, `m0 = 19`, `130.98 b` Non-ZK Verifiable Compute)
/// proof + public statement directly into 100%-unchanged On-Chain `L1_PLONK_32K` (`32,768 × 32w + 8p`)!
pub fn build_l0b_l1_plonk_trace(
    proof: &InnerRv32Proof,
    stmt: &PublicStatement,
    cfg: &InnerWhirConfig,
) -> Result<(L1PlonkTrace, L0bL1Breakdown), String> {
    let profile = cfg.profile;
    if profile != InnerProfile::L0B_1TREE_LB9_2R
        && profile != InnerProfile::L0B_1TREE_P2
        && profile != InnerProfile::L0B_M19_ZK_P2
    {
        return Err(format!(
            "L1_PLONK_32K L0b compiler requires L0B_1TREE_LB9_2R, L0B_1TREE_P2, or L0B_M19_ZK_P2, got {}",
            profile.name
        ));
    }
    if stmt.profile != profile || cfg.use_rt_elf || cfg.cap_d3 != 2 {
        return Err("L0B_1TREE config/stmt mismatch".into());
    }
    let use_p2 = profile.use_p2;
    let is_zk = profile.is_zk();
    if proof.fold_pow_bits != cfg.fold_pow || proof.query_pow_bits != cfg.query_pow {
        return Err("L0B_1TREE_LB9_2R proof PoW config mismatch".into());
    }
    let zc_deg9_hi = proof
        .zc_sc_deg9_hi
        .as_ref()
        .ok_or("missing zc_sc_deg9_hi")?;
    let next_boot_hi = proof
        .next_eval_boot_hi
        .as_ref()
        .ok_or("missing next_eval_boot_hi")?;

    let log_rows = profile.log_rows; // 13 (3B/3B-P2) or 12 (Stage 5 ZK)
    let gkr_layers = profile.gkr4_layers(); // 8 (3B/3B-P2) or 7 (Stage 5 ZK)
    let geoms = profile.round_geoms();

    let pub_stmt = PubStmtBytes::from_statement(stmt);
    let pub_words = pack_pub_stmt_16(&pub_stmt);

    let mut b = L1PlonkBuilder::new(pub_words);

    // ==================== PHASE 0: Constants ====================
    let k = Consts::new(&mut b, cfg);
    let after_consts = b.used_rows();

    // ==================== PHASE 1: `PubStmt16` + `io_hash_gl16` + `ctx` Split + Caps ====================
    let pub_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));
    let prog_hash_w: [Wire3; 5] = std::array::from_fn(|i| pub_w[i]);
    let pc_init_w = pub_w[5];

    // Unpack `exit_code` (u32: 11 + 11 + 10 bits), `elf_max_addr` (< 2^32: 11 + 11 + 10 bits),
    // `n_elf_init` (<= max_init via MODE_U11: 1,024 for 3B/3B-P2, 512 for Stage 5 ZK), AND split `ctx[0..4]`!
    let max_init = profile.max_init() as u32;
    if host_checks() && proof.n_elf_init > max_init {
        return Err(format!("n_elf_init {} > {}", proof.n_elf_init, max_init));
    }
    let ec0 = b.witness_u11((pub_stmt.exit_code as u64) & 0x7ff);
    let ec1 = b.witness_u11(((pub_stmt.exit_code as u64) >> 11) & 0x7ff);
    let ec2 = b.witness_u11(((pub_stmt.exit_code as u64) >> 22) & 0x3ff);
    let ema0 = b.witness_u11((proof.elf_max_addr as u64) & 0x7ff);
    let ema1 = b.witness_u11(((proof.elf_max_addr as u64) >> 11) & 0x7ff);
    let ema2 = b.witness_u11(((proof.elf_max_addr as u64) >> 22) & 0x3ff);
    let n_elf_init_w = b.witness_u11(proof.n_elf_init as u64);
    let mut ctx_u11 = Vec::with_capacity(24);
    for i in 0..4 {
        let v = pub_stmt.ctx[i].0;
        if v >= (1u64 << 56) {
            return Err(format!("ctx[{}] >= 2^56", i));
        }
        let lo = v & 0xFFFF_FFFF;
        let hi = v >> 32;
        ctx_u11.push(b.witness_u11(lo & 0x7ff));
        ctx_u11.push(b.witness_u11((lo >> 11) & 0x7ff));
        ctx_u11.push(b.witness_u11((lo >> 22) & 0x3ff));
        ctx_u11.push(b.witness_u11(hi & 0x7ff));
        ctx_u11.push(b.witness_u11((hi >> 11) & 0x7ff));
        ctx_u11.push(b.witness_u11((hi >> 22) & 0x3));
    }
    let ec2_rem = b.ef_sub(k.f1023, ec2);
    let ec_lo = b.ef_fma(ec1, k.pow2_11, ec0);
    let exit_code_w = b.ef_fma(ec2, k.pow2_22, ec_lo);
    let ema2_rem = b.ef_sub(k.f1023, ema2);
    let ema_lo = b.ef_fma(ema1, k.pow2_11, ema0);
    let elf_max_addr_w = b.ef_fma(ema2, k.pow2_22, ema_lo);
    let nei_rem = b.ef_sub(if is_zk { k.f512 } else { k.f1024 }, n_elf_init_w);

    let mut ctx_words_w = [b.zero; 8];
    let mut ctx_rems = Vec::with_capacity(11);
    ctx_rems.push(ec2_rem);
    ctx_rems.push(ema2_rem);
    ctx_rems.push(nei_rem);
    for i in 0..4 {
        let base = 6 * i;
        let l0 = ctx_u11[base];
        let l1 = ctx_u11[base + 1];
        let l2 = ctx_u11[base + 2];
        let h0 = ctx_u11[base + 3];
        let h1 = ctx_u11[base + 4];
        let h2 = ctx_u11[base + 5];
        ctx_rems.push(b.ef_sub(k.f1023, l2));
        ctx_rems.push(b.ef_sub(k.f3, h2));
        let lo_a = b.ef_fma(l1, k.pow2_11, l0);
        let lo_w = b.ef_fma(l2, k.pow2_22, lo_a);
        let hi_a = b.ef_fma(h1, k.pow2_11, h0);
        let hi_w = b.ef_fma(h2, k.pow2_22, hi_a);
        b.assert_ef_fma_eq(hi_w, k.pow2_32, lo_w, pub_w[12 + i]);
        ctx_words_w[2 * i] = lo_w;
        ctx_words_w[2 * i + 1] = hi_w;
    }
    for r in ctx_rems {
        b.range_u11_check_wire(r);
    }

    // Witness `in_act[0..8]` and `out_act[0..8]`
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

    // Witness `pub_in[0..8]` + `pub_out[0..8]` and verify `io_hash_gl16 == pub_w[7..12]`
    // Critic 2 M1: For c_i == 2 (elements 22..25), pin ALL 8 trailing zero-pad lanes directly to `b.zero`!
    let mut io_elems = [F::ZERO; 25];
    io_elems[0] = DOMAIN_IO_PUB;
    for i in 0..8 {
        io_elems[1 + i] = F(pub_stmt.pub_in[i] as u64);
    }
    for i in 0..8 {
        io_elems[9 + 2 * i] = F(pub_stmt.pub_out[i].0 as u64);
        io_elems[9 + 2 * i + 1] = F(pub_stmt.pub_out[i].1 as u64);
    }
    let mut io_packed = Vec::with_capacity(3);
    for c_i in 0..2 {
        let off = c_i * 11;
        let mut ws = b.witness3_batch4([
            [io_elems[off], io_elems[off + 1], io_elems[off + 2]],
            [io_elems[off + 3], io_elems[off + 4], io_elems[off + 5]],
            [io_elems[off + 6], io_elems[off + 7], io_elems[off + 8]],
            [io_elems[off + 9], io_elems[off + 10], F::ZERO],
        ]);
        ws[1] = b.promote(ws[1]);
        ws[2] = b.promote(ws[2]);
        io_packed.push(ws);
    }
    let [io_last_0, _, _, _] = b.witness3_batch4([
        [io_elems[22], io_elems[23], io_elems[24]],
        [F::ZERO; 3],
        [F::ZERO; 3],
        [F::ZERO; 3],
    ]);
    io_packed.push([io_last_0, b.zero, b.zero, b.zero]);
    b.dm_io_hi_reset(b.zero, b.zero);
    for c_i in 0..3 {
        b.dm_io_lo(true, io_packed[c_i]);
        b.dm_permute_body();
    }
    let (io_a, io_b) = b.dm_add(b.zero, b.zero);
    let [is0, is1, is2] = b.unpack3(io_a);
    let [is3, is4, _] = b.unpack3(io_b);
    b.assert_eq(is0, pub_w[7]);
    b.assert_eq(is1, pub_w[8]);
    b.assert_eq(is2, pub_w[9]);
    b.assert_eq(is3, pub_w[10]);
    b.assert_eq(is4, pub_w[11]);

    let mut io_f = Vec::with_capacity(25);
    for c_i in 0..2 {
        for slot in 0..4 {
            let [u0, u1, u2] = b.unpack3(io_packed[c_i][slot]);
            let take = if slot < 3 { 3 } else { 2 };
            let arr = [u0, u1, u2];
            for j in 0..take {
                io_f.push(b.promote(arr[j]));
            }
        }
    }
    let [u22, u23, u24] = b.unpack3(io_last_0);
    io_f.push(b.promote(u22));
    io_f.push(b.promote(u23));
    io_f.push(b.promote(u24));
    debug_assert_eq!(io_f.len(), 25);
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

    // Witness the 2 non-empty Merkle3 caps (`cap0[6]` and `cap1[8]`) and fold up to roots (`rt0`, `rt1`)!
    let (cap0_a, cap0_b) = witness_cap_slice(&mut b, &proof.cap0, 6, k.mask110);
    let (cap1_a, cap1_b) = witness_cap_slice(&mut b, &proof.mid_caps[0], 8, k.mask110);
    let (rt0_a, rt0_b) = c_fold_cap6_to_root(&mut b, &cap0_a, &cap0_b, &k);
    let (rt1_a, rt1_b) = c_fold_cap8_to_root(&mut b, &cap1_a, &cap1_b, &k);
    let after_pub_io = b.used_rows();

    // ==================== PHASE 2: Full `Gl16Transcript` Replay ====================
    let mut tr = CircuitGl16Transcript::init(&mut b, &k);
    tr.absorb_fs(&mut b, &k.header_elems);
    tr.absorb_fs(&mut b, &pub_w[0..5]);
    tr.absorb_fs(&mut b, &[pc_init_w, exit_code_w, n_pub_in_w, n_pub_out_w]);
    tr.absorb_fs(&mut b, &pub_in_w);
    for i in 0..8 {
        tr.absorb_fs(&mut b, &[pub_out_w[i].0, pub_out_w[i].1]);
    }
    tr.absorb_fs(&mut b, &pub_w[12..16]);
    tr.absorb_digest(&mut b, rt0_a, rt0_b);
    tr.absorb_fs(&mut b, &[elf_max_addr_w, n_elf_init_w]);

    // 1. 4-ary GKR-LogUp (`8`-layer 2-ary root Non-ZK for 3B/3B-P2; `7`-layer 4-ary root + Libra ZK for Stage 5!)
    let gamma_lu = tr.squeeze_ef(&mut b, true);
    let beta_lu = tr.squeeze_ef(&mut b, true);

    // Pre-batch all 18 Libra mask wires `[h_zc, v_g_zc, h_sh, v_g_sh, h_gkr[0..7], v_gkr[0..7]]` when `is_zk`
    // (saves ~13 rows vs individual `witness_ef` calls; zero rows when `!is_zk`!).
    let (h_zc_w, v_g_zc_w, h_sh_w, v_g_sh_w, gkr_h_ws, gkr_v_ws) = if is_zk {
        let mut libra_vals = Vec::with_capacity(4 + 2 * gkr_layers);
        libra_vals.push(proof.h_zc);
        libra_vals.push(proof.v_g_zc);
        libra_vals.push(proof.h_sh);
        libra_vals.push(proof.v_g_sh);
        for l_idx in 0..gkr_layers {
            libra_vals.push(proof.gkr4.layers[l_idx].h_mask.ok_or("missing gkr h_mask")?);
        }
        for l_idx in 0..gkr_layers {
            libra_vals.push(proof.gkr4.layers[l_idx].v_mask.ok_or("missing gkr v_mask")?);
        }
        let ws = witness_efs_promoted(&mut b, &libra_vals);
        (
            ws[0],
            ws[1],
            ws[2],
            ws[3],
            ws[4..4 + gkr_layers].to_vec(),
            ws[4 + gkr_layers..4 + 2 * gkr_layers].to_vec(),
        )
    } else {
        (b.zero, b.zero, b.zero, b.zero, Vec::new(), Vec::new())
    };

    let (mut r_cur, mut p_cur, mut q_cur, mut gkr_lambda) = if is_zk {
        // Stage 5: Even `LOG_LEAVES = 16` (`root_is_4 = true`): 4 root children `[p0,q0..p3,q3]` + `inv_den0`
        let r4 = proof.gkr4.root4.ok_or("missing gkr4 root4")?;
        let root_ws = witness_efs_promoted(
            &mut b,
            &[
                proof.gkr4.pl0, proof.gkr4.ql0, proof.gkr4.pr0, proof.gkr4.qr0,
                r4[0], r4[1], r4[2], r4[3], proof.gkr4.inv_den0,
            ],
        );
        let (p0, q0, p1, q1, p2, q2, p3, q3, inv_den0) = (
            root_ws[0], root_ws[1], root_ws[2], root_ws[3],
            root_ws[4], root_ws[5], root_ws[6], root_ws[7], root_ws[8],
        );
        let (p_root, q_root) = c_combine4(&mut b, [p0, p1, p2, p3], [q0, q1, q2, q3]);
        b.assert_eq(p_root, b.zero);
        b.assert_ef_fma_eq(q_root, inv_den0, b.zero, b.one);

        tr.absorb_efs(&mut b, &[p0, q0, p1, q1, p2, q2, p3, q3]);
        let s0_0 = tr.squeeze_ef(&mut b, true);
        let s1_0 = tr.squeeze_ef(&mut b, true);
        let lam = tr.squeeze_ef(&mut b, true);

        let om0 = b.ef_sub(b.one, s0_0);
        let om1 = b.ef_sub(b.one, s1_0);
        let w00 = b.ef_mul(om0, om1);
        let w10 = b.ef_mul(s0_0, om1);
        let w01 = b.ef_mul(om0, s1_0);
        let w11 = b.ef_mul(s0_0, s1_0);

        let pc0 = b.ef_mul(w00, p0);
        let pc1 = b.ef_fma(w10, p1, pc0);
        let pc2 = b.ef_fma(w01, p2, pc1);
        let pc = b.ef_fma(w11, p3, pc2);

        let qc0 = b.ef_mul(w00, q0);
        let qc1 = b.ef_fma(w10, q1, qc0);
        let qc2 = b.ef_fma(w01, q2, qc1);
        let qc = b.ef_fma(w11, q3, qc2);
        (vec![s0_0, s1_0], pc, qc, lam)
    } else {
        let gkr_root_ws = witness_efs_promoted(
            &mut b,
            &[proof.gkr4.pl0, proof.gkr4.ql0, proof.gkr4.pr0, proof.gkr4.qr0, proof.gkr4.inv_den0],
        );
        let (pl0, ql0, pr0, qr0, inv_den0) = (
            gkr_root_ws[0], gkr_root_ws[1], gkr_root_ws[2], gkr_root_ws[3], gkr_root_ws[4],
        );
        let pl0_qr0 = b.ef_mul(pl0, qr0);
        b.assert_ef_fma_eq(pr0, ql0, pl0_qr0, b.zero);
        let den0 = b.ef_mul(ql0, qr0);
        b.assert_ef_fma_eq(den0, inv_den0, b.zero, b.one);

        tr.absorb_efs(&mut b, &[pl0, ql0, pr0, qr0]);
        let s0_0 = tr.squeeze_ef(&mut b, true);
        let lam = tr.squeeze_ef(&mut b, true);

        let pr_m_pl = b.ef_sub(pr0, pl0);
        let qr_m_ql = b.ef_sub(qr0, ql0);
        let pc = b.ef_fma(s0_0, pr_m_pl, pl0);
        let qc = b.ef_fma(s0_0, qr_m_ql, ql0);
        (vec![s0_0], pc, qc, lam)
    };
    let mut gkr_claim = b.ef_fma(gkr_lambda, q_cur, p_cur);
    let mut gkr_r_scs: Vec<Vec<Wire3>> = Vec::with_capacity(if is_zk { gkr_layers } else { 0 });
    let mut gkr_s_ws: Vec<[Wire3; 4]> = Vec::with_capacity(if is_zk { gkr_layers - 1 } else { 0 });
    let mut gkr_lambdas: Vec<Wire3> = Vec::with_capacity(if is_zk { gkr_layers } else { 0 });

    for layer_idx in 0..gkr_layers {
        let lp = &proof.gkr4.layers[layer_idx];
        let n_vars = if is_zk { 2 * (layer_idx + 1) } else { 2 * (layer_idx + 1) - 1 };
        let mask_this_layer = is_zk && layer_idx + 1 < gkr_layers;
        if is_zk {
            gkr_lambdas.push(gkr_lambda);
        }

        if is_zk {
            // Libra §4.3 Masked-Children ZK-GKR: both `g_k` and `m_{k-1}` are pre-committed in `rt0_in`,
            // so NO `rho_k` multiplier is needed (`h_pad_k = H(g_k) - M_lin_{k-1}`, `claim += h_pad_k`)!
            let hk = gkr_h_ws[layer_idx];
            tr.absorb_ef(&mut b, hk);
            gkr_claim = b.ef_add(gkr_claim, hk);
        }

        let mut flat_sc: Vec<EF> = Vec::with_capacity(n_vars * GKR4_DEG + if mask_this_layer { 4 } else { 0 });
        for round in 0..n_vars {
            flat_sc.extend_from_slice(&lp.sc_polys[round]);
            if round == 0 && mask_this_layer {
                let hi = lp.sc_r0_deg9_hi.ok_or("missing gkr4 sc_r0_deg9_hi")?;
                flat_sc.extend_from_slice(&hi);
            }
        }
        let sc_all = witness_efs_batch_fan2(&mut b, &flat_sc);
        let mut r_sc = Vec::with_capacity(n_vars);
        let mut sc_off = 0usize;
        for round in 0..n_vars {
            let deg_r = if round == 0 && mask_this_layer { GKR4_DEG_MASKED_R0 } else { GKR4_DEG };
            let send_ws = &sc_all[sc_off..sc_off + deg_r];
            sc_off += deg_r;
            tr.absorb_efs(&mut b, send_ws);
            let ri = tr.squeeze_ef(&mut b, true);
            r_sc.push(ri);
            gkr_claim = c_sc_step(&mut b, gkr_claim, send_ws, ri, k.neg2);
        }

        let ch = witness_efs_promoted(&mut b, &lp.children);
        let (p_out, q_out) = c_combine4(&mut b, [ch[0], ch[2], ch[4], ch[6]], [ch[1], ch[3], ch[5], ch[7]]);
        let eq_v = c_eval_eq(&mut b, &r_cur, &r_sc, k.f2);
        let comb_pq = b.ef_fma(gkr_lambda, q_out, p_out);
        if is_zk {
            b.assert_ef_fma_eq(eq_v, comb_pq, gkr_v_ws[layer_idx], gkr_claim);
        } else {
            b.assert_ef_fma_eq(eq_v, comb_pq, b.zero, gkr_claim);
        }

        tr.absorb_efs(&mut b, &ch);
        if is_zk {
            tr.absorb_ef(&mut b, gkr_v_ws[layer_idx]);
        }
        let s0 = tr.squeeze_ef(&mut b, true);
        let s1 = tr.squeeze_ef(&mut b, true);

        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;
        if is_zk {
            gkr_r_scs.push(r_sc);
        }

        let om0 = b.ef_sub(b.one, s0);
        let om1 = b.ef_sub(b.one, s1);
        let w00 = b.ef_mul(om0, om1);
        let w10 = b.ef_mul(s0, om1);
        let w01 = b.ef_mul(om0, s1);
        let w11 = b.ef_mul(s0, s1);
        if mask_this_layer {
            gkr_s_ws.push([w00, w10, w01, w11]);
        }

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

    // 2. Deg-9 Zerocheck (`13` rounds Non-ZK for 3B/3B-P2; `12` rounds Libra-masked ZK for Stage 5!)
    if is_zk {
        tr.absorb_ef(&mut b, h_zc_w);
    }
    let alpha_air = tr.squeeze_ef(&mut b, true);
    let mut tau = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau.push(tr.squeeze_ef(&mut b, true));
    }
    let lambda_lu = tr.squeeze_ef(&mut b, true);
    let kappa = tr.squeeze_ef(&mut b, true);
    let rho_zc_opt = if is_zk { Some(tr.squeeze_ef(&mut b, true)) } else { None };

    let leaf_target = b.ef_fma(lambda_lu, q_leaf_gkr, p_leaf_gkr);
    let mut zc_claim = if let Some(rho_zc) = rho_zc_opt {
        let kl = b.ef_mul(kappa, leaf_target);
        b.ef_fma(rho_zc, h_zc_w, kl)
    } else {
        b.ef_mul(kappa, leaf_target)
    };
    let mut flat_zc = Vec::with_capacity(log_rows * DEG_ZC_BOOT);
    for round in 0..log_rows {
        flat_zc.extend_from_slice(&proof.zc_sc[round]);
        flat_zc.push(zc_deg9_hi[round]);
    }
    let zc_sc_all = witness_efs_batch_fan2(&mut b, &flat_zc);
    let mut r_zc = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send_ws = &zc_sc_all[round * DEG_ZC_BOOT..(round + 1) * DEG_ZC_BOOT];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_zc.push(ri);
        zc_claim = c_sc_step(&mut b, zc_claim, send_ws, ri, k.neg2);
    }

    let mut next_full_vals = [EF::ZERO; N_NEXT_BOOT];
    next_full_vals[0] = proof.next_eval[0];
    next_full_vals[1] = proof.next_eval[1];
    next_full_vals[2..16].copy_from_slice(next_boot_hi);
    next_full_vals[16] = proof.next_eval[2];
    next_full_vals[17] = proof.next_eval[3];

    let col_eval: [Wire3; N_COLS] = witness_efs_promoted(&mut b, &proof.col_eval).try_into().unwrap();
    let next_full: [Wire3; N_NEXT_BOOT] = witness_efs_promoted(&mut b, &next_full_vals).try_into().unwrap();
    tr.absorb_efs(&mut b, &col_eval);
    tr.absorb_efs(&mut b, &next_full);
    if is_zk {
        tr.absorb_ef(&mut b, v_g_zc_w);
    }

    // 3. Deg-2 Shift Sumcheck (`18` shifted cols; Libra-masked when `is_zk`!)
    if is_zk {
        tr.absorb_ef(&mut b, h_sh_w);
    }
    let beta_sh = tr.squeeze_ef(&mut b, true);
    let rho_sh_opt = if is_zk { Some(tr.squeeze_ef(&mut b, true)) } else { None };

    let mut sigma_next = next_full[0];
    let mut bp = beta_sh;
    for j in 1..N_NEXT_BOOT {
        sigma_next = b.ef_fma(bp, next_full[j], sigma_next);
        if j + 1 < N_NEXT_BOOT {
            bp = b.ef_mul(bp, beta_sh);
        }
    }
    let mut sh_claim = if let Some(rho_sh) = rho_sh_opt {
        b.ef_fma(rho_sh, h_sh_w, sigma_next)
    } else {
        sigma_next
    };
    let mut flat_sh = Vec::with_capacity(log_rows * 2);
    for round in 0..log_rows {
        flat_sh.extend_from_slice(&proof.sh_sc[round]);
    }
    let sh_sc_all = witness_efs_batch_fan2(&mut b, &flat_sh);
    let mut r_sh = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send_ws = &sh_sc_all[round * 2..(round + 1) * 2];
        tr.absorb_efs(&mut b, send_ws);
        let ri = tr.squeeze_ef(&mut b, true);
        r_sh.push(ri);
        sh_claim = c_sc_step(&mut b, sh_claim, send_ws, ri, k.neg2);
    }
    let sigma_shift_raw = b.witness_ef(proof.sigma_shift);
    let sigma_shift = b.promote(sigma_shift_raw);
    tr.absorb_ef(&mut b, sigma_shift);
    if is_zk {
        tr.absorb_ef(&mut b, v_g_sh_w);
    }
    let t_shift_val = c_eval_shift_t(&mut b, &r_zc, &r_sh, k.f2);
    if let Some(rho_sh) = rho_sh_opt {
        let t_sh = b.ef_mul(t_shift_val, sigma_shift);
        b.assert_ef_fma_eq(rho_sh, v_g_sh_w, t_sh, sh_claim);
    } else {
        b.assert_ef_fma_eq(t_shift_val, sigma_shift, b.zero, sh_claim);
    }

    // 4. Initial WHIR Claim (cols + shift [+ all 18 Libra h_k/v_k terms when `is_zk` via Horner in `eta`!])
    let gamma_col = tr.squeeze_ef(&mut b, true);
    let eta = tr.squeeze_ef(&mut b, true);

    let mut col_g = [b.one; N_COLS];
    col_g[1] = gamma_col;
    for c in 2..N_COLS {
        col_g[c] = b.ef_mul(col_g[c - 1], gamma_col);
    }
    let mut sigma_loc = col_eval[0];
    for c in 1..N_COLS {
        sigma_loc = b.ef_fma(col_g[c], col_eval[c], sigma_loc);
    }
    let mut whir_claim = if is_zk {
        let mut terms = Vec::with_capacity(2 + 4 + 2 * gkr_layers);
        terms.push(sigma_loc);
        terms.push(sigma_shift);
        terms.push(h_zc_w);
        terms.push(v_g_zc_w);
        terms.push(h_sh_w);
        terms.push(v_g_sh_w);
        for l_idx in 0..gkr_layers {
            terms.push(gkr_h_ws[l_idx]);
            terms.push(gkr_v_ws[l_idx]);
        }
        c_eval_poly_horner(&mut b, &terms, eta)
    } else {
        b.ef_fma(eta, sigma_shift, sigma_loc)
    };

    // 5. 2-Round WHIR Transcript Replay (`ood = [1]`, `fin_batch_t2 = true`!)
    let mut alphas: Vec<Vec<Wire3>> = Vec::with_capacity(2);
    let mut round_sc_ws: Vec<Vec<[Wire3; 2]>> = Vec::with_capacity(2);
    let mut ood_z_w: Option<Wire3> = None;
    let mut mid_ood_y_w: Option<Wire3> = None;
    let mut q_lane_ws: Vec<Vec<Wire3>> = Vec::with_capacity(2);
    let mut gamma_ws = Vec::with_capacity(2);

    for r in 0..2 {
        let g = geoms[r];
        let mut flat_r = Vec::with_capacity(g.k * 2);
        for s in 0..g.k {
            flat_r.extend_from_slice(&proof.round_sc[r][s]);
        }
        let r_ws = witness_efs_batch_fan2(&mut b, &flat_r);
        let mut ar = Vec::with_capacity(g.k);
        let mut scr = Vec::with_capacity(g.k);
        for s in 0..g.k {
            let pair = &r_ws[2 * s..2 * s + 2];
            tr.absorb_efs(&mut b, pair);
            if s == 0 && cfg.fold_pow[r] > 0 {
                tr.check_pow(&mut b, &k, cfg.fold_pow[r], proof.round_fold_pow[r]);
            }
            ar.push(tr.squeeze_ef(&mut b, true));
            scr.push([pair[0], pair[1]]);
        }
        alphas.push(ar);
        round_sc_ws.push(scr);

        if r == 0 {
            tr.absorb_digest(&mut b, rt1_a, rt1_b);
            ood_z_w = Some(tr.squeeze_ef(&mut b, true));
            let oy_raw = b.witness_ef(proof.mid_ood_y[0]);
            let oy = b.promote(oy_raw);
            tr.absorb_ef(&mut b, oy);
            mid_ood_y_w = Some(oy);
            if cfg.query_pow[0] > 0 {
                tr.check_pow(&mut b, &k, cfg.query_pow[0], proof.round_query_pow[0]);
            }
            q_lane_ws.push(tr.squeeze_indices(&mut b, g.q));
            gamma_ws.push(tr.squeeze_ef(&mut b, true));
        }
    }
    let ood_z0 = ood_z_w.unwrap();
    let mid_ood_y0 = mid_ood_y_w.unwrap();

    let a_final_ws = witness_efs_batch_fan2(&mut b, &proof.a_final);
    tr.absorb_efs(&mut b, &a_final_ws);
    if cfg.query_pow[1] > 0 {
        tr.check_pow(&mut b, &k, cfg.query_pow[1], proof.round_query_pow[1]);
    }
    q_lane_ws.push(tr.squeeze_indices(&mut b, geoms[1].q));
    gamma_ws.push(tr.squeeze_ef(&mut b, true));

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
    b.end_sponge();
    let after_transcript = b.used_rows();

    // ==================== PHASE 3: `PubRow` (Boot-Hash O(log_rows) I/O + `ctx`) + RV32IM AIR + Boot-Hash AIR + 64-Frac Leaf ====================
    let mut gp_lu = [b.one; 4];
    gp_lu[1] = gamma_lu;
    gp_lu[2] = b.ef_mul(gamma_lu, gamma_lu);
    gp_lu[3] = b.ef_mul(gp_lu[2], gamma_lu);

    let rc = c_eval_row_coords_boot(&mut b, &r_zc, &k, use_p2, is_zk, false);
    let is_elf_init = rc.eq_row32;
    let elf_init_addr = elf_max_addr_w;
    let is_extra_ram = b.ef_sub(rc.is_ge32_exec, rc.eq_row32);
    let is_ram_step = b.ef_sub(rc.is_ge32_exec, rc.eq_last_exec);

    // Bounded I/O + `SYSCALL_READ_CTX` rows (`0..16` and `32..40`)
    let eq_lo4 = c_build_eq_table(&mut b, &r_zc[0..4], 16);
    let eq_lo3 = c_build_eq_table(&mut b, &r_zc[0..3], 8);
    let mut om_r = Vec::with_capacity(log_rows);
    for i in 0..log_rows {
        om_r.push(b.ef_sub(b.one, r_zc[i]));
    }
    let mut hi_0 = om_r[4];
    for bit in 5..log_rows {
        hi_0 = b.ef_mul(hi_0, om_r[bit]);
    }
    let h32_a = b.ef_mul(om_r[3], om_r[4]);
    let mut hi_32 = b.ef_mul(h32_a, r_zc[5]);
    for bit in 6..log_rows {
        hi_32 = b.ef_mul(hi_32, om_r[bit]);
    }

    let mut pub_in_act_lo = b.zero;
    let mut pub_in_fp_lo = b.zero;
    for i in 0..8 {
        let wi_act = b.ef_mul(eq_lo4[i], in_act[i]);
        pub_in_act_lo = if i == 0 { wi_act } else { b.ef_add(pub_in_act_lo, wi_act) };
        let fp0 = b.ef_fma(gp_lu[1], k.small_f[i], k.tag_pub_in);
        let fp = b.ef_fma(gp_lu[2], pub_in_w[i], fp0);
        pub_in_fp_lo = b.ef_fma(wi_act, fp, pub_in_fp_lo);
    }
    for j in 0..8 {
        let idx = 8 + j;
        pub_in_act_lo = b.ef_add(pub_in_act_lo, eq_lo4[idx]);
        let fp0 = b.ef_fma(gp_lu[1], k.small_f[idx], k.tag_pub_in);
        let fp = b.ef_fma(gp_lu[2], ctx_words_w[j], fp0);
        pub_in_fp_lo = b.ef_fma(eq_lo4[idx], fp, pub_in_fp_lo);
    }
    let mut pub_out_act_lo = b.zero;
    let mut pub_out_fp_lo = b.zero;
    for i in 0..8 {
        let wo_act = b.ef_mul(eq_lo3[i], out_act[i]);
        pub_out_act_lo = if i == 0 { wo_act } else { b.ef_add(pub_out_act_lo, wo_act) };
        let fp0 = b.ef_fma(gp_lu[1], pub_out_w[i].0, k.tag_pub_out);
        let fp = b.ef_fma(gp_lu[2], pub_out_w[i].1, fp0);
        pub_out_fp_lo = b.ef_fma(wo_act, fp, pub_out_fp_lo);
    }
    let pub_in_active = b.ef_mul(hi_0, pub_in_act_lo);
    let pub_in_fp = b.ef_mul(hi_0, pub_in_fp_lo);
    let pub_out_active = b.ef_mul(hi_32, pub_out_act_lo);
    let pub_out_fp = b.ef_mul(hi_32, pub_out_fp_lo);

    let pub_row = CircuitPubRow {
        is_elf_init,
        elf_init_addr,
        is_extra_ram,
        is_ram_step,
        pub_in_active,
        pub_in_fp,
        pub_out_active,
        pub_out_fp,
    };

    let two_rzc_m1: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let eq_tau_val = c_eval_eq_precomp(&mut b, &two_rzc_m1, &om_r, &tau);
    let eq_lu_val = c_eval_eq_precomp(&mut b, &two_rzc_m1, &om_r, &r_row_lu);
    let air_eval = c_eval_rv32im_air_l0b_boot(
        &mut b,
        &rc,
        &col_eval,
        &next_full,
        &pub_row,
        pc_init_w,
        exit_code_w,
        elf_max_addr_w,
        n_elf_init_w,
        &prog_hash_w,
        alpha_air,
        &k,
        use_p2,
        is_zk,
        None,
    );
    let leaf_eval = c_eval_rv32im_leaf_l0b_boot(
        &mut b,
        &rc,
        &col_eval,
        &next_full,
        &pub_row,
        &gp_lu,
        beta_lu,
        &r_group,
        lambda_lu,
        &k,
        use_p2,
        is_zk,
        false,
    );
    let t_air = b.ef_mul(eq_tau_val, air_eval);
    let t_leaf = b.ef_mul(eq_lu_val, leaf_eval);
    if let Some(rho_zc) = rho_zc_opt {
        let t_al = b.ef_fma(kappa, t_leaf, t_air);
        b.assert_ef_fma_eq(rho_zc, v_g_zc_w, t_al, zc_claim);
    } else {
        b.assert_ef_fma_eq(kappa, t_leaf, t_air, zc_claim);
    }
    let after_air_zc = b.used_rows();

    // ==================== PHASE 4: 2-Round WHIR Trees + `fin_sc`-Batched Tree 1 + `eval_w0_l0b_boot` ====================
    let mut z_full = Vec::with_capacity(19);
    for ar in &alphas {
        z_full.extend_from_slice(ar);
    }
    z_full.extend_from_slice(&alphas_fin);

    let cap0_bp: Vec<Wire3> = (0..6).map(|i| b.ef_add(cap0_b[i], k.y_cap0[i])).collect();
    let cap1_bp: Vec<Wire3> = (0..8).map(|i| b.ef_add(cap1_b[i], k.y_cap1[i])).collect();

    // Pre-witness `u_j = (coset_r * w_t^{leaf_idx})^{2^k}` for all `22 + 16 = 38` queries!
    let mut uj_vals = Vec::with_capacity(geoms[0].q + geoms[1].q);
    for r in 0..2 {
        let g = geoms[r];
        let w_t = F::two_adic_generator(g.log_n);
        let shift_k = 1u64 << g.k;
        let u_shift = whir_coset_shift(profile, r).pow(shift_k);
        for &lw in &q_lane_ws[r] {
            let idx = b.val_f(lw).0 & ((1u64 << g.tree_h) - 1);
            uj_vals.push(EF::from_base(u_shift.mul(w_t.pow(idx * shift_k))));
        }
    }
    let uj_ws = witness_efs_promoted(&mut b, &uj_vals);
    let t0_uj = &uj_ws[0..geoms[0].q];
    let t1_uj = &uj_ws[geoms[0].q..];

    let mut idx_merkle_pairs: Vec<(Wire3, Wire3, usize)> = Vec::with_capacity(geoms[0].q + geoms[1].q);

    // --- Round 0 SC + Tree 0 (`Q0 = 22`, `k = 6`, `64 F + 2 salt = 66 F = 6 RATE=11 perms`, `Cap6`, `ood = 1`) ---
    for s in 0..geoms[0].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &round_sc_ws[0][s], alphas[0][s], k.neg2);
    }
    let z_suf_0 = &z_full[geoms[0].k..]; // 13 vars
    let two_z0_m1: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z0: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s0 = b.zero;
    let mut sum_w0 = b.zero;
    let mut gp0 = b.ef_mul(gamma_ws[0], gamma_ws[0]); // gamma_0^2 (after 1 OOD point!)

    for j in 0..geoms[0].q {
        let op = &proof.tree0_openings[j];
        let leaf_idx_val = (b.val_f(q_lane_ws[0][j]).0 & ((1u64 << geoms[0].tree_h) - 1)) as usize;

        // Tree 0 leaf hash (`64 F + 2 salt = 66 F = 6 RATE=11 perms`, exact!)
        let mut buf = Vec::with_capacity(66);
        buf.extend_from_slice(&op.leaf);
        buf.extend_from_slice(&op.salt);
        let mut leaf_chunks = Vec::with_capacity(6);
        for c_i in 0..6 {
            let off = c_i * RATE;
            let mut ws = b.witness3_batch4([
                [buf[off], buf[off + 1], buf[off + 2]],
                [buf[off + 3], buf[off + 4], buf[off + 5]],
                [buf[off + 6], buf[off + 7], buf[off + 8]],
                [buf[off + 9], buf[off + 10], F::ZERO],
            ]);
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
        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap6(
            &mut b,
            ld_a,
            ld_b,
            &cap0_a,
            &cap0_bp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[0],
            &k.t_idx_c[0],
            k.t_idx_off[0],
            k.t_p3_top[0],
            &k,
        );
        idx_merkle_pairs.push((q_lane_ws[0][j], idx_w, 0));

        let mut leaf_ws = Vec::with_capacity(64);
        for c_i in 0..6 {
            for slot in 0..4 {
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
        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(&mut b, &leaf_ws, y_base_inv, &alphas[0], &k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t0_uj[j], b.zero, b.one);

        let u_pows = c_pow_vec(&mut b, t0_uj[j], geoms[0].m_next);
        let eq_u = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &u_pows);
        sum_s0 = b.ef_fma(gp0, fv_unscaled, sum_s0);
        sum_w0 = b.ef_fma(gp0, eq_u, sum_w0);
        if j + 1 < geoms[0].q {
            gp0 = b.ef_mul(gp0, gamma_ws[0]);
        }
    }
    let ood0_pows = c_pow_vec(&mut b, ood_z0, geoms[0].m_next);
    let eq_ood0 = c_eval_eq_precomp(&mut b, &two_z0_m1, &om_z0, &ood0_pows);
    let w_extra_0 = b.ef_fma(gamma_ws[0], eq_ood0, sum_w0);
    let wc_0a = b.ef_fma(gamma_ws[0], mid_ood_y0, whir_claim);
    whir_claim = b.ef_fma(sum_s0, k.inv64, wc_0a);

    // --- Round 1 SC + `fin_sc`-Batched Tree 1 (`Q1 = 16`, `k = 5`, `32 EF + 2 salt = 98 F = 11 RATE_EF=9 perms`, `Cap8`) ---
    for s in 0..geoms[1].k {
        whir_claim = c_sc_step(&mut b, whir_claim, &round_sc_ws[1][s], alphas[1][s], k.neg2);
    }
    let two_af_m1: Vec<Wire3> = alphas_fin.iter().map(|&ai| b.ef_fma(ai, k.f2, b.neg_one)).collect();
    let om_af: Vec<Wire3> = alphas_fin.iter().map(|&ai| b.ef_sub(b.one, ai)).collect();

    let mut sum_s1 = b.zero;
    let mut sum_w1 = b.zero;
    let mut gp1 = gamma_ws[1];

    for j in 0..geoms[1].q {
        let op = &proof.tree_ef_openings[0][j];
        let leaf_idx_val = (b.val_f(q_lane_ws[1][j]).0 & ((1u64 << geoms[1].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(&mut b, &op.leaf);
        let [salt_raw, _, _, _] = b.witness3_batch4([
            [op.salt[0], op.salt[1], F::ZERO],
            [F::ZERO; 3],
            [F::ZERO; 3],
            [F::ZERO; 3],
        ]);
        let salt_w = b.lane_fma(salt_raw, k.mask110, b.zero);

        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_98, z);
        for c_i in 0..10 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[30], leaf_ws[31], salt_w, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap8(
            &mut b,
            ld_a,
            ld_b,
            &cap1_a,
            &cap1_bp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[1],
            &k.t_idx_c[1],
            k.t_idx_off[1],
            k.t_p3_top[1],
            &k,
        );
        idx_merkle_pairs.push((q_lane_ws[1][j], idx_w, 1));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(&mut b, &leaf_ws, y_base_inv, &alphas[1], &k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t1_uj[j], b.zero, b.one);

        let u_pows = c_pow_vec(&mut b, t1_uj[j], profile.m_final());
        let eq_u = c_eval_eq_precomp(&mut b, &two_af_m1, &om_af, &u_pows);
        sum_s1 = b.ef_fma(gp1, fv_unscaled, sum_s1);
        sum_w1 = b.ef_fma(gp1, eq_u, sum_w1);
        if j + 1 < geoms[1].q {
            gp1 = b.ef_mul(gp1, gamma_ws[1]);
        }
    }
    b.end_sponge();
    whir_claim = b.ef_fma(sum_s1, k.inv32, whir_claim);

    // Final sumcheck (`mf = 8`) + `eval_w0_l0b_boot` + terminal WHIR equation
    for s in 0..profile.m_final() {
        whir_claim = c_sc_step(&mut b, whir_claim, &fin_sc_ws[s], alphas_fin[s], k.neg2);
    }
    let w0_val = if is_zk {
        c_eval_w0_rv32im_zk(
            &mut b,
            &z_full,
            &r_zc,
            &r_sh,
            &gkr_r_scs,
            &gkr_s_ws,
            &gkr_lambdas,
            gamma_col,
            beta_sh,
            eta,
            &k,
        )
    } else {
        c_eval_w0_l0b_boot(&mut b, &z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta, &k)
    };
    let w_ex = b.ef_add(w_extra_0, sum_w1);
    let w_final = b.ef_add(w0_val, w_ex);
    let f_fin = c_eval_mono_mle(&mut b, &a_final_ws, &alphas_fin);
    b.assert_ef_fma_eq(w_final, f_fin, b.zero, whir_claim);
    let after_whir = b.used_rows();

    // ==================== PHASE 5: Wrap-Free `MODE_U11` PoW & Query-Index Checks ====================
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
        if host_checks() && (st0_val & ((1u64 << bits) - 1)) != 0 {
            return Err(format!("L0B_1TREE_LB9_2R PoW check failed (bits={})", bits));
        }
        let pow_idx = k.pow_scales.iter().position(|(bt, _, _, _, _, _)| *bt == bits).unwrap();
        let (_, sc_w, max_hi, max_hi_w, ref limb_scales, _) = k.pow_scales[pow_idx];
        let hi_val = st0_val >> bits;
        let diff_val = max_hi - hi_val;
        let n_limbs = limb_scales.len();
        let hi_limbs = (0..n_limbs).map(|l| b.witness_u11((hi_val >> (11 * l)) & 0x7ff)).collect();
        let diff_limbs = (0..n_limbs).map(|l| b.witness_u11((diff_val >> (11 * l)) & 0x7ff)).collect();
        pow_batch.push(PowLimbs {
            st0_w, sc_w, max_hi_w, n_limbs, hi_limbs, diff_limbs, pow_idx,
        });
    }

    struct QueryLimbs {
        lane_w: Wire3,
        idx_w: Wire3,
        kind: usize, // 0: tree_h=23 (idx=11+11+1, q3<=255, hi30!=2^30-1), 1: tree_h=22 (idx=11+11, q3<=511, hi31!=2^31-1)
        idx_l0: Wire3,
        idx_l1: Wire3,
        idx_l2: Option<Wire3>,
        q0: Wire3,
        q1: Wire3,
        q2: Wire3,
        q3: Wire3,
    }
    // Pack the 22 single-bit `idx_l2` values (tree_h = 23) into 8 `assert_bool3` + `unpack3` triples (saves 44 rows!)
    let mut idx_l2_bits: Vec<F> = Vec::with_capacity(geoms[0].q);
    for &(lane_w, idx_w, kind) in &idx_merkle_pairs {
        if kind == 0 {
            let idx_val = b.val_f(idx_w).0;
            let _ = lane_w;
            idx_l2_bits.push(F(idx_val >> 22));
        }
    }
    let mut idx_l2_ws: Vec<Wire3> = Vec::with_capacity(idx_l2_bits.len());
    {
        let mut triples = Vec::with_capacity((idx_l2_bits.len() + 2) / 3);
        let mut bi = 0;
        while bi < idx_l2_bits.len() {
            let g = |p: usize| if p < idx_l2_bits.len() { idx_l2_bits[p] } else { F::ZERO };
            triples.push([g(bi), g(bi + 1), g(bi + 2)]);
            bi += 3;
        }
        let mut ti = 0;
        while ti < triples.len() {
            let mut arr = [[F::ZERO; 3]; 4];
            for j in 0..4 {
                if ti + j < triples.len() {
                    arr[j] = triples[ti + j];
                }
            }
            let ws = b.witness3_batch4(arr);
            for j in 0..4 {
                if ti + j < triples.len() {
                    let w = b.promote(ws[j]);
                    b.assert_bool3(w);
                    let [u0, u1, u2] = b.unpack3(w);
                    for u in [u0, u1, u2] {
                        if idx_l2_ws.len() < idx_l2_bits.len() {
                            idx_l2_ws.push(u);
                        }
                    }
                }
            }
            ti += 4;
        }
    }
    let mut idx_l2_cur = 0usize;

    let mut q_batch = Vec::with_capacity(idx_merkle_pairs.len());
    let max_hi_u64 = [(1u64 << 30) - 1, (1u64 << 31) - 1];
    for (lane_w, idx_w, kind) in idx_merkle_pairs {
        let tree_h = if kind == 0 { 23 } else { 22 };
        let lane_val = b.val_f(lane_w).0;
        let idx_val = b.val_f(idx_w).0;
        let mask = (1u64 << tree_h) - 1;
        if host_checks() && idx_val != (lane_val & mask) {
            return Err(format!("L0b query idx mismatch: {} != {}", idx_val, lane_val & mask));
        }
        let top_val = lane_val >> tree_h;
        let hi_q_val = top_val >> 11;
        if host_checks() && hi_q_val == max_hi_u64[kind] {
            return Err("wrap-free query lane top guard triggered".into());
        }
        let idx_l2 = if kind == 0 {
            let w = idx_l2_ws[idx_l2_cur];
            idx_l2_cur += 1;
            Some(w)
        } else {
            None
        };
        q_batch.push(QueryLimbs {
            lane_w,
            idx_w,
            kind,
            idx_l0: b.witness_u11(idx_val & 0x7ff),
            idx_l1: b.witness_u11((idx_val >> 11) & 0x7ff),
            idx_l2,
            q0: b.witness_u11(top_val & 0x7ff),
            q1: b.witness_u11((top_val >> 11) & 0x7ff),
            q2: b.witness_u11((top_val >> 22) & 0x7ff),
            q3: b.witness_u11(top_val >> 33),
        });
    }

    let mut rem_checks = Vec::with_capacity(96);
    for pb in &pow_batch {
        let limb_scales = &k.pow_scales[pb.pow_idx].4;
        let top_max_w = k.pow_scales[pb.pow_idx].5;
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
        // Critic 2 M2: For 6-limb PoW (1 <= bits <= 8), bound top limbs <= max_hi >> 55!
        if let Some(tmax) = top_max_w {
            rem_checks.push(b.ef_sub(tmax, pb.hi_limbs[5]));
            rem_checks.push(b.ef_sub(tmax, pb.diff_limbs[5]));
        }
    }

    let top_scales = [k.pow2_23, k.pow2_22];
    let mut hi_prod = b.one;
    for (qi, qb) in q_batch.iter().enumerate() {
        if qb.kind == 0 {
            let idx_lo22 = b.ef_fma(qb.idx_l1, k.pow2_11, qb.idx_l0);
            let idx_l2 = qb.idx_l2.unwrap();
            b.assert_ef_fma_eq(idx_l2, k.pow2_22, idx_lo22, qb.idx_w);
            rem_checks.push(b.ef_sub(k.f255, qb.q3));
        } else {
            b.assert_ef_fma_eq(qb.idx_l1, k.pow2_11, qb.idx_l0, qb.idx_w);
            rem_checks.push(b.ef_sub(k.f511, qb.q3));
        }
        let q12 = b.ef_fma(qb.q2, k.pow2_11, qb.q1);
        let hi_q = b.ef_fma(qb.q3, k.pow2_22, q12);
        let top_w = b.ef_fma(hi_q, k.pow2_11, qb.q0);
        b.assert_ef_fma_eq(top_w, top_scales[qb.kind], qb.idx_w, qb.lane_w);
        let d_hi = b.ef_sub(hi_q, k.max_hi_q[qb.kind]);
        hi_prod = if qi == 0 { d_hi } else { b.ef_mul(hi_prod, d_hi) };
    }
    let inv_hi_prod = b.witness_ef(b.val_ef(hi_prod).inv());
    b.assert_ef_fma_eq(hi_prod, inv_hi_prod, b.zero, b.one);

    for rem_w in rem_checks {
        b.range_u11_check_wire(rem_w);
    }
    let after_phase5 = b.used_rows();

    let trace = b.finish();
    let spare_rows = L1P_N_ROWS.saturating_sub(trace.used_rows);
    let breakdown = L0bL1Breakdown {
        total_used: trace.used_rows,
        spare_rows,
        after_consts,
        after_pub_io,
        after_transcript,
        after_air_zc,
        after_whir,
        after_phase5,
    };
    Ok((trace, breakdown))
}

// ========================================================================= Multi-Chunk `IVC_LEAF2` (`128K` Verifying `2 × L0B_CHUNK_P2`)

/// Shared public program/input context witnessed ONCE across both children of `IVC_LEAF2`.
struct SharedChunkPub {
    elf_boot_hash: [Wire3; 5],
    elf_boot_a: Wire3,
    elf_boot_b_only: Wire3,
    ctx_w: [Wire3; 4],
    ctx_a: Wire3,
    ctx_words_w: [Wire3; 8],
    in_act: [Wire3; 8],
    n_pub_in_w: Wire3,
    pub_in_w: [Wire3; 8],
    io_in_a: Wire3,
    io_in_b_only: Wire3,
}

/// Verified outputs from a single `L0B_CHUNK_P2` child inside `IVC_LEAF2`.
struct VerifiedChunkChild {
    cb: CircuitChunkBoundary,
    state_in_a: Wire3,
    state_in_b_only: Wire3,
    state_out_a: Wire3,
    state_out_b_only: Wire3,
    n_pub_out_w: Wire3,
    io_out_a: Wire3,
    io_out_b_only: Wire3,
    is_halt_edge: Wire3,
}

/// Compute `DM-GL16(DOMAIN_IO_PUB || pub_in[0..8] || pub_out[0..8])` (`25` F = `3` `RATE=11` perms,
/// trailing 8 zero-pad lanes pinned to `b.zero`!) from already-witnessed base-F wires.
fn c_hash_io_gl16(
    b: &mut L1PlonkBuilder,
    dom_io_pub: Wire3,
    pub_in: &[Wire3; 8],
    pub_out: &[(Wire3, Wire3); 8],
) -> (Wire3, Wire3) {
    let mut elems = [b.zero; 25];
    elems[0] = dom_io_pub;
    for i in 0..8 {
        elems[1 + i] = pub_in[i];
    }
    for i in 0..8 {
        elems[9 + 2 * i] = pub_out[i].0;
        elems[9 + 2 * i + 1] = pub_out[i].1;
    }
    let z = b.zero;
    let ex = b.ef_x;
    let mut chunks = [[z; 4]; 3];
    for c_i in 0..2 {
        let off = c_i * 11;
        chunks[c_i][0] = b.pack3(elems[off], elems[off + 1], elems[off + 2]);
        chunks[c_i][1] = b.pack3(elems[off + 3], elems[off + 4], elems[off + 5]);
        chunks[c_i][2] = b.pack3(elems[off + 6], elems[off + 7], elems[off + 8]);
        chunks[c_i][3] = b.ef_fma(elems[off + 10], ex, elems[off + 9]);
    }
    chunks[2][0] = b.pack3(elems[22], elems[23], elems[24]);
    b.dm_io_hi_reset(z, z);
    for c_i in 0..3 {
        b.dm_io_lo(true, chunks[c_i]);
        b.dm_permute_body();
    }
    let (oa_r, ob) = b.dm_add(z, z);
    b.end_sponge();
    let oa = b.promote(oa_r);
    (oa, ob)
}

fn compile_l0b_chunk_child(
    b: &mut L1PlonkBuilder,
    k: &Consts,
    shared: &SharedChunkPub,
    proof: &InnerRv32Proof,
    stmt: &PublicStatement,
    cfg: &InnerWhirConfig,
) -> Result<VerifiedChunkChild, String> {
    let profile = cfg.profile;
    assert_eq!(profile, InnerProfile::L0B_CHUNK_P2);
    let cc = k.chunk_c.as_ref().unwrap();
    if stmt.profile != profile || cfg.use_rt_elf || cfg.cap_d3 != 2 {
        return Err("L0B_CHUNK_P2 config/stmt mismatch".into());
    }
    if proof.fold_pow_bits != cfg.fold_pow || proof.query_pow_bits != cfg.query_pow {
        return Err("L0B_CHUNK_P2 proof PoW config mismatch".into());
    }
    let cb_val = stmt.chunk.as_ref().ok_or("missing ChunkBoundary on chunk stmt")?;
    let zc_deg9_hi = proof.zc_sc_deg9_hi.as_ref().ok_or("missing zc_sc_deg9_hi")?;
    let next_boot_hi = proof.next_eval_boot_hi.as_ref().ok_or("missing next_eval_boot_hi")?;

    let pub_stmt = PubStmtBytes::from_statement(stmt);
    let log_rows = profile.log_rows; // 13
    let gkr_layers = profile.gkr4_layers(); // 8
    let geoms = profile.round_geoms();

    // 1. Witness chunk boundary `(pc_in, pc_out, halted_in, halted_out, exit_code_in, exit_code_out, state_in_hash, state_out_hash)`
    let cb_ws = witness_efs_promoted(
        b,
        &[
            EF([F(cb_val.pc_in as u64), F(cb_val.pc_out as u64), F(cb_val.halted_in as u64)]),
            EF([F(cb_val.halted_out as u64), F(cb_val.exit_code_in as u64), F(cb_val.exit_code_out as u64)]),
            EF([cb_val.state_in_hash[0], cb_val.state_in_hash[1], cb_val.state_in_hash[2]]),
            EF([cb_val.state_in_hash[3], cb_val.state_in_hash[4], F::ZERO]),
            EF([cb_val.state_out_hash[0], cb_val.state_out_hash[1], cb_val.state_out_hash[2]]),
            EF([cb_val.state_out_hash[3], cb_val.state_out_hash[4], F::ZERO]),
        ],
    );
    let [pc_in_r, pc_out_r, hi_r] = b.unpack3(cb_ws[0]);
    let [ho_r, eci_r, eco_r] = b.unpack3(cb_ws[1]);
    let pc_in = b.promote(pc_in_r);
    let pc_out = b.promote(pc_out_r);
    let halted_in = b.promote(hi_r);
    let halted_out = b.promote(ho_r);
    let exit_code_in = b.promote(eci_r);
    let exit_code_out = b.promote(eco_r);
    b.assert_bool3(halted_in);
    b.assert_bool3(halted_out);

    let state_in_a = cb_ws[2];
    let state_in_b_only = b.lane_fma(cb_ws[3], k.mask110, b.zero);
    let state_out_a = cb_ws[4];
    let state_out_b_only = b.lane_fma(cb_ws[5], k.mask110, b.zero);
    let [si0, si1, si2] = b.unpack3(state_in_a);
    let [si3, si4, _] = b.unpack3(state_in_b_only);
    let [so0, so1, so2] = b.unpack3(state_out_a);
    let [so3, so4, _] = b.unpack3(state_out_b_only);
    let state_in_hash = [b.promote(si0), b.promote(si1), si2, b.promote(si3), b.promote(si4)];
    let state_out_hash = [b.promote(so0), b.promote(so1), so2, b.promote(so3), b.promote(so4)];

    let cb = CircuitChunkBoundary {
        pc_in,
        pc_out,
        halted_in,
        halted_out,
        exit_code_in,
        exit_code_out,
        state_in_hash,
        state_out_hash,
    };

    // 2. Witness child `out_act[0..8]` (monotone prefix bools) + `pub_out[0..8]` (zeroed when inactive)
    let mut out_act_f = [F::ZERO; MAX_PUB_OUT];
    for i in 0..(pub_stmt.n_pub_out as usize) {
        out_act_f[i] = F::ONE;
    }
    let [oa_v0_r, oa_v1_r, oa_v2_r, _] = b.witness3_batch4([
        [out_act_f[0], out_act_f[1], out_act_f[2]],
        [out_act_f[3], out_act_f[4], out_act_f[5]],
        [out_act_f[6], out_act_f[7], F::ZERO],
        [F::ZERO; 3],
    ]);
    let oa_v0 = b.promote(oa_v0_r);
    let oa_v1 = b.promote(oa_v1_r);
    let oa_v2 = b.promote(oa_v2_r);
    for &v in &[oa_v0, oa_v1, oa_v2] {
        b.assert_bool3(v);
    }
    let [oa0, oa1, oa2] = b.unpack3(oa_v0);
    let [oa3, oa4, oa5] = b.unpack3(oa_v1);
    let [oa6, oa7, _] = b.unpack3(oa_v2);
    let out_act: [Wire3; 8] = [
        b.promote(oa0), b.promote(oa1), oa2, b.promote(oa3),
        b.promote(oa4), oa5, b.promote(oa6), b.promote(oa7),
    ];
    for i in 0..7 {
        let om_o = b.ef_sub(b.one, out_act[i]);
        b.assert_ef_fma_eq(out_act[i + 1], om_o, b.zero, b.zero);
    }
    let mut n_pub_out_w = out_act[0];
    for i in 1..8 {
        n_pub_out_w = b.ef_add(n_pub_out_w, out_act[i]);
    }
    // Enforce `WRITE_OUT` emptiness on any non-halting-edge chunk: `(1 - is_halt_edge) * n_pub_out == 0`!
    let om_hi = b.ef_sub(b.one, halted_in);
    let is_halt_edge = b.ef_mul(om_hi, halted_out);
    let om_edge = b.ef_sub(b.one, is_halt_edge);
    b.assert_ef_fma_eq(om_edge, n_pub_out_w, b.zero, b.zero);

    let mut po_efs = Vec::with_capacity(6);
    let mut po_flat = [F::ZERO; 18];
    for i in 0..8 {
        po_flat[2 * i] = F(pub_stmt.pub_out[i].0 as u64);
        po_flat[2 * i + 1] = F(pub_stmt.pub_out[i].1 as u64);
    }
    for g in 0..6 {
        po_efs.push(EF([po_flat[3 * g], po_flat[3 * g + 1], po_flat[3 * g + 2]]));
    }
    let po_packed = witness_efs_promoted(b, &po_efs);
    let mut po_wires = Vec::with_capacity(18);
    for w in po_packed {
        let [u0, u1, u2] = b.unpack3(w);
        po_wires.push(b.promote(u0));
        po_wires.push(b.promote(u1));
        po_wires.push(u2);
    }
    let pub_out_w: [(Wire3, Wire3); 8] = std::array::from_fn(|i| (po_wires[2 * i], po_wires[2 * i + 1]));
    for i in 0..8 {
        let om_out = b.ef_sub(b.one, out_act[i]);
        b.assert_ef_fma_eq(om_out, pub_out_w[i].0, b.zero, b.zero);
        b.assert_ef_fma_eq(om_out, pub_out_w[i].1, b.zero, b.zero);
    }
    let (io_out_a, io_out_b_only) = c_hash_io_gl16(b, k.dom_io_pub, &shared.pub_in_w, &pub_out_w);

    // 3. Witness `cap0[4]` & `cap1[9]` and fold up to `(rt0, rt1)`!
    let (cap0_a, cap0_b) = witness_cap_slice(b, &proof.cap0, 4, k.mask110);
    let (cap1_a, cap1_b) = witness_cap_slice(b, &proof.mid_caps[0], 9, k.mask110);
    let (rt0_a, rt0_b) = c_fold_cap4_to_root(b, &cap0_a, &cap0_b, k);
    let (rt1_a, rt1_b) = c_fold_cap9_to_root(b, &cap1_a, &cap1_b);

    // 4. Full `Gl16Transcript` replay (exact parity with `verify_inner_rv32(L0B_CHUNK_P2)`)
    let mut tr = CircuitGl16Transcript::init(b, k);
    tr.absorb_fs(b, &k.header_elems);
    tr.absorb_fs(b, &shared.elf_boot_hash);
    tr.absorb_fs(b, &[cc.chunk_pc_init, exit_code_out, shared.n_pub_in_w, n_pub_out_w]);
    tr.absorb_fs(b, &shared.pub_in_w);
    for i in 0..8 {
        tr.absorb_fs(b, &[pub_out_w[i].0, pub_out_w[i].1]);
    }
    tr.absorb_fs(b, &shared.ctx_w);
    tr.absorb_digest(b, rt0_a, rt0_b);
    // `cb.to_transcript_elems()` (16 F):
    tr.absorb_fs(b, &[pc_in, pc_out, halted_in, halted_out, exit_code_in, exit_code_out]);
    tr.absorb_fs(b, &state_in_hash);
    tr.absorb_fs(b, &state_out_hash);

    // 4a. 8-layer Non-ZK 4-ary GKR-LogUp (`root_is_4 = false`)
    let gamma_lu = tr.squeeze_ef(b, true);
    let beta_lu = tr.squeeze_ef(b, true);

    let gkr_root_ws = witness_efs_promoted(
        b,
        &[proof.gkr4.pl0, proof.gkr4.ql0, proof.gkr4.pr0, proof.gkr4.qr0, proof.gkr4.inv_den0],
    );
    let (pl0, ql0, pr0, qr0, inv_den0) = (
        gkr_root_ws[0], gkr_root_ws[1], gkr_root_ws[2], gkr_root_ws[3], gkr_root_ws[4],
    );
    let pl0_qr0 = b.ef_mul(pl0, qr0);
    b.assert_ef_fma_eq(pr0, ql0, pl0_qr0, b.zero);
    let den0 = b.ef_mul(ql0, qr0);
    b.assert_ef_fma_eq(den0, inv_den0, b.zero, b.one);

    tr.absorb_efs(b, &[pl0, ql0, pr0, qr0]);
    let s0_0 = tr.squeeze_ef(b, true);
    let mut gkr_lambda = tr.squeeze_ef(b, true);
    let pr_m_pl = b.ef_sub(pr0, pl0);
    let qr_m_ql = b.ef_sub(qr0, ql0);
    let mut p_cur = b.ef_fma(s0_0, pr_m_pl, pl0);
    let mut q_cur = b.ef_fma(s0_0, qr_m_ql, ql0);
    let mut r_cur = vec![s0_0];
    let mut gkr_claim = b.ef_fma(gkr_lambda, q_cur, p_cur);

    for layer_idx in 0..gkr_layers {
        let lp = &proof.gkr4.layers[layer_idx];
        let n_vars = 2 * (layer_idx + 1) - 1;
        let mut flat_sc = Vec::with_capacity(n_vars * GKR4_DEG);
        for round in 0..n_vars {
            flat_sc.extend_from_slice(&lp.sc_polys[round]);
        }
        let sc_all = witness_efs_batch_fan2(b, &flat_sc);
        let mut r_sc = Vec::with_capacity(n_vars);
        for round in 0..n_vars {
            let send_ws = &sc_all[round * GKR4_DEG..(round + 1) * GKR4_DEG];
            tr.absorb_efs(b, send_ws);
            let ri = tr.squeeze_ef(b, true);
            r_sc.push(ri);
            gkr_claim = c_sc_step(b, gkr_claim, send_ws, ri, k.neg2);
        }
        let ch = witness_efs_promoted(b, &lp.children);
        let (p_out, q_out) = c_combine4(b, [ch[0], ch[2], ch[4], ch[6]], [ch[1], ch[3], ch[5], ch[7]]);
        let eq_v = c_eval_eq(b, &r_cur, &r_sc, k.f2);
        let comb_pq = b.ef_fma(gkr_lambda, q_out, p_out);
        b.assert_ef_fma_eq(eq_v, comb_pq, b.zero, gkr_claim);

        tr.absorb_efs(b, &ch);
        let s0 = tr.squeeze_ef(b, true);
        let s1 = tr.squeeze_ef(b, true);
        let mut r_next = Vec::with_capacity(n_vars + 2);
        r_next.push(s0);
        r_next.push(s1);
        r_next.extend_from_slice(&r_sc);
        r_cur = r_next;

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
            gkr_lambda = tr.squeeze_ef(b, true);
            gkr_claim = b.ef_fma(gkr_lambda, q_cur, p_cur);
        }
    }
    let r_row_lu: Vec<Wire3> = r_cur[0..log_rows].to_vec();
    let r_group: [Wire3; LOG_GROUPS] = r_cur[log_rows..log_rows + LOG_GROUPS].try_into().unwrap();
    let p_leaf_gkr = p_cur;
    let q_leaf_gkr = q_cur;

    // 4b. 13-round Deg-9 Zerocheck
    let alpha_air = tr.squeeze_ef(b, true);
    let mut tau = Vec::with_capacity(log_rows);
    for _ in 0..log_rows {
        tau.push(tr.squeeze_ef(b, true));
    }
    let lambda_lu = tr.squeeze_ef(b, true);
    let kappa = tr.squeeze_ef(b, true);
    let leaf_target = b.ef_fma(lambda_lu, q_leaf_gkr, p_leaf_gkr);
    let mut zc_claim = b.ef_mul(kappa, leaf_target);

    let mut flat_zc = Vec::with_capacity(log_rows * DEG_ZC_BOOT);
    for round in 0..log_rows {
        flat_zc.extend_from_slice(&proof.zc_sc[round]);
        flat_zc.push(zc_deg9_hi[round]);
    }
    let zc_sc_all = witness_efs_batch_fan2(b, &flat_zc);
    let mut r_zc = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send_ws = &zc_sc_all[round * DEG_ZC_BOOT..(round + 1) * DEG_ZC_BOOT];
        tr.absorb_efs(b, send_ws);
        let ri = tr.squeeze_ef(b, true);
        r_zc.push(ri);
        zc_claim = c_sc_step(b, zc_claim, send_ws, ri, k.neg2);
    }

    let mut next_full_vals = [EF::ZERO; N_NEXT_BOOT];
    next_full_vals[0] = proof.next_eval[0];
    next_full_vals[1] = proof.next_eval[1];
    next_full_vals[2..16].copy_from_slice(next_boot_hi);
    next_full_vals[16] = proof.next_eval[2];
    next_full_vals[17] = proof.next_eval[3];
    let col_eval: [Wire3; N_COLS] = witness_efs_promoted(b, &proof.col_eval).try_into().unwrap();
    let next_full: [Wire3; N_NEXT_BOOT] = witness_efs_promoted(b, &next_full_vals).try_into().unwrap();
    tr.absorb_efs(b, &col_eval);
    tr.absorb_efs(b, &next_full);

    // 4c. 13-round Deg-2 Shift Sumcheck
    let beta_sh = tr.squeeze_ef(b, true);
    let mut sigma_next = next_full[0];
    let mut bp = beta_sh;
    for j in 1..N_NEXT_BOOT {
        sigma_next = b.ef_fma(bp, next_full[j], sigma_next);
        if j + 1 < N_NEXT_BOOT {
            bp = b.ef_mul(bp, beta_sh);
        }
    }
    let mut sh_claim = sigma_next;
    let mut flat_sh = Vec::with_capacity(log_rows * 2);
    for round in 0..log_rows {
        flat_sh.extend_from_slice(&proof.sh_sc[round]);
    }
    let sh_sc_all = witness_efs_batch_fan2(b, &flat_sh);
    let mut r_sh = Vec::with_capacity(log_rows);
    for round in 0..log_rows {
        let send_ws = &sh_sc_all[round * 2..(round + 1) * 2];
        tr.absorb_efs(b, send_ws);
        let ri = tr.squeeze_ef(b, true);
        r_sh.push(ri);
        sh_claim = c_sc_step(b, sh_claim, send_ws, ri, k.neg2);
    }
    let sigma_shift_raw = b.witness_ef(proof.sigma_shift);
    let sigma_shift = b.promote(sigma_shift_raw);
    tr.absorb_ef(b, sigma_shift);
    let t_shift_val = c_eval_shift_t(b, &r_zc, &r_sh, k.f2);
    b.assert_ef_fma_eq(t_shift_val, sigma_shift, b.zero, sh_claim);

    // 4d. Initial WHIR claim + 2-round WHIR transcript (`K = [5, 5], Q = [36, 24], mf = 9`)
    let gamma_col = tr.squeeze_ef(b, true);
    let eta = tr.squeeze_ef(b, true);
    let mut col_g = [b.one; N_COLS];
    col_g[1] = gamma_col;
    for c in 2..N_COLS {
        col_g[c] = b.ef_mul(col_g[c - 1], gamma_col);
    }
    let mut sigma_loc = col_eval[0];
    for c in 1..N_COLS {
        sigma_loc = b.ef_fma(col_g[c], col_eval[c], sigma_loc);
    }
    let mut whir_claim = b.ef_fma(eta, sigma_shift, sigma_loc);

    let mut alphas: Vec<Vec<Wire3>> = Vec::with_capacity(2);
    let mut round_sc_ws: Vec<Vec<[Wire3; 2]>> = Vec::with_capacity(2);
    let mut ood_z_w: Option<Wire3> = None;
    let mut mid_ood_y_w: Option<Wire3> = None;
    let mut q_lane_ws: Vec<Vec<Wire3>> = Vec::with_capacity(2);
    let mut gamma_ws = Vec::with_capacity(2);

    for r in 0..2 {
        let g = geoms[r];
        let mut flat_r = Vec::with_capacity(g.k * 2);
        for s in 0..g.k {
            flat_r.extend_from_slice(&proof.round_sc[r][s]);
        }
        let r_ws = witness_efs_batch_fan2(b, &flat_r);
        let mut ar = Vec::with_capacity(g.k);
        let mut scr = Vec::with_capacity(g.k);
        for s in 0..g.k {
            let pair = &r_ws[2 * s..2 * s + 2];
            tr.absorb_efs(b, pair);
            if s == 0 && cfg.fold_pow[r] > 0 {
                tr.check_pow(b, k, cfg.fold_pow[r], proof.round_fold_pow[r]);
            }
            ar.push(tr.squeeze_ef(b, true));
            scr.push([pair[0], pair[1]]);
        }
        alphas.push(ar);
        round_sc_ws.push(scr);

        if r == 0 {
            tr.absorb_digest(b, rt1_a, rt1_b);
            ood_z_w = Some(tr.squeeze_ef(b, true));
            let oy_raw = b.witness_ef(proof.mid_ood_y[0]);
            let oy = b.promote(oy_raw);
            tr.absorb_ef(b, oy);
            mid_ood_y_w = Some(oy);
            if cfg.query_pow[0] > 0 {
                tr.check_pow(b, k, cfg.query_pow[0], proof.round_query_pow[0]);
            }
            q_lane_ws.push(tr.squeeze_indices(b, g.q));
            gamma_ws.push(tr.squeeze_ef(b, true));
        }
    }
    let ood_z0 = ood_z_w.unwrap();
    let mid_ood_y0 = mid_ood_y_w.unwrap();

    let a_final_ws = witness_efs_batch_fan2(b, &proof.a_final);
    tr.absorb_efs(b, &a_final_ws);
    if cfg.query_pow[1] > 0 {
        tr.check_pow(b, k, cfg.query_pow[1], proof.round_query_pow[1]);
    }
    q_lane_ws.push(tr.squeeze_indices(b, geoms[1].q));
    gamma_ws.push(tr.squeeze_ef(b, true));

    let mut flat_fin = Vec::with_capacity(profile.m_final() * 2);
    for s in 0..profile.m_final() {
        flat_fin.extend_from_slice(&proof.fin_sc[s]);
    }
    let fin_ws = witness_efs_batch_fan2(b, &flat_fin);
    let mut alphas_fin = Vec::with_capacity(profile.m_final());
    let mut fin_sc_ws = Vec::with_capacity(profile.m_final());
    for s in 0..profile.m_final() {
        let pair = &fin_ws[2 * s..2 * s + 2];
        tr.absorb_efs(b, pair);
        alphas_fin.push(tr.squeeze_ef(b, true));
        fin_sc_ws.push([pair[0], pair[1]]);
    }
    b.end_sponge();

    // 5. Phase 3: Chunk `PubRow` + RV32IM AIR + Boot/State/P2 AIR + 64-Frac Leaf
    let mut gp_lu = [b.one; 4];
    gp_lu[1] = gamma_lu;
    gp_lu[2] = b.ef_mul(gamma_lu, gamma_lu);
    gp_lu[3] = b.ef_mul(gp_lu[2], gamma_lu);

    let rc = c_eval_row_coords_boot(b, &r_zc, k, true, false, true);
    let eq_lo4 = c_build_eq_table(b, &r_zc[0..4], 16);
    let eq_lo3 = c_build_eq_table(b, &r_zc[0..3], 8);
    let mut om_r = Vec::with_capacity(log_rows);
    for i in 0..log_rows {
        om_r.push(b.ef_sub(b.one, r_zc[i]));
    }
    let mut hi_0 = om_r[4];
    for bit in 5..log_rows {
        hi_0 = b.ef_mul(hi_0, om_r[bit]);
    }
    let h32_a = b.ef_mul(om_r[3], om_r[4]);
    let mut hi_32 = b.ef_mul(h32_a, r_zc[5]);
    for bit in 6..log_rows {
        hi_32 = b.ef_mul(hi_32, om_r[bit]);
    }

    let mut pub_in_act_lo = b.zero;
    let mut pub_in_fp_lo = b.zero;
    for i in 0..8 {
        let wi_act = b.ef_mul(eq_lo4[i], shared.in_act[i]);
        pub_in_act_lo = if i == 0 { wi_act } else { b.ef_add(pub_in_act_lo, wi_act) };
        let fp0 = b.ef_fma(gp_lu[1], k.small_f[i], k.tag_pub_in);
        let fp = b.ef_fma(gp_lu[2], shared.pub_in_w[i], fp0);
        pub_in_fp_lo = b.ef_fma(wi_act, fp, pub_in_fp_lo);
    }
    for j in 0..8 {
        let idx = 8 + j;
        pub_in_act_lo = b.ef_add(pub_in_act_lo, eq_lo4[idx]);
        let fp0 = b.ef_fma(gp_lu[1], k.small_f[idx], k.tag_pub_in);
        let fp = b.ef_fma(gp_lu[2], shared.ctx_words_w[j], fp0);
        pub_in_fp_lo = b.ef_fma(eq_lo4[idx], fp, pub_in_fp_lo);
    }
    let mut pub_out_act_lo = b.zero;
    let mut pub_out_fp_lo = b.zero;
    for i in 0..8 {
        let wo_act = b.ef_mul(eq_lo3[i], out_act[i]);
        pub_out_act_lo = if i == 0 { wo_act } else { b.ef_add(pub_out_act_lo, wo_act) };
        let fp0 = b.ef_fma(gp_lu[1], pub_out_w[i].0, k.tag_pub_out);
        let fp = b.ef_fma(gp_lu[2], pub_out_w[i].1, fp0);
        pub_out_fp_lo = b.ef_fma(wo_act, fp, pub_out_fp_lo);
    }
    let pub_row = CircuitPubRow {
        is_elf_init: b.zero,
        elf_init_addr: b.zero,
        is_extra_ram: b.zero,
        is_ram_step: b.zero,
        pub_in_active: b.ef_mul(hi_0, pub_in_act_lo),
        pub_in_fp: b.ef_mul(hi_0, pub_in_fp_lo),
        pub_out_active: b.ef_mul(hi_32, pub_out_act_lo),
        pub_out_fp: b.ef_mul(hi_32, pub_out_fp_lo),
    };

    let two_rzc_m1: Vec<Wire3> = r_zc.iter().map(|&ri| b.ef_fma(ri, k.f2, b.neg_one)).collect();
    let eq_tau_val = c_eval_eq_precomp(b, &two_rzc_m1, &om_r, &tau);
    let eq_lu_val = c_eval_eq_precomp(b, &two_rzc_m1, &om_r, &r_row_lu);
    let air_eval = c_eval_rv32im_air_l0b_boot(
        b,
        &rc,
        &col_eval,
        &next_full,
        &pub_row,
        cc.chunk_pc_init,
        exit_code_out,
        b.zero,
        b.zero,
        &shared.elf_boot_hash,
        alpha_air,
        k,
        true,
        false,
        Some(&cb),
    );
    let leaf_eval = c_eval_rv32im_leaf_l0b_boot(
        b,
        &rc,
        &col_eval,
        &next_full,
        &pub_row,
        &gp_lu,
        beta_lu,
        &r_group,
        lambda_lu,
        k,
        true,
        false,
        true,
    );
    let t_air = b.ef_mul(eq_tau_val, air_eval);
    let t_leaf = b.ef_mul(eq_lu_val, leaf_eval);
    b.assert_ef_fma_eq(kappa, t_leaf, t_air, zc_claim);

    // 6. Phase 4: 2-Round WHIR Trees (`Cap4` + `Cap9`, `K = [5, 5]`, `Q = [36, 24]`, `mf = 9`)
    let mut z_full = Vec::with_capacity(19);
    for ar in &alphas {
        z_full.extend_from_slice(ar);
    }
    z_full.extend_from_slice(&alphas_fin);

    let cap0_bp: Vec<Wire3> = (0..4).map(|i| b.ef_add(cap0_b[i], cc.y_cap0_4[i])).collect();
    let cap1_bp: Vec<Wire3> = (0..9).map(|i| b.ef_add(cap1_b[i], cc.y_cap1_9[i])).collect();

    let mut uj_vals = Vec::with_capacity(geoms[0].q + geoms[1].q);
    for r in 0..2 {
        let g = geoms[r];
        let w_t = F::two_adic_generator(g.log_n);
        let shift_k = 1u64 << g.k;
        let u_shift = whir_coset_shift(profile, r).pow(shift_k);
        for &lw in &q_lane_ws[r] {
            let idx = b.val_f(lw).0 & ((1u64 << g.tree_h) - 1);
            uj_vals.push(EF::from_base(u_shift.mul(w_t.pow(idx * shift_k))));
        }
    }
    let uj_ws = witness_efs_promoted(b, &uj_vals);
    let t0_uj = &uj_ws[0..geoms[0].q];
    let t1_uj = &uj_ws[geoms[0].q..];

    let mut idx_merkle_pairs: Vec<(Wire3, Wire3, usize)> = Vec::with_capacity(geoms[0].q + geoms[1].q);

    // Round 0 SC + Tree 0 (`Q0 = 36`, `k = 5`, `32 F + 2 salt = 34 F = 4 RATE=11 perms`, `Cap4`)
    for s in 0..geoms[0].k {
        whir_claim = c_sc_step(b, whir_claim, &round_sc_ws[0][s], alphas[0][s], k.neg2);
    }
    let z_suf_0 = &z_full[geoms[0].k..]; // 14 vars
    let two_z0_m1: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_fma(zi, k.f2, b.neg_one)).collect();
    let om_z0: Vec<Wire3> = z_suf_0.iter().map(|&zi| b.ef_sub(b.one, zi)).collect();

    let mut sum_s0 = b.zero;
    let mut sum_w0 = b.zero;
    let mut gp0 = b.ef_mul(gamma_ws[0], gamma_ws[0]);

    for j in 0..geoms[0].q {
        let op = &proof.tree0_openings[j];
        let leaf_idx_val = (b.val_f(q_lane_ws[0][j]).0 & ((1u64 << geoms[0].tree_h) - 1)) as usize;
        // 32 F + 2 salt = 34 F = 3 full RATE=11 chunks + 1 tail chunk [salt[1], 0..0]!
        let mut buf = [F::ZERO; 33];
        buf[0..32].copy_from_slice(&op.leaf);
        buf[32] = op.salt[0];
        let mut leaf_chunks = Vec::with_capacity(3);
        for c_i in 0..3 {
            let off = c_i * RATE;
            let mut ws = b.witness3_batch4([
                [buf[off], buf[off + 1], buf[off + 2]],
                [buf[off + 3], buf[off + 4], buf[off + 5]],
                [buf[off + 6], buf[off + 7], buf[off + 8]],
                [buf[off + 9], buf[off + 10], F::ZERO],
            ]);
            ws[1] = b.promote(ws[1]);
            ws[2] = b.promote(ws[2]);
            leaf_chunks.push(ws);
        }
        let [salt1_raw, _, _, _] = b.witness3_batch4([
            [op.salt[1], F::ZERO, F::ZERO],
            [F::ZERO; 3],
            [F::ZERO; 3],
            [F::ZERO; 3],
        ]);
        let salt1_w = b.lane_fma(salt1_raw, k.mask100, b.zero);

        let z = b.zero;
        b.dm_io_hi_reset(cc.dom_leaf_34, z);
        for c_i in 0..3 {
            b.dm_io_lo(true, leaf_chunks[c_i]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [salt1_w, z, z, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap4(
            b,
            ld_a,
            ld_b,
            &cap0_a,
            &cap0_bp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[0],
            &k.t_idx_c[0],
            k.t_idx_off[0],
            k.t_p3_top[0],
            k,
        );
        idx_merkle_pairs.push((q_lane_ws[0][j], idx_w, 0));

        let mut leaf_ws = Vec::with_capacity(32);
        for c_i in 0..3 {
            for slot in 0..4 {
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
        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(b, &leaf_ws, y_base_inv, &alphas[0], k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t0_uj[j], b.zero, b.one);

        let u_pows = c_pow_vec(b, t0_uj[j], geoms[0].m_next);
        let eq_u = c_eval_eq_precomp(b, &two_z0_m1, &om_z0, &u_pows);
        sum_s0 = b.ef_fma(gp0, fv_unscaled, sum_s0);
        sum_w0 = b.ef_fma(gp0, eq_u, sum_w0);
        if j + 1 < geoms[0].q {
            gp0 = b.ef_mul(gp0, gamma_ws[0]);
        }
    }
    let ood0_pows = c_pow_vec(b, ood_z0, geoms[0].m_next);
    let eq_ood0 = c_eval_eq_precomp(b, &two_z0_m1, &om_z0, &ood0_pows);
    let w_extra_0 = b.ef_fma(gamma_ws[0], eq_ood0, sum_w0);
    let wc_0a = b.ef_fma(gamma_ws[0], mid_ood_y0, whir_claim);
    whir_claim = b.ef_fma(sum_s0, k.inv32, wc_0a);

    // Round 1 SC + Tree 1 (`Q1 = 24`, `k = 5`, `32 EF + 2 salt = 98 F = 11 RATE_EF=9 perms`, `Cap9`)
    for s in 0..geoms[1].k {
        whir_claim = c_sc_step(b, whir_claim, &round_sc_ws[1][s], alphas[1][s], k.neg2);
    }
    let two_af_m1: Vec<Wire3> = alphas_fin.iter().map(|&ai| b.ef_fma(ai, k.f2, b.neg_one)).collect();
    let om_af: Vec<Wire3> = alphas_fin.iter().map(|&ai| b.ef_sub(b.one, ai)).collect();

    let mut sum_s1 = b.zero;
    let mut sum_w1 = b.zero;
    let mut gp1 = gamma_ws[1];

    for j in 0..geoms[1].q {
        let op = &proof.tree_ef_openings[0][j];
        let leaf_idx_val = (b.val_f(q_lane_ws[1][j]).0 & ((1u64 << geoms[1].tree_h) - 1)) as usize;
        let leaf_ws = witness_efs_batch_fan2(b, &op.leaf);
        let [salt_raw, _, _, _] = b.witness3_batch4([
            [op.salt[0], op.salt[1], F::ZERO],
            [F::ZERO; 3],
            [F::ZERO; 3],
            [F::ZERO; 3],
        ]);
        let salt_w = b.lane_fma(salt_raw, k.mask110, b.zero);

        let z = b.zero;
        b.dm_io_hi_reset(k.dom_leaf_98, z);
        for c_i in 0..10 {
            b.dm_io_lo(true, [leaf_ws[3 * c_i], leaf_ws[3 * c_i + 1], leaf_ws[3 * c_i + 2], z]);
            b.dm_permute_body();
        }
        b.dm_io_lo(true, [leaf_ws[30], leaf_ws[31], salt_w, z]);
        b.dm_permute_body();
        let (ld_a, ld_b) = b.dm_add(z, z);

        let (idx_w, y_base_inv) = c_verify_merkle3_to_cap9(
            b,
            ld_a,
            ld_b,
            &cap1_a,
            &cap1_bp,
            leaf_idx_val,
            &op.sibs,
            &k.t_wm1[1],
            &k.t_idx_c[1],
            k.t_idx_off[1],
            k.t_p3_top[1],
            k,
        );
        idx_merkle_pairs.push((q_lane_ws[1][j], idx_w, 1));

        let (fv_unscaled, y_last) = c_fold_leaf_bf_unscaled(b, &leaf_ws, y_base_inv, &alphas[1], k);
        let u_inv = b.ef_mul(y_last, y_last);
        b.assert_ef_fma_eq(u_inv, t1_uj[j], b.zero, b.one);

        let u_pows = c_pow_vec(b, t1_uj[j], profile.m_final());
        let eq_u = c_eval_eq_precomp(b, &two_af_m1, &om_af, &u_pows);
        sum_s1 = b.ef_fma(gp1, fv_unscaled, sum_s1);
        sum_w1 = b.ef_fma(gp1, eq_u, sum_w1);
        if j + 1 < geoms[1].q {
            gp1 = b.ef_mul(gp1, gamma_ws[1]);
        }
    }
    b.end_sponge();
    whir_claim = b.ef_fma(sum_s1, k.inv32, whir_claim);

    for s in 0..profile.m_final() {
        whir_claim = c_sc_step(b, whir_claim, &fin_sc_ws[s], alphas_fin[s], k.neg2);
    }
    let w0_val = c_eval_w0_l0b_boot(b, &z_full, &r_zc, &r_sh, gamma_col, beta_sh, eta, k);
    let w_ex = b.ef_add(w_extra_0, sum_w1);
    let w_final = b.ef_add(w0_val, w_ex);
    let f_fin = c_eval_mono_mle(b, &a_final_ws, &alphas_fin);
    b.assert_ef_fma_eq(w_final, f_fin, b.zero, whir_claim);

    // 7. Phase 5: Wrap-Free `MODE_U11` PoW + Query-Index Checks (`tree_h = [21, 19]`)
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
        if host_checks() && (st0_val & ((1u64 << bits) - 1)) != 0 {
            return Err(format!("L0B_CHUNK_P2 PoW check failed (bits={})", bits));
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

    // Wrap-free query decomposition:
    //   kind=0 (tree_h=21): idx = l0(11) + 2^11*l1(10), top = q0(11) + 2^11*hi32(q1(11)+2^11*q2(11)+2^22*q3(10)), hi32 != 2^32-1
    //   kind=1 (tree_h=19): idx = l0(11) + 2^11*l1(8),  top = (q0(11)+2^11*mid2(2)) + 2^13*hi32(h0(11)+2^11*h1(11)+2^22*h2(10)), hi32 != 2^32-1
    struct ChunkQueryLimbs {
        lane_w: Wire3,
        idx_w: Wire3,
        kind: usize,
        idx_l0: Wire3,
        idx_l1: Wire3,
        lo11: Wire3,
        mid2: Option<Wire3>,
        h0: Wire3,
        h1: Wire3,
        h2: Wire3,
    }
    let mut q_batch = Vec::with_capacity(idx_merkle_pairs.len());
    for (lane_w, idx_w, kind) in idx_merkle_pairs {
        let tree_h = if kind == 0 { 21 } else { 19 };
        let lane_val = b.val_f(lane_w).0;
        let idx_val = b.val_f(idx_w).0;
        let mask = (1u64 << tree_h) - 1;
        if host_checks() && idx_val != (lane_val & mask) {
            return Err(format!("L0B_CHUNK_P2 query idx mismatch: {} != {}", idx_val, lane_val & mask));
        }
        let top_val = lane_val >> tree_h;
        let (lo11_v, mid2_v, hi32_v) = if kind == 0 {
            (top_val & 0x7ff, None, top_val >> 11)
        } else {
            (top_val & 0x7ff, Some((top_val >> 11) & 3), top_val >> 13)
        };
        if host_checks() && hi32_v == 0xFFFF_FFFF {
            return Err("wrap-free chunk query lane top guard triggered".into());
        }
        q_batch.push(ChunkQueryLimbs {
            lane_w,
            idx_w,
            kind,
            idx_l0: b.witness_u11(idx_val & 0x7ff),
            idx_l1: b.witness_u11(idx_val >> 11),
            lo11: b.witness_u11(lo11_v),
            mid2: mid2_v.map(|v| b.witness_u11(v)),
            h0: b.witness_u11(hi32_v & 0x7ff),
            h1: b.witness_u11((hi32_v >> 11) & 0x7ff),
            h2: b.witness_u11(hi32_v >> 22),
        });
    }

    let mut rem_checks = Vec::with_capacity(160);
    for pb in &pow_batch {
        let limb_scales = &k.pow_scales[pb.pow_idx].4;
        let top_max_w = k.pow_scales[pb.pow_idx].5;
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
        if let Some(tmax) = top_max_w {
            rem_checks.push(b.ef_sub(tmax, pb.hi_limbs[5]));
            rem_checks.push(b.ef_sub(tmax, pb.diff_limbs[5]));
        }
    }

    let mut hi_prod = b.one;
    for (qi, qb) in q_batch.iter().enumerate() {
        b.assert_ef_fma_eq(qb.idx_l1, k.pow2_11, qb.idx_l0, qb.idx_w);
        let h01 = b.ef_fma(qb.h1, k.pow2_11, qb.h0);
        let hi32 = b.ef_fma(qb.h2, k.pow2_22, h01);
        rem_checks.push(b.ef_sub(k.f1023, qb.h2));
        if qb.kind == 0 {
            rem_checks.push(b.ef_sub(k.f1023, qb.idx_l1));
            let top_w = b.ef_fma(hi32, k.pow2_11, qb.lo11);
            b.assert_ef_fma_eq(top_w, cc.pow2_21, qb.idx_w, qb.lane_w);
        } else {
            rem_checks.push(b.ef_sub(k.f255, qb.idx_l1));
            let mid2 = qb.mid2.unwrap();
            rem_checks.push(b.ef_sub(k.f3, mid2));
            let lo13 = b.ef_fma(mid2, k.pow2_11, qb.lo11);
            let top_w = b.ef_fma(hi32, k.pow2_13, lo13);
            b.assert_ef_fma_eq(top_w, cc.pow2_19, qb.idx_w, qb.lane_w);
        }
        let d_hi = b.ef_sub(hi32, cc.max_hi32);
        hi_prod = if qi == 0 { d_hi } else { b.ef_mul(hi_prod, d_hi) };
    }
    let inv_hi_prod = b.witness_ef(b.val_ef(hi_prod).inv());
    b.assert_ef_fma_eq(hi_prod, inv_hi_prod, b.zero, b.one);
    for rem_w in rem_checks {
        b.range_u11_check_wire(rem_w);
    }

    Ok(VerifiedChunkChild {
        cb,
        state_in_a,
        state_in_b_only,
        state_out_a,
        state_out_b_only,
        n_pub_out_w,
        io_out_a,
        io_out_b_only,
        is_halt_edge,
    })
}

/// Compile **`IVC_LEAF2`** (`log_rows = 17`, `P128K`): verifies `2 × L0B_CHUNK_P2` adjacent chunks
/// `(left, right)`, enforces state/halted/exit_code/boot/ctx/io_in chaining & `WRITE_OUT` uniqueness,
/// and emits `parent_stmt.hash()[0..5]` in `pub_words[0..5]` (`pub_words[5..16] = 0`) with `v_self_hash = 0`!
pub fn build_ivc_leaf2_trace(
    left_proof: &InnerRv32Proof,
    left_stmt: &PublicStatement,
    right_proof: &InnerRv32Proof,
    right_stmt: &PublicStatement,
    cfg: &InnerWhirConfig,
) -> Result<(L1PlonkTrace, NodeStatement), String> {
    if cfg.profile != InnerProfile::L0B_CHUNK_P2 {
        return Err(format!("build_ivc_leaf2_trace requires L0B_CHUNK_P2, got {}", cfg.profile.name));
    }
    let l_ps = PubStmtBytes::from_statement(left_stmt);
    let r_ps = PubStmtBytes::from_statement(right_stmt);
    let l_cb = left_stmt.chunk.as_ref().ok_or("missing left ChunkBoundary")?;
    let r_cb = right_stmt.chunk.as_ref().ok_or("missing right ChunkBoundary")?;
    let left_node = NodeStatement::from_chunk(
        l_cb,
        left_stmt.prog_hash_gl16,
        left_stmt.ctx,
        l_ps.n_pub_in,
        &l_ps.pub_in,
        l_ps.n_pub_out,
        &l_ps.pub_out,
    );
    let right_node = NodeStatement::from_chunk(
        r_cb,
        right_stmt.prog_hash_gl16,
        right_stmt.ctx,
        r_ps.n_pub_in,
        &r_ps.pub_in,
        r_ps.n_pub_out,
        &r_ps.pub_out,
    );
    let parent_stmt = NodeStatement::merge(&left_node, &right_node, [F::ZERO; 5])?;
    let pub_words = parent_stmt.to_node_pub_words();

    let mut b = L1PlonkBuilder::new_with_log_rows(IvcPlonkProfile::P128K.log_rows, pub_words);
    let k = Consts::new(&mut b, cfg);
    let cc = k.chunk_c.as_ref().unwrap();

    // Consume `pub_words[0..16]` via `TAG_PUB`
    let pub_out_w: [Wire3; 16] = std::array::from_fn(|i| b.pub_consume(i));

    // Witness shared `(elf_boot_hash[5], ctx[4], in_act[8], pub_in[8])` ONCE for both children!
    let eb_ws = witness_efs_promoted(
        &mut b,
        &[
            EF([left_stmt.prog_hash_gl16[0], left_stmt.prog_hash_gl16[1], left_stmt.prog_hash_gl16[2]]),
            EF([left_stmt.prog_hash_gl16[3], left_stmt.prog_hash_gl16[4], F::ZERO]),
            EF([left_stmt.ctx[0], left_stmt.ctx[1], left_stmt.ctx[2]]),
            EF([left_stmt.ctx[3], F::ZERO, F::ZERO]),
        ],
    );
    let elf_boot_a = eb_ws[0];
    let elf_boot_b_only = b.lane_fma(eb_ws[1], k.mask110, b.zero);
    let [eb0, eb1, eb2] = b.unpack3(elf_boot_a);
    let [eb3, eb4, _] = b.unpack3(elf_boot_b_only);
    let elf_boot_hash = [b.promote(eb0), b.promote(eb1), eb2, b.promote(eb3), b.promote(eb4)];

    let ctx_a = eb_ws[2];
    let [cx0, cx1, cx2] = b.unpack3(ctx_a);
    let [cx3_r, _, _] = b.unpack3(eb_ws[3]);
    let ctx_w = [b.promote(cx0), b.promote(cx1), cx2, b.promote(cx3_r)];

    // Range-check `ctx[0..4] < 2^56` & split into 8 u32 words
    let mut ctx_u11 = Vec::with_capacity(24);
    for i in 0..4 {
        let v = left_stmt.ctx[i].0;
        if host_checks() && v >= (1u64 << 56) {
            return Err(format!("ctx[{}] >= 2^56", i));
        }
        let lo = v & 0xFFFF_FFFF;
        let hi = v >> 32;
        ctx_u11.push(b.witness_u11(lo & 0x7ff));
        ctx_u11.push(b.witness_u11((lo >> 11) & 0x7ff));
        ctx_u11.push(b.witness_u11((lo >> 22) & 0x3ff));
        ctx_u11.push(b.witness_u11(hi & 0x7ff));
        ctx_u11.push(b.witness_u11((hi >> 11) & 0x7ff));
        ctx_u11.push(b.witness_u11((hi >> 22) & 0x3));
    }
    let mut ctx_words_w = [b.zero; 8];
    let mut ctx_rems = Vec::with_capacity(8);
    for i in 0..4 {
        let base = 6 * i;
        ctx_rems.push(b.ef_sub(k.f1023, ctx_u11[base + 2]));
        ctx_rems.push(b.ef_sub(k.f3, ctx_u11[base + 5]));
        let lo_a = b.ef_fma(ctx_u11[base + 1], k.pow2_11, ctx_u11[base]);
        let lo_w = b.ef_fma(ctx_u11[base + 2], k.pow2_22, lo_a);
        let hi_a = b.ef_fma(ctx_u11[base + 4], k.pow2_11, ctx_u11[base + 3]);
        let hi_w = b.ef_fma(ctx_u11[base + 5], k.pow2_22, hi_a);
        b.assert_ef_fma_eq(hi_w, k.pow2_32, lo_w, ctx_w[i]);
        ctx_words_w[2 * i] = lo_w;
        ctx_words_w[2 * i + 1] = hi_w;
    }
    for r in ctx_rems {
        b.range_u11_check_wire(r);
    }

    // Witness `in_act[0..8]` + `pub_in[0..8]` and compute `io_in_empty`
    let mut in_act_f = [F::ZERO; MAX_PUB_IN];
    for i in 0..(l_ps.n_pub_in as usize) {
        in_act_f[i] = F::ONE;
    }
    let [ia_v0_r, ia_v1_r, ia_v2_r, _] = b.witness3_batch4([
        [in_act_f[0], in_act_f[1], in_act_f[2]],
        [in_act_f[3], in_act_f[4], in_act_f[5]],
        [in_act_f[6], in_act_f[7], F::ZERO],
        [F::ZERO; 3],
    ]);
    let ia_v0 = b.promote(ia_v0_r);
    let ia_v1 = b.promote(ia_v1_r);
    let ia_v2 = b.promote(ia_v2_r);
    for &v in &[ia_v0, ia_v1, ia_v2] {
        b.assert_bool3(v);
    }
    let [ia0, ia1, ia2] = b.unpack3(ia_v0);
    let [ia3, ia4, ia5] = b.unpack3(ia_v1);
    let [ia6, ia7, _] = b.unpack3(ia_v2);
    let in_act: [Wire3; 8] = [
        b.promote(ia0), b.promote(ia1), ia2, b.promote(ia3),
        b.promote(ia4), ia5, b.promote(ia6), b.promote(ia7),
    ];
    for i in 0..7 {
        let om_i = b.ef_sub(b.one, in_act[i]);
        b.assert_ef_fma_eq(in_act[i + 1], om_i, b.zero, b.zero);
    }
    let mut n_pub_in_w = in_act[0];
    for i in 1..8 {
        n_pub_in_w = b.ef_add(n_pub_in_w, in_act[i]);
    }
    let pi_packed = witness_efs_promoted(
        &mut b,
        &[
            EF([F(l_ps.pub_in[0] as u64), F(l_ps.pub_in[1] as u64), F(l_ps.pub_in[2] as u64)]),
            EF([F(l_ps.pub_in[3] as u64), F(l_ps.pub_in[4] as u64), F(l_ps.pub_in[5] as u64)]),
            EF([F(l_ps.pub_in[6] as u64), F(l_ps.pub_in[7] as u64), F::ZERO]),
        ],
    );
    let [pi0, pi1, pi2] = b.unpack3(pi_packed[0]);
    let [pi3, pi4, pi5] = b.unpack3(pi_packed[1]);
    let [pi6, pi7, _] = b.unpack3(pi_packed[2]);
    let pub_in_w: [Wire3; 8] = [
        b.promote(pi0), b.promote(pi1), pi2, b.promote(pi3),
        b.promote(pi4), pi5, b.promote(pi6), b.promote(pi7),
    ];
    for i in 0..8 {
        let om_in = b.ef_sub(b.one, in_act[i]);
        b.assert_ef_fma_eq(om_in, pub_in_w[i], b.zero, b.zero);
    }
    let zero_out = [(b.zero, b.zero); 8];
    let (io_in_a, io_in_b_only) = c_hash_io_gl16(&mut b, k.dom_io_pub, &pub_in_w, &zero_out);

    let shared = SharedChunkPub {
        elf_boot_hash,
        elf_boot_a,
        elf_boot_b_only,
        ctx_w,
        ctx_a,
        ctx_words_w,
        in_act,
        n_pub_in_w,
        pub_in_w,
        io_in_a,
        io_in_b_only,
    };

    // Verify BOTH `L0B_CHUNK_P2` children!
    let left = compile_l0b_chunk_child(&mut b, &k, &shared, left_proof, left_stmt, cfg)?;
    let right = compile_l0b_chunk_child(&mut b, &k, &shared, right_proof, right_stmt, cfg)?;

    // Chaining equalities: `L.state_out == R.state_in`, `L.halted_out == R.halted_in`, `L.exit_code_out == R.exit_code_in`
    b.assert_eq(left.state_out_a, right.state_in_a);
    b.assert_eq(left.state_out_b_only, right.state_in_b_only);
    b.assert_eq(left.cb.halted_out, right.cb.halted_in);
    b.assert_eq(left.cb.exit_code_out, right.cb.exit_code_in);

    // `WRITE_OUT` uniqueness across `(L, R)`: cannot halt twice!
    b.assert_ef_fma_eq(left.is_halt_edge, right.is_halt_edge, b.zero, b.zero);
    let d_out_a = b.ef_sub(left.io_out_a, right.io_out_a);
    let p_io_out_a = b.ef_fma(left.is_halt_edge, d_out_a, right.io_out_a);
    let d_out_b = b.ef_sub(left.io_out_b_only, right.io_out_b_only);
    let p_io_out_b = b.ef_fma(left.is_halt_edge, d_out_b, right.io_out_b_only);
    let d_npub = b.ef_sub(left.n_pub_out_w, right.n_pub_out_w);
    let p_n_pub_out = b.ef_fma(left.is_halt_edge, d_npub, right.n_pub_out_w);

    // Pack parent `NodeStatement` (`14` EFs, `v_self_hash = 0`), hash via `c_hash_node_statement`, bind `pub_out_w`!
    let ex2 = b.ef_x2;
    let p_ef1 = b.ef_fma(left.cb.halted_in, ex2, left.state_in_b_only);
    let p_ef3 = b.ef_fma(right.cb.halted_out, ex2, right.state_out_b_only);
    let p_ef5 = b.ef_fma(left.cb.exit_code_in, ex2, shared.elf_boot_b_only);
    let p_ef7 = b.ef_mul(right.cb.exit_code_out, ex2); // v_self_hash = 0!
    let p_ef9 = b.pack3(shared.ctx_w[3], shared.n_pub_in_w, p_n_pub_out);
    let p_ef11 = b.ef_fma(cc.dom_ivc_node, ex2, shared.io_in_b_only);

    let parent_efs = [
        left.state_in_a,
        p_ef1,
        right.state_out_a,
        p_ef3,
        shared.elf_boot_a,
        p_ef5,
        b.zero,
        p_ef7,
        shared.ctx_a,
        p_ef9,
        shared.io_in_a,
        p_ef11,
        p_io_out_a,
        p_io_out_b,
    ];
    let (ph_a, ph_b) = c_hash_node_statement(&mut b, &parent_efs, cc.dom_leaf_42);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inner_rv32im::{load_guest_instance, prove_inner_rv32, verify_inner_rv32, ProofDefect};
    use crate::l1_plonk::{
        failing_rows, pub_stmt_16_to_bytes, verify_l1_plonk_trace_direct, with_record_only, L1P_N_COLS_P,
    };
    use crate::outer_whir_plonk::{prove_outer_plonk, verify_outer_plonk, OuterPlonkConfig};
    use std::time::Instant;

    #[test]
    fn test_l0b_1tree_direct_into_unchanged_l1_plonk_32k_all_three_elfs_and_tampers() {
        let cfg_l0 = InnerWhirConfig::dev_pow8_l0b_1tree_lb9();
        let cfg_l1 = OuterPlonkConfig::uniform_pow(8);

        let mut first_p_rows: Option<Vec<[F; L1P_N_COLS_P]>> = None;
        let mut first_rt_pre: Option<[u8; 32]> = None;
        let mut saved_sha256: Option<(InnerRv32Proof, PublicStatement)> = None;

        for prog in ["sha256", "rust_sha256", "rust_rollup_compact"] {
            let (_elf, exec, stmt, rv_trace) =
                load_guest_instance(prog, Some(InnerProfile::L0B_1TREE_LB9_2R));
            let tp0 = Instant::now();
            let proof_l0 = prove_inner_rv32(&rv_trace, &stmt, 0x3342_3154_0000_0001, &cfg_l0, ProofDefect::None);
            let l0_ms = tp0.elapsed().as_secs_f64() * 1000.0;
            verify_inner_rv32(&proof_l0, &stmt, &cfg_l0).expect("native L0b 1-tree verify failed");

            let tb = Instant::now();
            let (trace_l1, bd) = build_l0b_l1_plonk_trace(&proof_l0, &stmt, &cfg_l0)
                .unwrap_or_else(|e| panic!("{prog} build_l0b_l1_plonk_trace failed: {e}"));
            let build_ms = tb.elapsed().as_secs_f64() * 1000.0;
            assert!(
                bd.total_used <= L1P_N_ROWS,
                "{prog} exceeded L1_PLONK_32K rows: {} > {}",
                bd.total_used,
                L1P_N_ROWS
            );
            verify_l1_plonk_trace_direct(&trace_l1)
                .unwrap_or_else(|e| panic!("{prog} direct L1_PLONK_32K trace failed: {e}"));

            if let Some(ref p0) = first_p_rows {
                assert_eq!(
                    &trace_l1.p_rows, p0,
                    "p_rows (universal RT_PRE) MUST be 100% bit-identical for {}!",
                    prog
                );
            } else {
                first_p_rows = Some(trace_l1.p_rows.clone());
            }

            let tp1 = Instant::now();
            let (outer_proof, stats) =
                prove_outer_plonk(&trace_l1, cfg_l1).expect("prove_outer_plonk failed");
            let l1_ms = tp1.elapsed().as_secs_f64() * 1000.0;
            let rt_pre = stats.rt_pre;
            let rt_pre_hex: String = rt_pre.iter().map(|b| format!("{:02x}", b)).collect();
            assert_eq!(
                rt_pre_hex,
                "0419f01f40d2141fb3376ef5ec9a5d53c45bf7950703ed6678780457ec20e4a2",
                "RT_PRE_3B_DEV8 drifted from published tx.mjs constant for {}!",
                prog
            );
            if let Some(r0) = first_rt_pre {
                assert_eq!(rt_pre, r0, "RT_PRE mismatch for {}", prog);
            } else {
                first_rt_pre = Some(rt_pre);
            }
            let pub_bytes = pub_stmt_16_to_bytes(&trace_l1.pub_words);
            verify_outer_plonk(&outer_proof, &rt_pre, &pub_bytes, &cfg_l1)
                .unwrap_or_else(|e| panic!("{prog} verify_outer_plonk failed: {e}"));

            eprintln!(
                "[L0b-1tree->L1_32K {} dev8] cyc={} | used={}/32768 (spare={}) | c={} pub={} tr={} air={} wh={} p5={} | L0={:.0}ms build={:.0}ms L1={:.0}ms",
                prog, exec.steps.len(), bd.total_used, bd.spare_rows,
                bd.after_consts, bd.after_pub_io - bd.after_consts,
                bd.after_transcript - bd.after_pub_io, bd.after_air_zc - bd.after_transcript,
                bd.after_whir - bd.after_air_zc, bd.after_phase5 - bd.after_whir,
                l0_ms, build_ms, l1_ms,
            );

            if prog == "sha256" {
                saved_sha256 = Some((proof_l0, stmt));
            }
        }

        // 14 Adversarial mutations on `L0B_1TREE_LB9_2R` proof/statement -> ALL must fail in L1_PLONK_32K!
        let (good_p, good_s) = saved_sha256.unwrap();
        let good_p_rows = first_p_rows.as_ref().unwrap();
        let must_fail = |name: &str, p: InnerRv32Proof, s: PublicStatement| {
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let (tr, _) = build_l0b_l1_plonk_trace(&p, &s, &cfg_l0)?;
                verify_l1_plonk_trace_direct(&tr)
            }));
            let failed = match res {
                Err(_) => true,
                Ok(Err(_)) => true,
                Ok(Ok(())) => false,
            };
            assert!(failed, "ADVERSARIAL TAMPER '{}' UNEXPECTEDLY PASSED!", name);

            // Again with the builder's own value checks off, so the circuit constraints decide.
            let (tr, bd) = with_record_only(|| build_l0b_l1_plonk_trace(&p, &s, &cfg_l0))
                .unwrap_or_else(|e| panic!("{name}: builder stopped before the circuit check: {e}"));
            assert_eq!(&tr.p_rows, good_p_rows, "{name}: circuit layout changed");
            assert!(verify_l1_plonk_trace_direct(&tr).is_err(), "{name}: accepted by the circuit constraints");
            let rows = failing_rows(&tr);
            let ends = [bd.after_consts, bd.after_pub_io, bd.after_transcript, bd.after_air_zc, bd.after_whir, bd.after_phase5];
            let per_phase: Vec<usize> = (0..6)
                .map(|i| rows.iter().filter(|&&r| r < ends[i] && (i == 0 || r >= ends[i - 1])).count())
                .collect();
            eprintln!("[L0b circuit] {name:<16} rejected, failing rows [const pub transcript air whir pow/query] = {per_phase:?}");
        };

        // 1. Wrong PROG_HASH_GL16
        let mut s1 = good_s.clone();
        s1.prog_hash_gl16[0] = s1.prog_hash_gl16[0].add(F::ONE);
        must_fail("prog_hash_gl16", good_p.clone(), s1);

        // 2. Wrong pc_init
        let mut s2 = good_s.clone();
        s2.pc_init ^= 4;
        must_fail("pc_init", good_p.clone(), s2);

        // 3. Wrong exit_code
        let mut s3 = good_s.clone();
        s3.exit_code ^= 1;
        must_fail("exit_code", good_p.clone(), s3);

        // 4. Wrong ctx limb
        let mut s4 = good_s.clone();
        s4.ctx[0] = s4.ctx[0].add(F::ONE);
        must_fail("ctx_limb", good_p.clone(), s4);

        // 5. Wrong pub_out word
        let mut s5 = good_s.clone();
        s5.pub_outputs[0].1 ^= 1;
        must_fail("pub_out", good_p.clone(), s5);

        // 6. Wrong elf_max_addr
        let mut p6 = good_p.clone();
        p6.elf_max_addr ^= 4;
        must_fail("elf_max_addr", p6, good_s.clone());

        // 7. Wrong n_elf_init
        let mut p7 = good_p.clone();
        p7.n_elf_init += 1;
        must_fail("n_elf_init", p7, good_s.clone());

        // 8. Wrong cap0 digest
        let mut p8 = good_p.clone();
        p8.cap0[0][0] = p8.cap0[0][0].add(F::ONE);
        must_fail("cap0", p8, good_s.clone());

        // 9. Wrong mid_caps[0] digest
        let mut p9 = good_p.clone();
        p9.mid_caps[0][0][0] = p9.mid_caps[0][0][0].add(F::ONE);
        must_fail("cap1", p9, good_s.clone());

        // 10. Wrong Tree 0 leaf
        let mut p10 = good_p.clone();
        p10.tree0_openings[0].leaf[0] = p10.tree0_openings[0].leaf[0].add(F::ONE);
        must_fail("tree0_leaf", p10, good_s.clone());

        // 11. Wrong Tree 1 sibling
        let mut p11 = good_p.clone();
        p11.tree_ef_openings[0][0].sibs[0][0][0] = p11.tree_ef_openings[0][0].sibs[0][0][0].add(F::ONE);
        must_fail("tree1_sib", p11, good_s.clone());

        // 12. Wrong a_final
        let mut p12 = good_p.clone();
        p12.a_final[0] = p12.a_final[0].add(EF::ONE);
        must_fail("a_final", p12, good_s.clone());

        // 13. Wrong fold PoW nonce
        let mut p13 = good_p.clone();
        p13.round_fold_pow[0] ^= 1;
        must_fail("fold_pow", p13, good_s.clone());

        // 14. Wrong mid_ood_y[0]
        let mut p14 = good_p.clone();
        p14.mid_ood_y[0] = p14.mid_ood_y[0].add(EF::ONE);
        must_fail("mid_ood_y_0", p14, good_s.clone());

        // 15..29: further proof fields the circuit reads
        let ef1 = |x: &mut EF| *x = x.add(EF::ONE);
        type Change<'a> = (&'a str, Box<dyn Fn(&mut InnerRv32Proof) + 'a>);
        let more: Vec<Change> = vec![
            ("gkr4_output", Box::new(|p| ef1(&mut p.gkr4.pl0))),
            ("gkr4_sumcheck", Box::new(|p| ef1(&mut p.gkr4.layers[0].sc_polys[0][0]))),
            ("gkr4_children", Box::new(|p| ef1(&mut p.gkr4.layers[0].children[0]))),
            ("zc_sc", Box::new(|p| ef1(&mut p.zc_sc[0][0]))),
            ("zc_sc_deg9_hi", Box::new(|p| ef1(&mut p.zc_sc_deg9_hi.as_mut().unwrap()[0]))),
            ("col_eval", Box::new(|p| ef1(&mut p.col_eval[0]))),
            ("next_eval", Box::new(|p| ef1(&mut p.next_eval[0]))),
            ("next_eval_boot", Box::new(|p| ef1(&mut p.next_eval_boot_hi.as_mut().unwrap()[0]))),
            ("sh_sc", Box::new(|p| ef1(&mut p.sh_sc[0][0]))),
            ("sigma_shift", Box::new(|p| ef1(&mut p.sigma_shift))),
            ("round_sc", Box::new(|p| ef1(&mut p.round_sc[0][0][0]))),
            ("query_pow", Box::new(|p| p.round_query_pow[0] ^= 1)),
            ("fin_sc", Box::new(|p| ef1(&mut p.fin_sc[0][0]))),
            ("tree0_sib", Box::new(|p| p.tree0_openings[0].sibs[0][0][0] = p.tree0_openings[0].sibs[0][0][0].add(F::ONE))),
            ("tree1_leaf", Box::new(|p| ef1(&mut p.tree_ef_openings[0][0].leaf[0]))),
        ];
        for (name, change) in &more {
            let mut p = good_p.clone();
            change(&mut p);
            must_fail(name, p, good_s.clone());
        }

        eprintln!("[L0b-1tree->L1_32K] 3 ELFs share one RT_PRE; 29/29 changed proofs rejected by builder and circuit");
    }

    #[test]
    fn test_l0b_1tree_p2_direct_into_unchanged_l1_plonk_32k_and_tampers() {
        use crate::rv32im_air::{C_A0, C_NEW_RD, C_X0};

        let cfg_l0 = InnerWhirConfig::dev_pow8_l0b_1tree_p2();
        let cfg_l1 = OuterPlonkConfig::uniform_pow(8);

        let mut first_p_rows: Option<Vec<[F; L1P_N_COLS_P]>> = None;
        let mut first_rt_pre: Option<[u8; 32]> = None;
        let mut saved_p2 = None;
        let mut saved_pq_stmt: Option<PublicStatement> = None;

        for prog in ["rust_rollup_p2", "rust_rollup_pq_signed"] {
            let (_elf, exec, stmt, rv_trace) =
                load_guest_instance(prog, Some(InnerProfile::L0B_1TREE_P2));
            let tp0 = Instant::now();
            let proof_l0 = prove_inner_rv32(&rv_trace, &stmt, 0x3342_5032_0000_0001, &cfg_l0, ProofDefect::None);
            let l0_ms = tp0.elapsed().as_secs_f64() * 1000.0;
            verify_inner_rv32(&proof_l0, &stmt, &cfg_l0)
                .unwrap_or_else(|e| panic!("native L0B_1TREE_P2 verify failed for {prog}: {e}"));

            let tb = Instant::now();
            let (trace_l1, bd) = build_l0b_l1_plonk_trace(&proof_l0, &stmt, &cfg_l0)
                .unwrap_or_else(|e| panic!("{prog} build_l0b_l1_plonk_trace failed: {e}"));
            let build_ms = tb.elapsed().as_secs_f64() * 1000.0;
            assert!(
                bd.total_used <= L1P_N_ROWS,
                "{prog} exceeded L1_PLONK_32K rows: {} > {}",
                bd.total_used,
                L1P_N_ROWS
            );
            verify_l1_plonk_trace_direct(&trace_l1)
                .unwrap_or_else(|e| panic!("{prog} direct L1_PLONK_32K trace failed: {e}"));

            if let Some(ref p0) = first_p_rows {
                assert_eq!(
                    &trace_l1.p_rows, p0,
                    "p_rows (universal RT_PRE_3B_P2) MUST be 100% bit-identical for {}!",
                    prog
                );
            } else {
                first_p_rows = Some(trace_l1.p_rows.clone());
            }

            let tp1 = Instant::now();
            let (outer_proof, stats) =
                prove_outer_plonk(&trace_l1, cfg_l1).expect("prove_outer_plonk failed");
            let l1_ms = tp1.elapsed().as_secs_f64() * 1000.0;
            let rt_pre = stats.rt_pre;
            if let Some(r0) = first_rt_pre {
                assert_eq!(rt_pre, r0, "RT_PRE_3B_P2 mismatch for {}", prog);
            } else {
                first_rt_pre = Some(rt_pre);
            }
            let pub_bytes = pub_stmt_16_to_bytes(&trace_l1.pub_words);
            verify_outer_plonk(&outer_proof, &rt_pre, &pub_bytes, &cfg_l1)
                .unwrap_or_else(|e| panic!("{prog} verify_outer_plonk failed: {e}"));

            eprintln!(
                "[L0b-P2->L1_32K {} dev8] cyc={} p2={} | used={}/32768 (spare={}) | c={} pub={} tr={} air={} wh={} p5={} | L0={:.0}ms build={:.0}ms L1={:.0}ms | RT_PRE={}",
                prog, exec.steps.len(), exec.p2_calls.len(), bd.total_used, bd.spare_rows,
                bd.after_consts, bd.after_pub_io - bd.after_consts,
                bd.after_transcript - bd.after_pub_io, bd.after_air_zc - bd.after_transcript,
                bd.after_whir - bd.after_air_zc, bd.after_phase5 - bd.after_whir,
                l0_ms, build_ms, l1_ms,
                rt_pre.iter().map(|b| format!("{:02x}", b)).collect::<String>(),
            );

            if prog == "rust_rollup_p2" {
                saved_p2 = Some((proof_l0, stmt, rv_trace, (exec.p2_calls[0].clk - 1) as usize));
            } else {
                saved_pq_stmt = Some(stmt);
            }
        }

        let (good_p, good_s, good_rv_trace, p2_exec_row) = saved_p2.unwrap();
        let pq_stmt = saved_pq_stmt.unwrap();
        let good_p_rows = first_p_rows.as_ref().unwrap();
        let must_fail = |name: &str, p: InnerRv32Proof, s: PublicStatement| {
            let (tr, bd) = with_record_only(|| build_l0b_l1_plonk_trace(&p, &s, &cfg_l0))
                .unwrap_or_else(|e| panic!("{name}: builder stopped before circuit check: {e}"));
            assert_eq!(&tr.p_rows, good_p_rows, "{name}: circuit layout changed");
            assert!(
                verify_l1_plonk_trace_direct(&tr).is_err(),
                "ADVERSARIAL TAMPER '{name}' UNEXPECTEDLY ACCEPTED BY CIRCUIT!"
            );
            let rows = failing_rows(&tr);
            let ends = [bd.after_consts, bd.after_pub_io, bd.after_transcript, bd.after_air_zc, bd.after_whir, bd.after_phase5];
            let per_phase: Vec<usize> = (0..6)
                .map(|i| rows.iter().filter(|&&r| r < ends[i] && (i == 0 || r >= ends[i - 1])).count())
                .collect();
            eprintln!("[L0b-P2 circuit] {name:<20} rejected, failing rows [const pub transcript air whir pow/query] = {per_phase:?}");
        };

        // 1..15: Statement, cross-program, and proof-field tampers
        let mut s_ph = good_s.clone();
        s_ph.prog_hash_gl16[0] = s_ph.prog_hash_gl16[0].add(F::ONE);
        must_fail("prog_hash_gl16", good_p.clone(), s_ph);

        let mut s_pc = good_s.clone();
        s_pc.pc_init ^= 4;
        must_fail("pc_init", good_p.clone(), s_pc);

        let mut s_ec = good_s.clone();
        s_ec.exit_code ^= 1;
        must_fail("exit_code", good_p.clone(), s_ec);

        let mut s_ctx = good_s.clone();
        s_ctx.ctx[0] = s_ctx.ctx[0].add(F::ONE);
        must_fail("ctx_limb", good_p.clone(), s_ctx);

        let mut s_out = good_s.clone();
        s_out.pub_outputs[0].1 ^= 1;
        must_fail("pub_out", good_p.clone(), s_out);

        // Cross-program statement tamper (`rust_rollup_p2` proof paired with `rust_rollup_pq_signed` statement)
        must_fail("cross_program", good_p.clone(), pq_stmt);

        let ef1 = |x: &mut EF| *x = x.add(EF::ONE);
        type Change<'a> = (&'a str, Box<dyn Fn(&mut InnerRv32Proof) + 'a>);
        let proof_tampers: Vec<Change> = vec![
            ("elf_max_addr", Box::new(|p| p.elf_max_addr ^= 4)),
            ("n_elf_init", Box::new(|p| p.n_elf_init += 1)),
            ("cap0", Box::new(|p| p.cap0[0][0] = p.cap0[0][0].add(F::ONE))),
            ("cap1", Box::new(|p| p.mid_caps[0][0][0] = p.mid_caps[0][0][0].add(F::ONE))),
            ("tree0_leaf", Box::new(|p| p.tree0_openings[0].leaf[0] = p.tree0_openings[0].leaf[0].add(F::ONE))),
            ("tree1_sib", Box::new(|p| p.tree_ef_openings[0][0].sibs[0][0][0] = p.tree_ef_openings[0][0].sibs[0][0][0].add(F::ONE))),
            ("a_final", Box::new(|p| ef1(&mut p.a_final[0]))),
            ("fold_pow", Box::new(|p| p.round_fold_pow[0] ^= 1)),
            ("mid_ood_y_0", Box::new(|p| ef1(&mut p.mid_ood_y[0]))),
            ("col_eval", Box::new(|p| ef1(&mut p.col_eval[0]))),
            ("next_eval_boot", Box::new(|p| ef1(&mut p.next_eval_boot_hi.as_mut().unwrap()[0]))),
            ("zc_sc_deg9_hi", Box::new(|p| ef1(&mut p.zc_sc_deg9_hi.as_mut().unwrap()[0]))),
            ("gkr4_output", Box::new(|p| ef1(&mut p.gkr4.pl0))),
        ];
        for (name, change) in &proof_tampers {
            let mut p = good_p.clone();
            change(&mut p);
            must_fail(name, p, good_s.clone());
        }

        // 20..34: P2-specific malicious RV32IM trace tampers (prove mutated trace -> feed into L1_PLONK_32K!)
        let p2_s0_row = 4096usize;
        let p2_io0_row = 4100usize;
        let p2_io1_row = 4101usize;

        let trace_tampers: Vec<(&str, usize, usize)> = vec![
            ("p2_S_out_dm_ff", 4, p2_io0_row),         // tamper S_out[0] on p2_io_0
            ("p2_S_in_perm", 0, p2_s0_row),            // tamper S_in[0] on p2_s0 (TAG_P2_IN + perm)
            ("p2_TAG_P2_CALL_ptr", 8, p2_io0_row),     // tamper in_ptr on p2_io_0 (TAG_P2_CALL)
            ("p2_new_rd_ne_old", C_NEW_RD, p2_exec_row), // tamper new_rd on ECALL a7=4 (Critical #1)
            ("p2_unaligned_ptr", C_X0, p2_exec_row),   // tamper alignment witness x0 on ECALL a7=4
            ("p2_is_hi_max_lt_P", 24, p2_io0_row),     // tamper is_hi_max canonical < P flag
            ("p2_write_lo_word", C_A0, p2_io0_row),    // tamper lo_g byte 0 (TAG_RAM write + S_out)
            ("p2_s0_dom_guest_p2", 32, p2_s0_row),     // tamper DOMAIN_GUEST_P2 on p2_s0
            ("p2_s0_zero_lane", 33, p2_s0_row),        // tamper zero-padded lane on p2_s0
            ("p2_s3_io0_handoff", 0, p2_io0_row),      // tamper p2_s3 -> p2_io_0 S_perm[0] handoff
            ("p2_io_trans_in_ptr", 8, p2_io1_row),     // tamper is_p2_io_trans in_ptr step (+16)
            ("p2_io_trans_active", 11, p2_io1_row),    // tamper is_p2_io_trans is_active carry
            ("p2_ecall_ptr_bound", C_X0 + 2, p2_exec_row), // tamper ECALL < 0xFF00_0000 bound witness
            ("p2_ram_r_prev_ts", 16, p2_io0_row),      // tamper P2 RAM read prev_ts (G6/G7/G11)
            ("p2_ram_w_prev_ts", 20, p2_io0_row),      // tamper P2 RAM write prev_ts (G7/G14)
        ];
        for (name, col_idx, row_idx) in trace_tampers {
            let mut bad_tr = good_rv_trace.clone();
            bad_tr[row_idx][col_idx] = bad_tr[row_idx][col_idx].add(F::ONE);
            let bad_p = prove_inner_rv32(&bad_tr, &good_s, 0x3342_5032_0000_0099, &cfg_l0, ProofDefect::None);
            assert!(
                verify_inner_rv32(&bad_p, &good_s, &cfg_l0).is_err(),
                "native verifier unexpectedly accepted trace tamper {name}"
            );
            must_fail(name, bad_p, good_s.clone());
        }

        eprintln!("[L0b-P2->L1_32K] 2 Rust ELFs share universal RT_PRE_3B_P2; 34/34 circuit tampers rejected!");
    }

    #[test]
    fn test_l0b_m19_zk_p2_stage5_direct_into_unchanged_l1_plonk_32k_and_tampers() {
        let profile = InnerProfile::L0B_M19_ZK_P2;
        let cfg_l0 = InnerWhirConfig::dev_pow8_l0b_m19_zk_p2();
        let cfg_l1 = OuterPlonkConfig::uniform_pow(8);

        let mut first_p_rows: Option<Vec<[F; L1P_N_COLS_P]>> = None;
        let mut first_rt_pre: Option<[u8; 32]> = None;
        let mut saved_pool: Option<(InnerRv32Proof, PublicStatement, Vec<[F; N_COLS]>)> = None;
        let mut saved_rollup_stmt: Option<PublicStatement> = None;

        for prog in ["private_pool", "private_rollup"] {
            let (_elf, exec, stmt, rv_trace) = load_guest_instance(prog, Some(profile));
            let tp0 = Instant::now();
            let proof_l0 = prove_inner_rv32(&rv_trace, &stmt, 0x5741_4745_3500_0001, &cfg_l0, ProofDefect::None);
            let l0_ms = tp0.elapsed().as_secs_f64() * 1000.0;
            verify_inner_rv32(&proof_l0, &stmt, &cfg_l0)
                .unwrap_or_else(|e| panic!("native L0B_M19_ZK_P2 verify failed for {prog}: {e}"));

            let tb = Instant::now();
            let (trace_l1, bd) = build_l0b_l1_plonk_trace(&proof_l0, &stmt, &cfg_l0)
                .unwrap_or_else(|e| panic!("{prog} build_l0b_l1_plonk_trace failed: {e}"));
            let build_ms = tb.elapsed().as_secs_f64() * 1000.0;
            assert!(
                bd.total_used <= L1P_N_ROWS,
                "{prog} exceeded Stage 5 L1_PLONK_32K row budget: {} > {}",
                bd.total_used,
                L1P_N_ROWS
            );
            verify_l1_plonk_trace_direct(&trace_l1)
                .unwrap_or_else(|e| panic!("{prog} direct L1_PLONK_32K trace failed: {e}"));

            if let Some(ref p0) = first_p_rows {
                assert_eq!(
                    &trace_l1.p_rows, p0,
                    "p_rows (universal RT_PRE_5_DEV8) MUST be 100% bit-identical for {}!",
                    prog
                );
            } else {
                first_p_rows = Some(trace_l1.p_rows.clone());
            }

            let tp1 = Instant::now();
            let (outer_proof, stats) =
                prove_outer_plonk(&trace_l1, cfg_l1).expect("prove_outer_plonk failed");
            let l1_ms = tp1.elapsed().as_secs_f64() * 1000.0;
            let rt_pre = stats.rt_pre;
            if let Some(r0) = first_rt_pre {
                assert_eq!(rt_pre, r0, "RT_PRE_5_DEV8 mismatch for {}", prog);
            } else {
                first_rt_pre = Some(rt_pre);
            }
            let pub_bytes = pub_stmt_16_to_bytes(&trace_l1.pub_words);
            verify_outer_plonk(&outer_proof, &rt_pre, &pub_bytes, &cfg_l1)
                .unwrap_or_else(|e| panic!("{prog} verify_outer_plonk failed: {e}"));

            eprintln!(
                "[Stage5 L0b-m19-zk-p2->L1_32K {} dev8] rom={}/512 init={}/512 cyc={}/2048 p2={}/64 | used={}/32768 (spare={}) | c={} pub={} tr={} air={} wh={} p5={} | L0={:.0}ms build={:.0}ms L1={:.0}ms | RT_PRE_5_DEV8={}",
                prog, stmt.rom.len(), stmt.elf_init.len(), exec.steps.len(), exec.p2_calls.len(),
                bd.total_used, bd.spare_rows,
                bd.after_consts, bd.after_pub_io - bd.after_consts,
                bd.after_transcript - bd.after_pub_io, bd.after_air_zc - bd.after_transcript,
                bd.after_whir - bd.after_air_zc, bd.after_phase5 - bd.after_whir,
                l0_ms, build_ms, l1_ms,
                rt_pre.iter().map(|b| format!("{:02x}", b)).collect::<String>(),
            );

            if prog == "private_pool" {
                // Full-ZK Unlinkability: second independent proof of the SAME trace has completely different
                // rt0_in, GKR4 4-ary root, Libra masks, and salts, yet shares bit-identical p_rows / RT_PRE_5_DEV8!
                let proof_l0_b =
                    prove_inner_rv32(&rv_trace, &stmt, 0x5741_4745_3500_0099, &cfg_l0, ProofDefect::None);
                assert_ne!(proof_l0.rt0_in, proof_l0_b.rt0_in);
                assert_ne!(proof_l0.gkr4.pl0, proof_l0_b.gkr4.pl0);
                assert_ne!(proof_l0.gkr4.root4, proof_l0_b.gkr4.root4);
                assert_ne!(proof_l0.h_zc, proof_l0_b.h_zc);
                assert_ne!(proof_l0.tree0_openings[0].salt, proof_l0_b.tree0_openings[0].salt);
                let (trace_l1_b, _) =
                    build_l0b_l1_plonk_trace(&proof_l0_b, &stmt, &cfg_l0).expect("seed2 build failed");
                assert_eq!(&trace_l1_b.p_rows, first_p_rows.as_ref().unwrap());
                verify_l1_plonk_trace_direct(&trace_l1_b).expect("seed2 L1 direct verify failed");
                saved_pool = Some((proof_l0, stmt, rv_trace));
            } else {
                saved_rollup_stmt = Some(stmt);
            }
        }

        // Circuit-constraint tamper suite (`with_record_only`, >= 24 cases!)
        let (good_p, good_s, good_rv_trace) = saved_pool.unwrap();
        let rollup_stmt = saved_rollup_stmt.unwrap();
        let good_p_rows = first_p_rows.as_ref().unwrap();
        let must_fail = |name: &str, p: InnerRv32Proof, s: PublicStatement| {
            let (tr, bd) = with_record_only(|| build_l0b_l1_plonk_trace(&p, &s, &cfg_l0))
                .unwrap_or_else(|e| panic!("{name}: builder stopped before circuit check: {e}"));
            assert_eq!(&tr.p_rows, good_p_rows, "{name}: circuit layout changed");
            assert!(
                verify_l1_plonk_trace_direct(&tr).is_err(),
                "STAGE 5 ADVERSARIAL TAMPER '{name}' UNEXPECTEDLY ACCEPTED BY CIRCUIT!"
            );
            let rows = failing_rows(&tr);
            let ends = [bd.after_consts, bd.after_pub_io, bd.after_transcript, bd.after_air_zc, bd.after_whir, bd.after_phase5];
            let per_phase: Vec<usize> = (0..6)
                .map(|i| rows.iter().filter(|&&r| r < ends[i] && (i == 0 || r >= ends[i - 1])).count())
                .collect();
            eprintln!("[Stage5 circuit] {name:<22} rejected, failing rows [const pub transcript air whir pow/query] = {per_phase:?}");
        };

        // 1..7: Statement, CTX, nullifier/cm_out, and cross-ELF witness swap tampers
        let mut s_ph = good_s.clone();
        s_ph.prog_hash_gl16[0] = s_ph.prog_hash_gl16[0].add(F::ONE);
        must_fail("prog_hash_gl16", good_p.clone(), s_ph);

        let mut s_pc = good_s.clone();
        s_pc.pc_init ^= 4;
        must_fail("pc_init", good_p.clone(), s_pc);

        let mut s_ec = good_s.clone();
        s_ec.exit_code ^= 1;
        must_fail("exit_code", good_p.clone(), s_ec);

        let mut s_ctx = good_s.clone();
        s_ctx.ctx[0] = s_ctx.ctx[0].add(F::ONE);
        must_fail("ctx_limb", good_p.clone(), s_ctx);

        let mut s_out0 = good_s.clone();
        s_out0.pub_outputs[0].1 ^= 1; // tx_out_hash[0]
        must_fail("tx_out_hash_w0", good_p.clone(), s_out0);

        let mut s_out7 = good_s.clone();
        s_out7.pub_outputs[7].1 ^= 1; // tx_out_hash[7]
        must_fail("tx_out_hash_w7", good_p.clone(), s_out7);

        must_fail("cross_elf_swap", good_p.clone(), rollup_stmt);

        // 8..25: Libra masks, Libra §4.3 masked-children (deg-9 r0, h_pad, children'), GKR4 4-ary root & zero-denom guard, salts, and WHIR proof tampers
        let ef1 = |x: &mut EF| *x = x.add(EF::ONE);
        type Change<'a> = (&'a str, Box<dyn Fn(&mut InnerRv32Proof) + 'a>);
        let proof_tampers: Vec<Change> = vec![
            ("libra_h_zc", Box::new(|p| ef1(&mut p.h_zc))),
            ("libra_v_g_zc", Box::new(|p| ef1(&mut p.v_g_zc))),
            ("libra_h_sh", Box::new(|p| ef1(&mut p.h_sh))),
            ("libra_v_g_sh", Box::new(|p| ef1(&mut p.v_g_sh))),
            ("libra_gkr_h_mask0", Box::new(|p| ef1(p.gkr4.layers[0].h_mask.as_mut().unwrap()))),
            ("libra_gkr_h_pad1", Box::new(|p| ef1(p.gkr4.layers[1].h_mask.as_mut().unwrap()))),
            ("libra_gkr_v_mask0", Box::new(|p| ef1(p.gkr4.layers[0].v_mask.as_mut().unwrap()))),
            ("libra_gkr_r0_deg9", Box::new(|p| ef1(&mut p.gkr4.layers[0].sc_r0_deg9_hi.as_mut().unwrap()[0]))),
            ("libra_gkr_child0", Box::new(|p| ef1(&mut p.gkr4.layers[0].children[0]))),
            ("gkr4_root4_sum_p0", Box::new(|p| ef1(&mut p.gkr4.pl0))),
            ("gkr4_root4_sum_p2", Box::new(|p| ef1(&mut p.gkr4.root4.as_mut().unwrap()[0]))),
            ("gkr4_root4_q3_zero", Box::new(|p| { p.gkr4.root4.as_mut().unwrap()[3] = EF::ZERO; })),
            ("gkr4_root4_inv_den0", Box::new(|p| ef1(&mut p.gkr4.inv_den0))),
            ("tree0_salt_flip", Box::new(|p| p.tree0_openings[0].salt[0] = p.tree0_openings[0].salt[0].add(F::ONE))),
            ("tree1_salt_flip", Box::new(|p| p.tree_ef_openings[0][0].salt[1] = p.tree_ef_openings[0][0].salt[1].add(F::ONE))),
            ("n_elf_init_over_512", Box::new(|p| p.n_elf_init = 513)),
            ("cap0", Box::new(|p| p.cap0[0][0] = p.cap0[0][0].add(F::ONE))),
            ("a_final", Box::new(|p| ef1(&mut p.a_final[0]))),
        ];
        for (name, change) in &proof_tampers {
            let mut p = good_p.clone();
            change(&mut p);
            must_fail(name, p, good_s.clone());
        }

        // 26..32: P2, BOOT, and Fix 1 GKR-balanced B2-BLIND Pair A/B/C malicious trace tampers proven & fed into L1_PLONK_32K!
        let p2_s0_row = profile.p2_start_row();       // 2,048
        let p2_io0_row = profile.p2_start_row() + 4;  // 2,052
        let boot_row0 = profile.boot_start_row();     // 3,072
        let boot_unused_blk = (good_s.rom.len() + 1) / 2;
        let boot_unused_row = boot_row0 + 4 * boot_unused_blk;
        for (name, row_idx, col_idx) in [
            ("trace_p2_S_out", p2_io0_row, 4usize),
            ("trace_p2_S_in", p2_s0_row, 0usize),
            ("trace_boot_iv", boot_row0, 13usize),
            ("trace_boot_m_rom0", boot_unused_row, 46usize),
        ] {
            let mut bad_tr = good_rv_trace.clone();
            bad_tr[row_idx][col_idx] = bad_tr[row_idx][col_idx].add(F::ONE);
            let bad_p = prove_inner_rv32(&bad_tr, &good_s, 0x5741_4745_3500_0055, &cfg_l0, ProofDefect::None);
            assert!(
                verify_inner_rv32(&bad_p, &good_s, &cfg_l0).is_err(),
                "native Stage 5 verifier unexpectedly accepted trace tamper {name}"
            );
            must_fail(name, bad_p, good_s.clone());
        }
        // Fix 1 GKR-LogUp-balanced cross-row swaps on is_blind_gkr rows 2,560 <-> 2,561:
        // GKR4 passes 100%, proving the 9 linear Pair A/B/C AIR constraints independently reject forgery!
        for (name, defect) in [
            ("trace_blind_pairA_rom", ProofDefect::BlindPairASwap),
            ("trace_blind_pairB_ram", ProofDefect::BlindPairBSwap),
            ("trace_blind_pairC_ram", ProofDefect::BlindPairCSwap),
        ] {
            let bad_p = prove_inner_rv32(&good_rv_trace, &good_s, 0x5741_4745_3500_0055, &cfg_l0, defect);
            assert!(
                verify_inner_rv32(&bad_p, &good_s, &cfg_l0).is_err(),
                "native Stage 5 verifier unexpectedly accepted Fix 1 swap tamper {name}"
            );
            must_fail(name, bad_p, good_s.clone());
        }

        eprintln!("[Stage5 L0b-m19-zk-p2->L1_32K] 2 Rust Full-ZK ELFs share universal RT_PRE_5_DEV8; 32/32 circuit tampers rejected!");
    }
}
