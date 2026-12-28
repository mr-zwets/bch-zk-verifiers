//! End-to-End Multi-Chunk Binary-Tree IVC Test (`K = 2` and `K = 4`):
//! `L0B_CHUNK_P2 -> IVC_PLONK_128K [LEAF2 + NODE2] -> L1_PLONK_64K [IVC_ROOT_64K]`.
//! Verifies:
//! 1. Universal static `rt_pre_root64` is 100% IDENTICAL across `K = 2` and `K = 4`!
//! 2. Full `OuterPlonk64KProof` binary codec roundtrip + independent `verify_outer_plonk_64k`.
//! 3. 14/14 outer adversarial tampers rejected!

use std::collections::BTreeMap;

use bch_reccpu_prover::elf::ElfImage;
use bch_reccpu_prover::emu::{CHUNK_PC_INIT, SYSCALL_HALT, SYSCALL_WRITE_OUT};
use bch_reccpu_prover::field::{EF, F};
use bch_reccpu_prover::ivc_tree::{prove_ivc_tree, IvcMode};
use bch_reccpu_prover::outer_whir_plonk_64k::{verify_outer_plonk_64k, OuterPlonk64KProof};
use bch_reccpu_prover::sha256::hex_encode;

/// Build a tiny loop RV32IM ELF that executes ~4,500 cycles (spanning 2 active chunks!)
/// and emits 1 `WRITE_OUT(0, 3 * iters)` before `HALT(0)`!
fn multi_chunk_loop_elf(iters: u32) -> ElfImage {
    assert!(iters < 2048);
    let addi = |rd: u32, rs1: u32, imm: i32| -> u32 {
        (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x13
    };
    let add = |rd: u32, rs1: u32, rs2: u32| -> u32 {
        (rs2 << 20) | (rs1 << 15) | (rd << 7) | 0x33
    };
    let bne = |rs1: u32, rs2: u32, imm: i32| -> u32 {
        let u = imm as u32;
        (((u >> 12) & 1) << 31)
            | (((u >> 5) & 0x3f) << 25)
            | (rs2 << 20)
            | (rs1 << 15)
            | (1 << 12)
            | (((u >> 1) & 0xf) << 8)
            | (((u >> 11) & 1) << 7)
            | 0x63
    };
    let words = vec![
        addi(1, 0, iters as i32),                 // x1 = iters
        addi(2, 0, 0),                            // x2 = 0
        addi(2, 2, 3),                            // loop: x2 += 3
        addi(1, 1, -1),                           // x1 -= 1
        bne(1, 0, -8),                            // if x1 != 0 goto loop
        addi(17, 0, SYSCALL_WRITE_OUT as i32),    // SYSCALL_WRITE_OUT
        addi(10, 0, 0),                           // idx = 0
        add(11, 2, 0),                            // val = acc
        0x0000_0073,                              // ecall
        addi(17, 0, SYSCALL_HALT as i32),         // SYSCALL_HALT
        addi(10, 0, 0),                           // exit_code = 0
        0x0000_0073,                              // ecall
    ];
    let mut code_words = BTreeMap::new();
    let mut init_words = BTreeMap::new();
    for (i, &w) in words.iter().enumerate() {
        let addr = CHUNK_PC_INIT + 4 * (i as u32);
        code_words.insert(addr, w);
        init_words.insert(addr, w);
    }
    ElfImage {
        pc_init: CHUNK_PC_INIT,
        segments: Vec::new(),
        init_words,
        code_words,
        prog_hash: [0x99u8; 32],
    }
}

#[test]
fn ivc_tree_k2_and_k4_e2e_outer_plonk_64k_and_tampers() {
    let ctx_u64 = [0x11u64, 0x22, 0x33, 0x44];
    let outer_cfg = IvcMode::Dev8.outer_cfg();

    // 1. K = 2 chunks (~4,509 cycles -> 2 active chunks, root_is_leaf2 = true!)
    let elf_k2 = multi_chunk_loop_elf(1500);
    let out2 = prove_ivc_tree(&elf_k2, &[], &[], ctx_u64, Some(2), IvcMode::Dev8)
        .expect("prove_ivc_tree K=2");
    println!(
        "[IVC K=2] cycles={} root64={}/65536 proof={} B ({:.2} KB) rt_pre={} total={:.2}s (chunks={:.1}s leaf2={:.1}s outer64={:.1}s)",
        out2.stats.total_cycles,
        out2.stats.root64_used_rows,
        out2.stats.outer_stats.breakdown.total_bytes,
        out2.stats.outer_stats.breakdown.total_bytes as f64 / 1024.0,
        hex_encode(&out2.rt_pre),
        out2.stats.ms_total / 1000.0,
        out2.stats.ms_chunks / 1000.0,
        out2.stats.ms_leaf2 / 1000.0,
        out2.stats.ms_outer_64k / 1000.0,
    );
    assert_eq!(out2.pub_stmt.n_pub_out, 1);
    assert_eq!(out2.pub_stmt.pub_out[0], (0, 1500 * 3));

    // Codec roundtrip + independent verification
    let raw2 = out2.proof.to_bytes(&outer_cfg);
    assert_eq!(raw2.len(), out2.stats.outer_stats.breakdown.total_bytes);
    let dec2 = OuterPlonk64KProof::from_bytes(&raw2, &out2.rt_pre, &out2.pub_stmt_bytes, &outer_cfg)
        .expect("from_bytes K=2");
    assert_eq!(dec2, out2.proof);
    verify_outer_plonk_64k(&dec2, &out2.rt_pre, &out2.pub_stmt_bytes, &outer_cfg)
        .expect("verify_outer_plonk_64k K=2");

    // 2. K = 4 chunks (forced_k = 4 on same ELF -> exercises LEAF2 + NODE2 + ROOT_64K with root_is_leaf2 = false!)
    let out4 = prove_ivc_tree(&elf_k2, &[], &[], ctx_u64, Some(4), IvcMode::Dev8)
        .expect("prove_ivc_tree K=4");
    println!(
        "[IVC K=4] cycles={} root64={}/65536 proof={} B ({:.2} KB) rt_pre={} total={:.2}s (chunks={:.1}s leaf2={:.1}s node2={:.1}s outer64={:.1}s)",
        out4.stats.total_cycles,
        out4.stats.root64_used_rows,
        out4.stats.outer_stats.breakdown.total_bytes,
        out4.stats.outer_stats.breakdown.total_bytes as f64 / 1024.0,
        hex_encode(&out4.rt_pre),
        out4.stats.ms_total / 1000.0,
        out4.stats.ms_chunks / 1000.0,
        out4.stats.ms_leaf2 / 1000.0,
        out4.stats.ms_node2 / 1000.0,
        out4.stats.ms_outer_64k / 1000.0,
    );

    // CRITICAL: Universal `rt_pre` and `pub_stmt_bytes` MUST be 100% BIT-FOR-BIT IDENTICAL across K=2 and K=4!
    assert_eq!(out2.rt_pre, out4.rt_pre, "rt_pre MUST be universal across K=2 and K=4!");
    assert_eq!(
        out2.pub_stmt_bytes, out4.pub_stmt_bytes,
        "pub_stmt_bytes MUST be identical for same program execution across K=2 and K=4!"
    );

    // 3. 14/14 Adversarial outer defect rejections on K=4 proof!
    let cases: Vec<(&str, Box<dyn Fn(&mut OuterPlonk64KProof, &mut [u8; 32], &mut [u8; 128])>)> = vec![
        ("bad_rt_pre", Box::new(|_, rp, _| rp[0] ^= 1)),
        ("bad_rt_w", Box::new(|p, _, _| p.rt_w[0] ^= 1)),
        ("bad_pub_stmt_prog", Box::new(|_, _, ps| ps[0] ^= 1)),
        ("bad_pub_stmt_ctx", Box::new(|_, _, ps| ps[100] ^= 1)),
        ("bad_gkr4", Box::new(|p, _, _| p.gkr4_bytes[0] ^= 1)),
        ("bad_zc_poly", Box::new(|p, _, _| p.zc_polys[0][0] = p.zc_polys[0][0].add(EF::ONE))),
        ("bad_w_eval", Box::new(|p, _, _| p.w_eval[0] = p.w_eval[0].add(EF::ONE))),
        ("bad_p_eval", Box::new(|p, _, _| p.p_eval[0] = p.p_eval[0].add(EF::ONE))),
        ("bad_sigma_shift_pre", Box::new(|p, _, _| p.sigma_shift_pre = p.sigma_shift_pre.add(EF::ONE))),
        ("bad_t0_w_leaf", Box::new(|p, _, _| p.t0_w_leaves[0][0] = p.t0_w_leaves[0][0].add(F::ONE))),
        ("bad_t0_p_leaf", Box::new(|p, _, _| p.t0_p_leaves[0][0] = p.t0_p_leaves[0][0].add(F::ONE))),
        ("bad_t1_leaf", Box::new(|p, _, _| p.t1_leaves[0][0] = p.t1_leaves[0][0].add(EF::ONE))),
        ("bad_t2_leaf", Box::new(|p, _, _| p.t2_leaves[0][0] = p.t2_leaves[0][0].add(EF::ONE))),
        ("bad_r0_pow", Box::new(|p, _, _| p.r0_pow = p.r0_pow.wrapping_add(1))),
    ];
    for (name, mutator) in cases {
        let mut p2 = out4.proof.clone();
        let mut rp2 = out4.rt_pre;
        let mut ps2 = out4.pub_stmt_bytes;
        mutator(&mut p2, &mut rp2, &mut ps2);
        assert!(
            verify_outer_plonk_64k(&p2, &rp2, &ps2, &outer_cfg).is_err(),
            "outer 64K defect '{}' MUST be rejected!",
            name
        );
    }
    println!("[IVC Tree E2E] K=2 + K=4 + universal rt_pre + 14/14 tampers PASSED!!");
}
