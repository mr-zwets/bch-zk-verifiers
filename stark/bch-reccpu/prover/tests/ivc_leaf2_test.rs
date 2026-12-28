//! End-to-End Compilation, Static-Topology, and Adversarial Tamper Tests for **`IVC_LEAF2`** (`128K` verifying `2 × L0B_CHUNK_P2`).

use std::collections::BTreeMap;
use std::time::Instant;

use bch_reccpu_prover::{
    elf::ElfImage,
    emu::{
        emulate_elf_chunked, CHUNK_PC_INIT, SYSCALL_HALT, SYSCALL_POSEIDON2_COMPRESS,
        SYSCALL_READ_PUB, SYSCALL_WRITE_OUT,
    },
    field::{EF, F},
    inner_rv32im::{prove_inner_rv32, verify_inner_rv32, InnerWhirConfig, ProofDefect},
    l1_plonk::verify_l1_plonk_trace_direct,
    l1_plonk_l0b::build_ivc_leaf2_trace,
    rv32im_air::{build_rv32im_chunk_trace, PublicStatement},
};

fn enc_i(imm: i32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
}
fn enc_r(funct7: u32, rs2: u32, rs1: u32, funct3: u32, rd: u32, opcode: u32) -> u32 {
    (funct7 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
}
fn enc_s(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
    let u = (imm as u32) & 0xfff;
    ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | ((u & 0x1f) << 7) | 0x23
}
fn enc_b(imm: i32, rs2: u32, rs1: u32, funct3: u32) -> u32 {
    let u = imm as u32;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0xf;
    (b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63
}
fn enc_u(imm20: u32, rd: u32, opcode: u32) -> u32 {
    (imm20 << 12) | (rd << 7) | opcode
}

fn build_synthetic_chunk_elf(iters: i32) -> ElfImage {
    let mut code = Vec::<u32>::new();
    code.push(enc_u(0x00020, 1, 0x37));
    code.push(enc_u(0x00011, 2, 0x37));
    code.push(enc_i(0, 2, 2, 3, 0x03));
    code.push(enc_i(0, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_READ_PUB as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);
    code.push(enc_i(0, 10, 0, 4, 0x13));
    code.push(enc_i(8, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_READ_PUB as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);
    code.push(enc_i(0, 10, 0, 5, 0x13));
    code.push(enc_s(0, 3, 1, 2));
    code.push(enc_s(4, 4, 1, 2));
    code.push(enc_s(8, 5, 1, 2));
    code.push(enc_i(0, 1, 0, 10, 0x13));
    code.push(enc_i(64, 1, 0, 11, 0x13));
    code.push(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);
    code.push(enc_i(64, 1, 2, 6, 0x03));
    code.push(enc_i(iters, 0, 0, 7, 0x13));
    let loop_pc_idx = code.len();
    code.push(enc_r(0x00, 3, 6, 0, 6, 0x33));
    code.push(enc_s(128, 6, 1, 2));
    code.push(enc_i(128, 1, 2, 8, 0x03));
    code.push(enc_i(-1, 7, 0, 7, 0x13));
    let br_off = -(((code.len() - loop_pc_idx) * 4) as i32);
    code.push(enc_b(br_off, 0, 7, 1));
    code.push(enc_i(64, 1, 0, 10, 0x13));
    code.push(enc_i(64, 1, 0, 11, 0x13));
    code.push(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);
    code.push(enc_i(64, 1, 2, 9, 0x03));
    code.push(enc_r(0x00, 9, 6, 4, 11, 0x33));
    code.push(enc_i(0, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_WRITE_OUT as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);
    code.push(enc_i(0, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_HALT as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073);

    let mut code_words = BTreeMap::new();
    let mut init_words = BTreeMap::new();
    for (i, &w) in code.iter().enumerate() {
        let addr = CHUNK_PC_INIT + 4 * (i as u32);
        code_words.insert(addr, w);
        init_words.insert(addr, w);
    }
    init_words.insert(0x0001_1000, 0x1234_5678);
    init_words.insert(0x0001_1004, 0xDEAD_BEEF);

    ElfImage {
        pc_init: CHUNK_PC_INIT,
        segments: Vec::new(),
        init_words,
        code_words,
        prog_hash: [0x42u8; 32],
    }
}

#[test]
fn test_ivc_leaf2_build_static_topology_and_tampers() {
    let elf = build_synthetic_chunk_elf(1100);
    let pub_inputs = [0xCAFE_BABEu32, 7u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x00AA_BBCC_DDEE_FF00, 12345, 67890];
    let ctx_f = ctx_u64.map(F);

    let exec = emulate_elf_chunked(&elf, &pub_inputs, &[], &ctx_u64, 20_000, 4)
        .expect("emulate_elf_chunked failed");
    assert_eq!(exec.chunks.len(), 4);

    let cfg = InnerWhirConfig::dev_pow8_l0b_chunk_p2();
    let mut stmts = Vec::new();
    let mut proofs = Vec::new();
    for ch in &exec.chunks {
        let stmt = PublicStatement::from_elf_chunk(&elf, ch, &pub_inputs, ctx_f).unwrap();
        let tr = build_rv32im_chunk_trace(ch, &stmt);
        let p = prove_inner_rv32(&tr, &stmt, 0x4C45_4146 + ch.chunk_idx as u64, &cfg, ProofDefect::None);
        verify_inner_rv32(&p, &stmt, &cfg).expect("native L0B_CHUNK_P2 verify failed");
        stmts.push(stmt);
        proofs.push(p);
    }

    // Build BOTH IVC_LEAF2 pairs: (0, 1) [active -> halting] and (2, 3) [halted padding -> halted padding]
    let t0 = Instant::now();
    let (tr01, node01) = build_ivc_leaf2_trace(&proofs[0], &stmts[0], &proofs[1], &stmts[1], &cfg)
        .expect("build_ivc_leaf2_trace(0,1) failed");
    let build_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let spare01 = (1usize << 17) - tr01.used_rows;
    eprintln!(
        "[IVC_LEAF2 (0,1)] used={}/131072 (spare={}) | build={:.0}ms",
        tr01.used_rows, spare01, build_ms
    );
    assert!(tr01.used_rows <= 131_072);
    verify_l1_plonk_trace_direct(&tr01).expect("IVC_LEAF2(0,1) direct trace verify failed");

    let (tr23, node23) = build_ivc_leaf2_trace(&proofs[2], &stmts[2], &proofs[3], &stmts[3], &cfg)
        .expect("build_ivc_leaf2_trace(2,3) failed");
    verify_l1_plonk_trace_direct(&tr23).expect("IVC_LEAF2(2,3) direct trace verify failed");
    assert_eq!(tr01.p_rows, tr23.p_rows, "IVC_LEAF2 p_rows MUST be 100% static-topology!");
    assert_eq!(node01.state_out, node23.state_in);
    assert!(node01.halted_out && node23.halted_in && node23.halted_out);
    assert_eq!(node01.n_pub_out, 1);
    assert_eq!(node23.n_pub_out, 0);

    // Adversarial tampers on IVC_LEAF2 -> ALL rejected!
    // 1. State mismatch (`L.state_out != R.state_in`)
    let mut bad_s1 = stmts[1].clone();
    bad_s1.chunk.as_mut().unwrap().state_in_hash[0] =
        bad_s1.chunk.as_mut().unwrap().state_in_hash[0].add(F::ONE);
    assert!(build_ivc_leaf2_trace(&proofs[0], &stmts[0], &proofs[1], &bad_s1, &cfg).is_err());

    // 2. Tree 0 leaf tamper in left proof
    let mut bad_p0 = proofs[0].clone();
    bad_p0.tree0_openings[0].leaf[0] = bad_p0.tree0_openings[0].leaf[0].add(F::ONE);
    let r2 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (tr, _) = build_ivc_leaf2_trace(&bad_p0, &stmts[0], &proofs[1], &stmts[1], &cfg)?;
        verify_l1_plonk_trace_direct(&tr)
    }));
    assert!(matches!(r2, Err(_) | Ok(Err(_))), "left tree0_leaf tamper accepted!");

    // 3. `a_final` tamper in right proof
    let mut bad_p1 = proofs[1].clone();
    bad_p1.a_final[0] = bad_p1.a_final[0].add(EF::ONE);
    let r3 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (tr, _) = build_ivc_leaf2_trace(&proofs[0], &stmts[0], &bad_p1, &stmts[1], &cfg)?;
        verify_l1_plonk_trace_direct(&tr)
    }));
    assert!(matches!(r3, Err(_) | Ok(Err(_))), "right a_final tamper accepted!");

    // 4. `WRITE_OUT` on non-halting chunk 0
    let mut bad_s0 = stmts[0].clone();
    bad_s0.pub_outputs.push((0, 123));
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        build_ivc_leaf2_trace(&proofs[0], &bad_s0, &proofs[1], &stmts[1], &cfg)
    })).map(|r| r.is_err()).unwrap_or(true));

    eprintln!("[IVC_LEAF2] static topology verified across (0,1) & (2,3) + 4/4 tampers rejected!");
}
