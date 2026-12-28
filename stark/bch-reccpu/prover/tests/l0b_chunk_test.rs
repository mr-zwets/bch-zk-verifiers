//! End-to-End Unit, Degree Audit (`Δ^10 == 0`), and Adversarial Tamper Tests for Tier-0 **`L0B_CHUNK_P2`**.

use std::collections::BTreeMap;

use bch_reccpu_prover::{
    elf::ElfImage,
    emu::{
        emulate_elf_chunked, CHUNK_PC_INIT, SYSCALL_HALT,
        SYSCALL_POSEIDON2_COMPRESS, SYSCALL_READ_PUB, SYSCALL_WRITE_OUT,
    },
    field::F,
    inner_rv32im::{
        prove_inner_rv32, verify_inner_rv32, InnerRv32Proof, InnerWhirConfig, ProofDefect,
    },
    rv32im_air::{
        build_rv32im_chunk_trace, init_chunk_state_hash, verify_trace_direct,
        verify_zerocheck_degree, PublicStatement, C_HALTED, C_PAUSED,
        STATE_IN_START_ROW, STATE_OUT_START_ROW,
    },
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

/// Build a synthetic multi-chunk RV32IM `ElfImage` at `0x0001_0000` with RO `.rodata` at `0x0001_1000`,
/// running `iters` loop iterations (`~5` cycles/iter -> `iters = 1100` spans `> 5,500` cycles = 2 active chunks!),
/// performing RW RAM loads/stores at `0x0002_0000`, RO `.rodata` load, `READ_PUB` (incl. `CTX`),
/// `SYSCALL_POSEIDON2_COMPRESS`, `WRITE_OUT` right before `HALT`.
fn build_synthetic_chunk_elf(iters: i32) -> ElfImage {
    let mut code = Vec::<u32>::new();
    // x1 = 0x0002_0000 (RW RAM base)
    code.push(enc_u(0x00020, 1, 0x37)); // LUI x1, 0x20
    // x2 = 0x0001_1000 (RO .rodata base)
    code.push(enc_u(0x00011, 2, 0x37)); // LUI x2, 0x11
    // x3 = lw 0(x2)  (load RO constant 0x1234_5678)
    code.push(enc_i(0, 2, 2, 3, 0x03));
    // Read pub_in[0] -> x4
    code.push(enc_i(0, 0, 0, 10, 0x13)); // addi a0, x0, 0
    code.push(enc_i(SYSCALL_READ_PUB as i32, 0, 0, 17, 0x13)); // addi a7, x0, 1
    code.push(0x0000_0073); // ECALL
    code.push(enc_i(0, 10, 0, 4, 0x13)); // mv x4, a0
    // Read CTX word 0 (idx = 8) -> x5
    code.push(enc_i(8, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_READ_PUB as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073); // ECALL
    code.push(enc_i(0, 10, 0, 5, 0x13)); // mv x5, a0
    // Store x3, x4, x5 into RW RAM[0..3]
    code.push(enc_s(0, 3, 1, 2)); // sw x3, 0(x1)
    code.push(enc_s(4, 4, 1, 2)); // sw x4, 4(x1)
    code.push(enc_s(8, 5, 1, 2)); // sw x5, 8(x1)
    // Call SYSCALL_POSEIDON2_COMPRESS(in = 0x20000, out = 0x20040)
    code.push(enc_i(0, 1, 0, 10, 0x13));   // a0 = 0x20000
    code.push(enc_i(64, 1, 0, 11, 0x13));  // a1 = 0x20040
    code.push(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073); // ECALL
    // Load hash[0] from 0x20040 -> x6
    code.push(enc_i(64, 1, 2, 6, 0x03)); // lw x6, 64(x1)
    // Loop `iters` times: x7 = iters; while x7 != 0 { x6 += x3; sw x6, 128(x1); x7 -= 1; }
    code.push(enc_i(iters, 0, 0, 7, 0x13)); // addi x7, x0, iters
    let loop_pc_idx = code.len();
    code.push(enc_r(0x00, 3, 6, 0, 6, 0x33)); // add x6, x6, x3
    code.push(enc_s(128, 6, 1, 2));           // sw x6, 128(x1)
    code.push(enc_i(128, 1, 2, 8, 0x03));     // lw x8, 128(x1)
    code.push(enc_i(-1, 7, 0, 7, 0x13));      // addi x7, x7, -1
    let br_off = -(((code.len() - loop_pc_idx) * 4) as i32);
    code.push(enc_b(br_off, 0, 7, 1));        // bne x7, x0, loop
    // Second P2 call in chunk 1 (after crossing chunk 0 boundary!)
    code.push(enc_i(64, 1, 0, 10, 0x13));  // a0 = 0x20040
    code.push(enc_i(64, 1, 0, 11, 0x13));  // a1 = 0x20040 (in-place overlap!)
    code.push(enc_i(SYSCALL_POSEIDON2_COMPRESS as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073); // ECALL
    code.push(enc_i(64, 1, 2, 9, 0x03)); // lw x9, 64(x1)
    // WRITE_OUT(idx=0, val=x6 ^ x9)
    code.push(enc_r(0x00, 9, 6, 4, 11, 0x33)); // xor a1, x6, x9
    code.push(enc_i(0, 0, 0, 10, 0x13));       // a0 = 0
    code.push(enc_i(SYSCALL_WRITE_OUT as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073); // ECALL
    // HALT(exit_code = 0)
    code.push(enc_i(0, 0, 0, 10, 0x13));
    code.push(enc_i(SYSCALL_HALT as i32, 0, 0, 17, 0x13));
    code.push(0x0000_0073); // ECALL

    let mut code_words = BTreeMap::new();
    let mut init_words = BTreeMap::new();
    for (i, &w) in code.iter().enumerate() {
        let addr = CHUNK_PC_INIT + 4 * (i as u32);
        code_words.insert(addr, w);
        init_words.insert(addr, w);
    }
    // RO .rodata constant at 0x0001_1000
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
fn test_l0b_chunk_p2_end_to_end_degree_and_tampers() {
    let elf = build_synthetic_chunk_elf(1100);
    let pub_inputs = [0xCAFE_BABEu32, 0x0000_0007u32];
    let ctx_u64 = [0x0011_2233_4455_6677u64, 0x00AA_BBCC_DDEE_FF00, 12345, 67890];
    let ctx_f = ctx_u64.map(F);

    let exec = emulate_elf_chunked(&elf, &pub_inputs, &[], &ctx_u64, 20_000, 4)
        .expect("emulate_elf_chunked failed");
    assert_eq!(exec.chunks.len(), 4, "expected 4 chunks (2 active + 2 halted padding)");
    assert!(exec.total_cycles > 5000, "expected > 5000 cycles, got {}", exec.total_cycles);
    assert_eq!(exec.total_p2_calls, 2);
    assert_eq!(exec.exit_code, 0);
    assert_eq!(exec.pub_outputs.len(), 1);
    assert!(!exec.chunks[0].halted_in && !exec.chunks[0].halted_out);
    assert!(!exec.chunks[1].halted_in && exec.chunks[1].halted_out);
    assert!(exec.chunks[2].halted_in && exec.chunks[2].halted_out);
    assert!(exec.chunks[3].halted_in && exec.chunks[3].halted_out);
    assert!(exec.chunks[0].pub_outputs.is_empty());
    assert_eq!(exec.chunks[1].pub_outputs.len(), 1);
    assert!(exec.chunks[2].pub_outputs.is_empty());

    let cfg = InnerWhirConfig::dev_pow8_l0b_chunk_p2();
    let init_h = init_chunk_state_hash();

    let mut stmts = Vec::new();
    let mut traces = Vec::new();
    for ch in &exec.chunks {
        let stmt = PublicStatement::from_elf_chunk(&elf, ch, &pub_inputs, ctx_f)
            .expect("from_elf_chunk failed");
        let trace = build_rv32im_chunk_trace(ch, &stmt);
        verify_trace_direct(&trace, &stmt)
            .unwrap_or_else(|e| panic!("chunk {} direct trace verify failed: {}", ch.chunk_idx, e));
        stmts.push(stmt);
        traces.push(trace);
    }

    // Verify exact chaining invariants across all 4 chunks
    assert_eq!(stmts[0].chunk.unwrap().state_in_hash, init_h);
    for i in 0..3 {
        let l = stmts[i].chunk.unwrap();
        let r = stmts[i + 1].chunk.unwrap();
        assert_eq!(l.state_out_hash, r.state_in_hash, "state hash break {} -> {}", i, i + 1);
        assert_eq!(l.pc_out, r.pc_in);
        assert_eq!(l.halted_out, r.halted_in);
        assert_eq!(l.exit_code_out, r.exit_code_in);
        assert_eq!(stmts[i].prog_hash_gl16, stmts[i + 1].prog_hash_gl16);
    }

    // Verify Zerocheck degree `Δ^10 == 0` across ALL 13 row variables on chunk 0 (paused), chunk 1 (halting), chunk 2 (padding)!
    for &idx in &[0usize, 1, 2] {
        verify_zerocheck_degree(&traces[idx], &stmts[idx])
            .unwrap_or_else(|e| panic!("chunk {} zerocheck degree audit failed: {}", idx, e));
    }

    // Full WHIR prove + serialize + verify on all 4 chunks!
    for i in 0..4 {
        let proof = prove_inner_rv32(&traces[i], &stmts[i], 0x1100 + i as u64, &cfg, ProofDefect::None);
        let raw = proof.to_bytes();
        let dec = InnerRv32Proof::from_bytes(&raw).expect("from_bytes failed");
        verify_inner_rv32(&dec, &stmts[i], &cfg)
            .unwrap_or_else(|e| panic!("chunk {} verify_inner_rv32 failed: {}", i, e));

        // Tamper statement state_out_hash -> must fail verification!
        let mut bad_stmt = stmts[i].clone();
        bad_stmt.chunk.as_mut().unwrap().state_out_hash[0] =
            bad_stmt.chunk.as_ref().unwrap().state_out_hash[0].add(F::ONE);
        assert!(
            verify_inner_rv32(&dec, &bad_stmt, &cfg).is_err(),
            "chunk {} tampered state_out_hash accepted!",
            i
        );
    }

    // ==================== Adversarial Trace / AIR Tamper Suite ====================
    // 1. Tamper paused=1 on row 0 of chunk 0
    {
        let mut t = traces[0].clone();
        t[0][C_PAUSED] = F::ONE;
        assert!(verify_trace_direct(&t, &stmts[0]).is_err(), "tamper 1: paused=1 at row 0 accepted!");
    }
    // 2. Tamper exit_code_out != 0 on non-halting chunk 0 (halted_out == 0)
    {
        let mut s = stmts[0].clone();
        s.chunk.as_mut().unwrap().exit_code_out = 99;
        assert!(verify_trace_direct(&traces[0], &s).is_err(), "tamper 2: exit_code forgery on non-halting chunk accepted!");
    }
    // 3. Tamper exit_code_out != exit_code_in on halted padding chunk 2 (halted_in == 1)
    {
        let mut s = stmts[2].clone();
        s.chunk.as_mut().unwrap().exit_code_out = 7;
        assert!(verify_trace_direct(&traces[2], &s).is_err(), "tamper 3: exit_code forgery on padding chunk accepted!");
    }
    // 4. Tamper regs_in[0] != 0 at STATE_IN row 5120
    {
        let mut t = traces[0].clone();
        t[STATE_IN_START_ROW][32] = F(123);
        assert!(verify_trace_direct(&t, &stmts[0]).is_err(), "tamper 4: regs_in[0] != 0 accepted!");
    }
    // 5. Tamper STATE_IN timestamp col[48] != 0
    {
        let mut t = traces[0].clone();
        t[STATE_IN_START_ROW + 4][48] = F(1);
        assert!(verify_trace_direct(&t, &stmts[0]).is_err(), "tamper 5: STATE_IN non-zero ts accepted!");
    }
    // 6. Tamper STATE_OUT value (must break hash & GKR)
    {
        let mut t = traces[0].clone();
        t[STATE_OUT_START_ROW + 16][32] = t[STATE_OUT_START_ROW + 16][32].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmts[0]).is_err(), "tamper 6: STATE_OUT value tamper accepted!");
    }
    // 7. Tamper paused && halted simultaneously on row 4095
    {
        let mut t = traces[1].clone();
        t[4095][C_PAUSED] = F::ONE;
        t[4095][C_HALTED] = F::ONE;
        assert!(verify_trace_direct(&t, &stmts[1]).is_err(), "tamper 7: paused & halted both 1 accepted!");
    }
    // 8. Tamper BOOT RO fin_val != ro_val
    {
        let mut t = traces[0].clone();
        t[6144][48] = t[6144][48].add(F::ONE);
        assert!(verify_trace_direct(&t, &stmts[0]).is_err(), "tamper 8: BOOT RO fin_val != ro_val accepted!");
    }
    // 9. Emulator rejects store to RO .rodata (0x0001_1000)
    {
        let mut bad_elf = build_synthetic_chunk_elf(2);
        // Replace first SW (0x20000) with SW to x2 (0x11000 RO .rodata)
        let sw_idx = 11; // sw x3, 0(x1)
        let addr = CHUNK_PC_INIT + 4 * sw_idx;
        let bad_sw = enc_s(0, 3, 2, 2); // sw x3, 0(x2)
        bad_elf.code_words.insert(addr, bad_sw);
        bad_elf.init_words.insert(addr, bad_sw);
        assert!(
            emulate_elf_chunked(&bad_elf, &pub_inputs, &[], &ctx_u64, 20_000, 2).is_err(),
            "tamper 9: store to RO .rodata accepted by emulator!"
        );
    }
    // 10. Emulator rejects P2 out_ptr in RO .rodata (0x0001_1000)
    {
        let mut bad_elf = build_synthetic_chunk_elf(2);
        let a1_idx = 15; // addi a1, x1, 64 -> change to addi a1, x2, 0 (0x11000)
        let addr = CHUNK_PC_INIT + 4 * a1_idx;
        let bad_a1 = enc_i(0, 2, 0, 11, 0x13);
        bad_elf.code_words.insert(addr, bad_a1);
        bad_elf.init_words.insert(addr, bad_a1);
        assert!(
            emulate_elf_chunked(&bad_elf, &pub_inputs, &[], &ctx_u64, 20_000, 2).is_err(),
            "tamper 10: P2 out_ptr in RO .rodata accepted by emulator!"
        );
    }

    println!(
        "[L0B_CHUNK_P2 PASS] K=4 chunks ({} total cycles, {} P2 calls) | direct + deg_audit (Δ^10==0 all 13 vars) + 4/4 WHIR prove/verify + 10/10 adversarial tampers REJECTED!",
        exec.total_cycles, exec.total_p2_calls
    );
}
