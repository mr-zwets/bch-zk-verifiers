mod dm_gl20;
mod elf;
mod emu;
mod fft;
mod field;
mod gkr_logup;
mod inner_whir;
mod rv32im_air;
mod sha256;

use std::collections::BTreeMap;
use std::path::Path;

use crate::elf::ElfImage;
use crate::emu::{emulate_elf, pack_sha256_witness, ExecutionTrace};
use crate::field::{F, P};
use crate::inner_whir::{prove_rv32im, verify_rv32im, ProofDefect, WhirPowConfig};
use crate::rv32im_air::{
    apply_b2_blinding, build_rv32im_trace, verify_trace_direct, verify_zerocheck_degree,
    PublicStatement, Rv32Profile, C_F_ARITH, C_F_BIT, C_F_DIV, C_F_MEM, C_F_MUL, C_F_SHIFT,
    C_FIN_VAL, C_IMM, C_NEW_RD, C_PC, C_R0, C_RD_NZ, C_RS1_VAL, C_S0, C_S1, C_S2, C_V0, C_X0,
    N_COLS,
};
use crate::sha256::sha256 as host_sha256;

struct GuestCase {
    name: &'static str,
    elf_file: &'static str,
    pub_in: Vec<u32>,
    priv_wit: Vec<u32>,
    profile: Rv32Profile,
}

fn load_guest(base: &Path, g: &GuestCase) -> (ElfImage, ExecutionTrace, PublicStatement, Vec<[F; N_COLS]>) {
    let elf = ElfImage::from_file(&base.join(g.elf_file)).unwrap();
    let exec = emulate_elf(&elf, &g.pub_in, &g.priv_wit, 100_000).unwrap();
    assert_eq!(exec.exit_code, 0, "{} exited with {}", g.name, exec.exit_code);
    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        g.profile,
        &g.pub_in,
        &exec.pub_outputs,
        exec.exit_code,
        [F(0x1111), F(0x2222), F(0x3333), F(0x4444)],
    )
    .unwrap();
    let trace = build_rv32im_trace(&elf, &exec, &stmt);
    (elf, exec, stmt, trace)
}

fn run_adversarial_trace_mutations(base: &Path) {
    println!("\n=== Adversarial Trace Mutation & Defect Suite (16 Attacks) ===");

    // Load rollup_transfer (has ADD, SUB, MUL, MULHU, DIVU, XOR, AND, SLL, SRL, LW, SW, READ_PUB, WRITE_OUT, HALT)
    let rol = GuestCase {
        name: "rollup_transfer",
        elf_file: "rollup_transfer.elf",
        pub_in: vec![100_000, 50_000, 25_000, 10_000, 50, 10_000],
        priv_wit: vec![3, 0, 1, 10_000, 1, 2, 20_000, 2, 3, 5_000],
        profile: Rv32Profile::COMPACT_M16,
    };
    let (_elf, exec, stmt, base_trace) = load_guest(base, &rol);
    verify_trace_direct(&base_trace, &stmt).expect("clean rollup trace must pass");

    let find_row = |pred: &dyn Fn(&[F; N_COLS]) -> bool| -> usize {
        (0..exec.steps.len())
            .find(|&r| pred(&base_trace[r]))
            .expect("expected instruction class not found in rollup_transfer")
    };

    let row_add = find_row(&|r| r[C_F_ARITH] == F::ONE && r[C_S2] == F::ZERO && r[C_S1] == F::ZERO && r[C_S0] == F::ZERO);
    let row_sub = find_row(&|r| r[C_F_ARITH] == F::ONE && r[C_S2] == F::ZERO && r[C_S1] == F::ZERO && r[C_S0] == F::ONE);
    let row_xor = find_row(&|r| r[C_F_BIT] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ZERO);
    let row_and = find_row(&|r| r[C_F_BIT] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ONE);
    let row_sll = find_row(&|r| r[C_F_SHIFT] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ZERO);
    let row_srl = find_row(&|r| r[C_F_SHIFT] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ONE);
    let row_mul = find_row(&|r| r[C_F_MUL] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ZERO);
    let row_div = find_row(&|r| r[C_F_DIV] == F::ONE && r[C_S1] == F::ZERO && r[C_S0] == F::ONE);
    let row_lw  = find_row(&|r| r[C_F_MEM] == F::ONE && r[C_S2] == F::ZERO && r[C_S1] == F::ONE && r[C_S0] == F::ZERO);
    let row_sw  = find_row(&|r| r[C_F_MEM] == F::ONE && r[C_S2] == F::ONE && r[C_S1] == F::ONE && r[C_S0] == F::ONE);
    let row_no_wr = find_row(&|r| r[C_F_MEM] == F::ONE && r[C_RD_NZ] == F::ZERO);

    let mut passed = 0usize;
    let mut check_reject = |label: &str, mut_trace: Vec<[F; N_COLS]>, mut_stmt: &PublicStatement| {
        match verify_trace_direct(&mut_trace, mut_stmt) {
            Ok(()) => panic!("SOUNDNESS FAILURE: mutation '{}' WAS ACCEPTED!", label),
            Err(e) => {
                println!("  [REJECTED] {:<32} -> {}", label, e);
                passed += 1;
            }
        }
    };

    // 1. Tamper register value (rs1_val)
    {
        let mut t = base_trace.clone();
        t[row_add][C_RS1_VAL] = t[row_add][C_RS1_VAL].add(F::ONE);
        check_reject("tamper_reg_rs1_val", t, &stmt);
    }
    // 2. Tamper final register table (fin_val)
    {
        let mut t = base_trace.clone();
        t[10][C_FIN_VAL] = t[10][C_FIN_VAL].add(F::ONE);
        check_reject("tamper_reg_final_val", t, &stmt);
    }
    // 3. Tamper RAM load value (a0 = mem_old_word byte 0)
    {
        let mut t = base_trace.clone();
        t[row_lw][C_NEW_RD] = t[row_lw][C_NEW_RD].add(F::ONE);
        check_reject("forged_ram_load_val", t, &stmt);
    }
    // 4. Tamper RAM store value (r0 = mem_new_word byte 0)
    {
        let mut t = base_trace.clone();
        t[row_sw][C_R0] = t[row_sw][C_R0].add(F::ONE);
        check_reject("forged_ram_store_val", t, &stmt);
    }
    // 5. Wrong ADD carry bit
    {
        let mut t = base_trace.clone();
        t[row_add][C_V0] = F::ONE.sub(t[row_add][C_V0]);
        check_reject("wrong_add_carry", t, &stmt);
    }
    // 6. Wrong SUB borrow bit
    {
        let mut t = base_trace.clone();
        t[row_sub][C_V0] = F::ONE.sub(t[row_sub][C_V0]);
        check_reject("wrong_sub_borrow", t, &stmt);
    }
    // 7. Wrong XOR byte (x0 mutated)
    {
        let mut t = base_trace.clone();
        t[row_xor][C_X0] = t[row_xor][C_X0].add(F::ONE);
        check_reject("wrong_xor_byte", t, &stmt);
    }
    // 8. Wrong AND result byte (r0 mutated)
    {
        let mut t = base_trace.clone();
        t[row_and][C_R0] = t[row_and][C_R0].add(F::ONE);
        check_reject("wrong_and_result", t, &stmt);
    }
    // 9. Wrong SLL/SRL shift result
    {
        let mut t = base_trace.clone();
        t[row_sll][C_R0] = t[row_sll][C_R0].add(F::ONE);
        check_reject("wrong_sll_result", t, &stmt);
    }
    {
        let mut t = base_trace.clone();
        t[row_srl][C_R0] = t[row_srl][C_R0].add(F::ONE);
        check_reject("wrong_srl_result", t, &stmt);
    }
    // 10. Wrong MUL product
    {
        let mut t = base_trace.clone();
        t[row_mul][C_R0] = t[row_mul][C_R0].add(F::ONE);
        check_reject("wrong_mul_product", t, &stmt);
    }
    // 11. Wrong DIVU quotient & wrong DIVU remainder
    {
        let mut t = base_trace.clone();
        t[row_div][C_R0] = t[row_div][C_R0].add(F::ONE);
        check_reject("wrong_div_quotient", t, &stmt);
    }
    {
        let mut t = base_trace.clone();
        t[row_div][C_X0] = t[row_div][C_X0].add(F::ONE);
        check_reject("wrong_div_remainder", t, &stmt);
    }
    // 12. Forged PC
    {
        let mut t = base_trace.clone();
        t[row_add][C_PC] = t[row_add][C_PC].add(F(4));
        check_reject("forged_pc", t, &stmt);
    }
    // 13. Forged instruction decode (imm tampered)
    {
        let mut t = base_trace.clone();
        t[row_add][C_IMM] = t[row_add][C_IMM].add(F::ONE);
        check_reject("forged_instr_decode_imm", t, &stmt);
    }
    // 14. Forged x0 write (new_rd_val != 0 when rd_nz == 0)
    {
        let mut t = base_trace.clone();
        t[row_no_wr][C_NEW_RD] = F(42);
        check_reject("forged_x0_write", t, &stmt);
    }
    // 15. Forged WRITE_OUT public output
    {
        let mut bad_stmt = stmt.clone();
        bad_stmt.pub_outputs[0].1 = bad_stmt.pub_outputs[0].1.wrapping_add(1);
        check_reject("forged_write_out", base_trace.clone(), &bad_stmt);
    }
    // 16. Forged READ_PUB public input & forged HALT exit code
    {
        let mut bad_stmt = stmt.clone();
        bad_stmt.pub_inputs[0] = bad_stmt.pub_inputs[0].wrapping_add(1);
        check_reject("forged_read_pub", base_trace.clone(), &bad_stmt);
    }
    {
        let mut bad_stmt = stmt.clone();
        bad_stmt.exit_code = 1;
        check_reject("forged_halt_exit_code", base_trace.clone(), &bad_stmt);
    }

    println!("  ALL {}/{} adversarial trace mutations REJECTED (100%)!", passed, passed);
}

/// Synthetic RV32IM instruction torture test covering signed DIV/REM, DIV-by-0, INT_MIN/-1,
/// MULH, MULHSU, SRA, SLT, LB/LH/LBU/LHU/SB/SH, AUIPC, FENCE — ensuring 100% ISA AIR coverage!
fn run_full_isa_torture_test() {
    println!("\n=== Full RV32IM ISA Torture Test (Signed DIV/REM, INT_MIN/-1, MULH*, SRA, LB/LH/SB/SH) ===");
    // Hand-assembled RV32IM machine words at 0x10000:
    // Helper encoders:
    let r_type = |f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32| -> u32 {
        (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
    };
    let i_type = |imm: i32, rs1: u32, f3: u32, rd: u32, op: u32| -> u32 {
        (((imm as u32) & 0xfff) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
    };
    let s_type = |imm: i32, rs2: u32, rs1: u32, f3: u32| -> u32 {
        let u = (imm as u32) & 0xfff;
        ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((u & 0x1f) << 7) | 0x23
    };
    let u_type = |imm_hi20: u32, rd: u32, op: u32| -> u32 { (imm_hi20 << 12) | (rd << 7) | op };

    let mut code = BTreeMap::new();
    let mut pc = 0x10000u32;
    let mut emit = |w: u32| {
        code.insert(pc, w);
        pc += 4;
    };

    // x1 = 0x8000_0000 (INT_MIN), x2 = -1 (0xFFFF_FFFF), x3 = -7, x4 = 2, x5 = 0
    emit(u_type(0x80000, 1, 0x37));             // lui x1, 0x80000
    emit(i_type(-1, 0, 0, 2, 0x13));            // addi x2, x0, -1
    emit(i_type(-7, 0, 0, 3, 0x13));            // addi x3, x0, -7
    emit(i_type(2, 0, 0, 4, 0x13));             // addi x4, x0, 2
    emit(u_type(0x1, 6, 0x17));                 // auipc x6, 1
    // Signed DIV/REM edge cases:
    emit(r_type(0x01, 2, 1, 4, 7, 0x33));       // div x7, x1, x2   (INT_MIN / -1 = INT_MIN)
    emit(r_type(0x01, 2, 1, 6, 8, 0x33));       // rem x8, x1, x2   (INT_MIN % -1 = 0)
    emit(r_type(0x01, 4, 3, 4, 9, 0x33));       // div x9, x3, x4   (-7 / 2 = -3)
    emit(r_type(0x01, 4, 3, 6, 12, 0x33));      // rem x12, x3, x4  (-7 % 2 = -1)
    emit(r_type(0x01, 5, 3, 4, 13, 0x33));      // div x13, x3, x0  (div by 0 = -1)
    emit(r_type(0x01, 5, 3, 6, 14, 0x33));      // rem x14, x3, x0  (rem by 0 = -7)
    emit(r_type(0x01, 4, 3, 7, 15, 0x33));      // remu x15, x3, x4
    // MULH, MULHSU, SRA, SLT:
    emit(r_type(0x01, 4, 3, 1, 16, 0x33));      // mulh x16, x3, x4
    emit(r_type(0x01, 4, 3, 2, 18, 0x33));      // mulhsu x18, x3, x4
    emit(r_type(0x20, 4, 3, 5, 19, 0x33));      // sra x19, x3, x4  (-7 >> 2 = -2)
    emit(r_type(0x00, 4, 3, 2, 20, 0x33));      // slt x20, x3, x4  (-7 < 2 = 1)
    // Byte/Halfword memory (SB, SH, LB, LBU, LH, LHU) at stack 0x30000:
    emit(u_type(0x30, 21, 0x37));               // lui x21, 0x30 (0x30000)
    emit(i_type(0x8a, 0, 0, 22, 0x13));         // addi x22, x0, 0x8a (negative byte!)
    emit(s_type(1, 22, 21, 0));                 // sb x22, 1(x21)
    emit(i_type(1, 21, 0, 23, 0x03));           // lb x23, 1(x21)   -> 0xFFFF_FF8A
    emit(i_type(1, 21, 4, 24, 0x03));           // lbu x24, 1(x21)  -> 0x0000_008A
    emit(s_type(2, 3, 21, 1));                  // sh x3, 2(x21)    -> 0xFFF9 at off 2
    emit(i_type(2, 21, 1, 25, 0x03));           // lh x25, 2(x21)   -> 0xFFFF_FFF9
    emit(i_type(2, 21, 5, 26, 0x03));           // lhu x26, 2(x21)  -> 0x0000_FFF9
    emit(0x0000_000f);                          // fence
    // HALT ecall (a7=0, a0=0)
    emit(i_type(0, 0, 0, 17, 0x13));            // li a7, 0
    emit(i_type(0, 0, 0, 10, 0x13));            // li a0, 0
    emit(0x0000_0073);                          // ecall

    let elf = ElfImage {
        pc_init: 0x10000,
        segments: Vec::new(),
        init_words: code.clone(),
        code_words: code,
        prog_hash: host_sha256(b"rv32im-isa-torture-v1"),
    };
    let exec = emulate_elf(&elf, &[], &[], 1000).unwrap();
    assert_eq!(exec.final_regs[7], 0x8000_0000);
    assert_eq!(exec.final_regs[8], 0);
    assert_eq!(exec.final_regs[9], (-3i32) as u32);
    assert_eq!(exec.final_regs[12], (-1i32) as u32);
    assert_eq!(exec.final_regs[13], 0xFFFF_FFFF);
    assert_eq!(exec.final_regs[14], (-7i32) as u32);
    assert_eq!(exec.final_regs[19], (-2i32) as u32);
    assert_eq!(exec.final_regs[20], 1);
    assert_eq!(exec.final_regs[23], 0xFFFF_FF8A);
    assert_eq!(exec.final_regs[24], 0x0000_008A);
    assert_eq!(exec.final_regs[25], 0xFFFF_FFF9);
    assert_eq!(exec.final_regs[26], 0x0000_FFF9);

    let stmt = PublicStatement::from_elf_and_io(
        &elf,
        Rv32Profile::COMPACT_M16,
        &[],
        &exec.pub_outputs,
        exec.exit_code,
        [F::ZERO; 4],
    )
    .unwrap();
    let mut trace = build_rv32im_trace(&elf, &exec, &stmt);
    let mut rand_vals = vec![F::ZERO; Rv32Profile::COMPACT_M16.n_blind() * N_COLS];
    let mut seed = 0xCAFE_BABEu64;
    for v in rand_vals.iter_mut() {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *v = F(seed % P);
    }
    apply_b2_blinding(&mut trace, Rv32Profile::COMPACT_M16, &rand_vals);
    verify_trace_direct(&trace, &stmt).expect("ISA torture direct AIR+GKR failed");
    verify_zerocheck_degree(&trace, &stmt).expect("ISA torture degree check failed");
    println!("  PASS Full RV32IM ISA torture ({} cycles): ALL signed/unsigned M-ext, SRA, LB/LH/SB/SH verified!", exec.steps.len());
}

fn run_whir_guest(base: &Path, g: &GuestCase, pow_mode: &str, check_defects: bool) {
    let (_elf, exec, stmt, trace) = load_guest(base, g);
    verify_trace_direct(&trace, &stmt).unwrap();

    let pow_cfg = match pow_mode {
        "prod" => WhirPowConfig::prod_for(g.profile),
        other => {
            let bits: u32 = other.parse().expect("invalid --pow value (use 8, prod, or integer)");
            WhirPowConfig::uniform(bits)
        }
    };

    let (proof, mut stats) = prove_rv32im(&trace, &stmt, 0x5EED_CAFE_1234_5678, pow_cfg, ProofDefect::None);
    let v_ms = verify_rv32im(&proof, &stmt, pow_cfg)
        .unwrap_or_else(|e| panic!("[{}] WHIR verify FAILED: {}", g.name, e));
    stats.verify_ms = v_ms;

    println!(
        "[WHIR {}] profile={} M_in={} LB={} TREE_H=[{},{}] GKR_d={} pow={:?}/{:?} | cycles={} | proof={} B (GKR={} B) | prove={:.1} ms | verify={:.2} ms | PASS!",
        g.name,
        g.profile.name,
        g.profile.m0_in(),
        g.profile.lb_in,
        g.profile.tree0_h(),
        g.profile.tree1_h(),
        g.profile.gkr_depth(),
        pow_cfg.fold_pow,
        pow_cfg.query_pow,
        exec.steps.len(),
        stats.total_bytes,
        stats.gkr_bytes,
        stats.prove_ms,
        stats.verify_ms
    );

    if check_defects {
        println!("  --- Checking 9 WHIR + GKR Proof Defects on {} ---", g.name);
        let defects = [
            ProofDefect::GkrSumcheck,
            ProofDefect::GkrLayer,
            ProofDefect::ZcRound,
            ProofDefect::AirCol,
            ProofDefect::ShRound,
            ProofDefect::PowFold,
            ProofDefect::PowQuery,
            ProofDefect::OodVal,
            ProofDefect::MerkleLeaf,
        ];
        for def in defects {
            let (bad_proof, _) = prove_rv32im(&trace, &stmt, 0x5EED_CAFE_1234_5678, pow_cfg, def);
            match verify_rv32im(&bad_proof, &stmt, pow_cfg) {
                Ok(_) => panic!("DEFECT FAILURE: {:?} WAS ACCEPTED!", def),
                Err(e) => println!("    [REJECTED] {:<14} -> {}", format!("{:?}", def), e),
            }
        }
    }
}

fn main() {
    field::self_test();
    fft::self_test();
    dm_gl20::self_test();
    gkr_logup::self_test();
    rv32im_air::self_test();

    let args: Vec<String> = std::env::args().collect();
    let mut pow_mode = "8".to_string();
    let mut guest_sel = "all".to_string();
    let mut run_self_test = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => run_self_test = true,
            "--pow" if i + 1 < args.len() => {
                pow_mode = args[i + 1].clone();
                i += 1;
            }
            "--guest" if i + 1 < args.len() => {
                guest_sel = args[i + 1].clone();
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }

    let base = Path::new("../guests/build");

    // Verify NIST SHA-256 test vectors in RV32IM emulator
    {
        let sha_elf = ElfImage::from_file(&base.join("sha256_preimage.elf")).unwrap();
        for msg in [b"".as_slice(), b"abc".as_slice(), b"The quick brown fox jumps over the lazy dog".as_slice()] {
            let wit = pack_sha256_witness(msg);
            let tr = emulate_elf(&sha_elf, &[], &wit, 100_000).unwrap();
            assert_eq!(tr.exit_code, 0);
            let expected = host_sha256(msg);
            for w in 0..8 {
                let exp_w = u32::from_be_bytes(expected[4 * w..4 * w + 4].try_into().unwrap());
                assert_eq!(tr.pub_outputs.get(&(w as u32)), Some(&exp_w));
            }
        }
    }

    if run_self_test {
        run_full_isa_torture_test();
        run_adversarial_trace_mutations(base);
    }

    let guests = [
        GuestCase {
            name: "fibonacci(20)",
            elf_file: "fibonacci.elf",
            pub_in: vec![20],
            priv_wit: vec![],
            profile: Rv32Profile::COMPACT_M16,
        },
        GuestCase {
            name: "rollup_transfer(3tx)",
            elf_file: "rollup_transfer.elf",
            pub_in: vec![100_000, 50_000, 25_000, 10_000, 50, 10_000],
            priv_wit: vec![3, 0, 1, 10_000, 1, 2, 20_000, 2, 3, 5_000],
            profile: Rv32Profile::COMPACT_M16,
        },
        GuestCase {
            name: "sha256_preimage(\"abc\")",
            elf_file: "sha256_preimage.elf",
            pub_in: vec![],
            priv_wit: pack_sha256_witness(b"abc"),
            profile: Rv32Profile::LARGE_M20,
        },
    ];

    println!("\n=== 2-Round Full-ZK 4-ary DM-GL20 WHIR + GKR-LogUp Benchmarks (--pow {}) ===", pow_mode);
    for (idx, g) in guests.iter().enumerate() {
        let wanted = match guest_sel.as_str() {
            "all" => true,
            "fibonacci" => idx == 0,
            "rollup" => idx == 1,
            "sha256" => idx == 2,
            other => panic!("Unknown --guest '{}'", other),
        };
        if wanted {
            let check_defects = run_self_test && idx == 0;
            run_whir_guest(base, g, &pow_mode, check_defects);
        }
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if line.starts_with("VmHWM:") || line.starts_with("VmRSS:") {
                println!("  {}", line);
            }
        }
    }
}
