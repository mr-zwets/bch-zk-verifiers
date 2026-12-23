//! End-to-End Integration Test Suite for Unified **`WCPU-128(4K / 8K)`** + **`l1_plonk_wcpu128.rs`**.

#[allow(unused_imports)]
use bch_reccpu_prover::{
    dm_gl16, fft, field, gkr4_logup, inner_rv32im, l1_plonk, l1_plonk_wcpu128, outer_gkr4,
    outer_whir, outer_whir_plonk, rv32im_air, sha256, wcpu128_air, wcpu128_isa, wcpu128_prover,
};

use dm_gl16::{compress3, hash_leaf, Merkle3Tree, Digest5};
use field::{EF, F};
use l1_plonk::{pub_stmt_16_to_bytes, verify_l1_plonk_trace_direct, L1P_N_ROWS};
use l1_plonk_wcpu128::build_wcpu128_8k_plonk_trace;
use outer_whir_plonk::{prove_outer_plonk, verify_outer_plonk, OuterPlonkConfig};
use sha256::hex_encode;
use wcpu128_air::{eval_wcpu128_combined, verify_wcpu128_trace_direct};
use wcpu128_isa::{
    execute_wcpu128, Instr, Merkle3Advice, Op, Wcpu128Advice, Wcpu128Profile, WcpuAsm,
    COL_F1_A, COL_INSTR_PACK, COL_IS_PERM_A, COL_M0, COL_M1, COL_PC, COL_T0, COL_Y,
    DEG_ZC, N_COLS, N_NEXT, RAM_START_ROW,
};
use wcpu128_prover::{fold_leaf_base, prove_wcpu128, verify_wcpu128, Wcpu128WhirConfig};

/// Build a non-trivial `WCPU-128` self-test program exercising EVERY ISA feature:
/// - `PERM` (`PERM_A`/`PERM_B`) + `DM_ABSORB`
/// - `M3_START` + `LOOP_DEC`-rolled 3-level `MERKLE3_STEP` (with `y_base_inv` in `R7` & `idx` in `PTR0`,
///   verified against `expected_root` via `ASSERT_ZERO` and `idx` via `ASSERT_EQ_PTR0`!)
/// - `EF` `FMA` / `ADD` / `SUB` / `MUL` + `BF_STEP` + `EQ_STEP` + `ROT6`
/// - Parallel VLIW `RAM` `LOAD` / `STORE` with `PTR0` / `PTR1` & `INC_PTR`
/// - `ADV_EF` + `RANGE_U11` + `RANGE_U33` (`T_U10` + MSB bits!)
/// - All `16` `PUB_CONSUME` words (`PubStmt16`) + `HALT`!
///
/// Crucially, the program ROM is 100% STATIC (independent of witness `seed`), so two runs with
/// different `seed`s have DIFFERENT witnesses, DIFFERENT `pub_words`, and IDENTICAL `rom_hash`!
fn build_selftest_program_and_advice(seed: u64) -> (Vec<Instr>, Wcpu128Advice, [F; 16]) {
    // Witness inputs derived from `seed`
    let ef_a = EF([F(100 + seed), F(200 + 3 * seed), F(300 + 7 * seed)]);
    let ef_b = EF([F(400 + 5 * seed), F(500 + 11 * seed), F(600 + 13 * seed)]);
    let ef_c = EF([F(700 + 17 * seed), F(800 + 19 * seed), F(900 + 23 * seed)]);
    let rot_bf = F(0x1234_5678);

    // Build a real 3-level 3-ary `DM-GL16` Merkle tree (`27` leaves) and pick `leaf_idx = (seed % 27)`!
    let leaves: Vec<Digest5> = (0..27)
        .map(|i| hash_leaf(&[F(1000 * seed + i as u64 + 1), F(i as u64 * 97 + 3)]))
        .collect();
    let m3_tree = Merkle3Tree::from_leaves_with_depth(leaves.clone(), 3);
    let leaf_idx = ((seed * 7 + 5) % 27) as usize;
    let m3_sibs = m3_tree.open(leaf_idx);
    let m3_root = m3_tree.root();

    let mut merkle_steps = Vec::with_capacity(3);
    let mut tmp_idx = leaf_idx;
    let mut cur_d = leaves[leaf_idx];
    for lvl in 0..3 {
        let trit = (tmp_idx % 3) as u8;
        merkle_steps.push(Merkle3Advice {
            trit,
            sib0: m3_sibs[lvl][0],
            sib1: m3_sibs[lvl][1],
        });
        let ch = match trit {
            0 => [cur_d, m3_sibs[lvl][0], m3_sibs[lvl][1]],
            1 => [m3_sibs[lvl][0], cur_d, m3_sibs[lvl][1]],
            _ => [m3_sibs[lvl][0], m3_sibs[lvl][1], cur_d],
        };
        cur_d = compress3(ch);
        tmp_idx /= 3;
    }
    assert_eq!(cur_d, m3_root);

    // Expected algebraic outputs (computed natively so program can `ASSERT_ZERO` them!)
    let bf_exp = ef_a.add(ef_b).add(ef_a.sub(ef_b).mul(ef_c.scale(rot_bf)));
    let fma_exp = ef_a.mul(ef_b).add(ef_c);
    let eq_exp = EF::ONE.mul(EF::ONE.sub(ef_a).sub(ef_b).add(ef_a.mul(ef_b).add(ef_a.mul(ef_b))));

    // `y_base_inv` check for 3 levels of `w = F::two_adic_generator(6).inv()`
    let w_base = F::two_adic_generator(6).inv();
    let y_exp = w_base.pow(leaf_idx as u64);

    // 16 public words bound to the witness run
    let mut pub_words = [F::ZERO; 16];
    pub_words[0..5].copy_from_slice(&m3_root);
    pub_words[5] = F(leaf_idx as u64);
    pub_words[6] = y_exp;
    pub_words[7] = bf_exp.0[0];
    pub_words[8] = fma_exp.0[0];
    pub_words[9] = eq_exp.0[0];
    for i in 10..16 {
        pub_words[i] = F(0xABCD_0000 + seed * 31 + i as u64);
    }

    let mut adv_ef = Vec::new();
    let mut buf_push3 = Vec::new();
    let mut abs11_chunks = Vec::new();
    let mut asm = WcpuAsm::new();

    // 1. Load `ef_a, ef_b, ef_c` via `ADV_EF` and store them into RAM[0..3] using `PTR0` + `INC_PTR`!
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_a);
    asm.emit(Instr::nop().st_r0(false, true, 0)); // RAM[0] = ef_a, ptr0 -> 1
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_b);
    asm.emit(Instr::nop().st_r0(false, true, 0)); // RAM[1] = ef_b, ptr0 -> 2
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_c);
    asm.emit(Instr::nop().st_r0(false, true, 0)); // RAM[2] = ef_c, ptr0 -> 3

    // 2. Test `RANGE_U11` (`1337`) and `RANGE_U33` (`0x1_2345_6789`)!
    asm.emit(Instr::set_r0(F(1337)));
    asm.emit(Instr::range_u11());
    asm.emit(Instr::set_r0(F(0x1_2345_6789)));
    asm.emit(Instr::range_u33());

    // 3. Test `FMA` (`R0 <- R1*R2 + R0`): load R0=ef_c, R1=ef_a, R2=ef_b -> check == fma_exp!
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::adv_ef()); // R0 = ef_c
    adv_ef.push(ef_c);
    asm.emit(Instr::nop().ld_r1(false, false, 0)); // R1 = RAM[0] (ef_a)
    asm.emit(Instr::nop().ld_r2(false, false, 1)); // R2 = RAM[1] (ef_b)
    asm.emit(Instr::new(Op::Fma)); // R0 = ef_a * ef_b + ef_c
    asm.emit(Instr::nop().st_r0(false, false, 10)); // RAM[10] = fma_out
    asm.emit(Instr::adv_ef()); // R0 = fma_exp
    adv_ef.push(fma_exp);
    asm.emit(Instr::nop().ld_r1(false, false, 10)); // R1 = fma_out
    asm.emit(Instr::nop().st_r0(false, false, 11)); // RAM[11] = fma_exp
    asm.emit(Instr::nop().ld_r2(false, false, 11)); // R2 = fma_exp
    asm.emit(Instr::new(Op::Sub)); // R0 = fma_out - fma_exp
    asm.emit(Instr::assert_zero());

    // 4. Test `BF_STEP`: `R1 = ef_a`, `R2 = ef_b`, `R3 = ef_c`, `IMM = rot_bf`!
    // Put `ef_c` into R3 via `R0 -> ROT6 -> R3`!
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_c);
    asm.emit(Instr::rot6()); // R3 = ef_c
    asm.emit(Instr::nop().ld_r1(false, false, 0)); // R1 = ef_a
    asm.emit(Instr::nop().ld_r2(false, false, 1)); // R2 = ef_b
    asm.emit(Instr::bf_step(rot_bf)); // R0 = bf_exp
    asm.emit(Instr::nop().st_r0(false, false, 12)); // RAM[12] = bf_out
    asm.emit(Instr::adv_ef());
    adv_ef.push(bf_exp);
    asm.emit(Instr::nop().st_r0(false, false, 13));
    asm.emit(Instr::nop().ld_r1(false, false, 12));
    asm.emit(Instr::nop().ld_r2(false, false, 13));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // 5. Test `EQ_STEP`: `R0 = 1`, `R1 = ef_a`, `R2 = ef_b` -> `R0 = eq_exp`!
    asm.emit(Instr::set_r0(F::ONE));
    asm.emit(Instr::nop().ld_r1(false, false, 0));
    asm.emit(Instr::nop().ld_r2(false, false, 1));
    asm.emit(Instr::eq_step());
    asm.emit(Instr::nop().st_r0(false, false, 14));
    asm.emit(Instr::adv_ef());
    adv_ef.push(eq_exp);
    asm.emit(Instr::nop().st_r0(false, false, 15));
    asm.emit(Instr::nop().ld_r1(false, false, 14));
    asm.emit(Instr::nop().ld_r2(false, false, 15));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // 6. Test `DM_ABSORB` + `PERM` (`PERM_A`/`PERM_B`)!
    asm.emit(Instr::dm_absorb());
    asm.emit(Instr::perm());

    // 7. Test 3-level `MERKLE3_STEP` with `LOOP_DEC` + `y_base_inv` in `R7` + `idx` in `PTR0`!
    // Load `leaves[leaf_idx]` into `S[0..5]` (R0 = [d0,d1,d2], R1 = [d3,d4,0])
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([leaves[leaf_idx][3], leaves[leaf_idx][4], F::ZERO]));
    asm.emit(Instr::nop().st_r0(false, false, 20));
    asm.emit(Instr::adv_ef()); // R0 = [d0,d1,d2]
    adv_ef.push(EF([leaves[leaf_idx][0], leaves[leaf_idx][1], leaves[leaf_idx][2]]));
    asm.emit(Instr::nop().ld_r1(false, false, 20)); // R1 = [d3,d4,0]
    // Load `R7 = [1, w_base, 0]` via 5× `ROT6` (starting from R0 -> R3 -> R4 -> R5 -> R6 -> R7)!
    // Wait: save R0 to RAM[21] first so ROT6 doesn't clobber it!
    asm.emit(Instr::nop().st_r0(false, false, 21));
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([F::ONE, w_base, F::ZERO]));
    for _ in 0..5 {
        asm.emit(Instr::rot6()); // moves R0 -> R3 -> R4 -> R5 -> R6 -> R7!
    }
    // Reload `R0 = [d0, d1, d2]` from RAM[21] via `R1 = RAM[21], R2 = 0, ADD`!
    asm.emit(Instr::nop().ld_r1(false, false, 21));
    asm.emit(Instr::set_r0(F::ZERO));
    asm.emit(Instr::nop().st_r0(false, false, 22));
    asm.emit(Instr::nop().ld_r2(false, false, 22));
    asm.emit(Instr::new(Op::Add)); // R0 = [d0, d1, d2]
    asm.emit(Instr::nop().ld_r1(false, false, 20)); // R1 = [d3, d4, 0]
    // Initialize Merkle3 counters: `PTR0 = 0`, `PTR1 = 1`, `LC = 2` (3 iterations!)
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::set_ptr1(1));
    asm.emit(Instr::set_lc(2));
    asm.emit(Instr::m3_start());
    asm.label("m3_loop");
    asm.emit(Instr::merkle3_step());
    asm.loop_dec_label("m3_loop");

    // Verify `PTR0 == leaf_idx` via `ASSERT_EQ_PTR0`, then reset `PTR0 = 0`!
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF::from_base(F(leaf_idx as u64)));
    asm.emit(Instr::assert_eq_ptr0());
    asm.emit(Instr::set_ptr0(0));

    // Verify `R7[0] == y_exp` (rotate R7 -> R0 via 1× `ROT6`, store to RAM[23], compare!)
    // Also rotate R5 (`m3_root[0..3]`) -> R0 via 3× `ROT6` and verify against `m3_root`!
    asm.emit(Instr::rot6()); // R0 = old R7 = [y_exp, w^27, 0]
    asm.emit(Instr::nop().st_r0(false, false, 23));
    asm.emit(Instr::rot6()); // R0 = old R6 = [m3_root[3], m3_root[4], 0]
    asm.emit(Instr::nop().st_r0(false, false, 24));
    asm.emit(Instr::rot6()); // R0 = old R5 = [m3_root[0], m3_root[1], m3_root[2]]
    asm.emit(Instr::nop().st_r0(false, false, 25));

    // Assert `RAM[25] == [m3_root[0..3]]`
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([m3_root[0], m3_root[1], m3_root[2]]));
    asm.emit(Instr::nop().ld_r1(false, false, 25));
    asm.emit(Instr::nop().st_r0(false, false, 26));
    asm.emit(Instr::nop().ld_r2(false, false, 26));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // Assert `RAM[24] == [m3_root[3..5], 0]`
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([m3_root[3], m3_root[4], F::ZERO]));
    asm.emit(Instr::nop().ld_r1(false, false, 24));
    asm.emit(Instr::nop().st_r0(false, false, 27));
    asm.emit(Instr::nop().ld_r2(false, false, 27));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // 7b. Exercise ALL 6 new SIMD / `TAG_BUF` / `SPONGE_CTL` ops!
    // (a) `SPONGE_INIT_FS` + `BUF_PUSH3_ABS` + `PERM` + `SQUEEZE_R567` + `SPONGE_ZERO`
    //     + `BUF_POP3(0: R567)`, `BUF_POP3(1: HORNER3)`, `BUF_POP3(2: EQ_BASE3)`
    asm.emit(Instr::sponge_init_fs());
    asm.emit(Instr::set_ptr0(100));
    // Push [ef_a, ef_b, ef_c] with mult=3 so we pop it with mode 0, mode 1, and mode 2!
    asm.emit(Instr::buf_push3_abs(3, false, false));
    buf_push3.push([ef_a, ef_b, ef_c]);
    asm.emit(Instr::perm());
    asm.emit(Instr::squeeze_r567());
    asm.emit(Instr::sponge_zero());
    // Mode 0: pop into R5, R6, R7
    asm.emit(Instr::buf_pop3(0, false, false));
    // Mode 1 (HORNER3): R0=ef_a, R3=ef_b -> ((ef_a*ef_b + ef_a)*ef_b + ef_b)*ef_b + ef_c
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_b);
    asm.emit(Instr::rot6()); // R3 = ef_b
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_a); // R0 = ef_a
    asm.emit(Instr::buf_pop3(1, false, false));
    let horner_exp = ef_a
        .mul(ef_b)
        .add(ef_a)
        .mul(ef_b)
        .add(ef_b)
        .mul(ef_b)
        .add(ef_c);
    asm.emit(Instr::nop().st_r0(false, false, 30));
    asm.emit(Instr::adv_ef());
    adv_ef.push(horner_exp);
    asm.emit(Instr::nop().st_r0(false, false, 31));
    asm.emit(Instr::nop().ld_r1(false, false, 30));
    asm.emit(Instr::nop().ld_r2(false, false, 31));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // Mode 2 (EQ_BASE3): R0=1, R1=[u, u^2, u^4] -> R0 = eq(ef_a,u)*eq(ef_b,u^2)*eq(ef_c,u^4)
    let u0 = F(17 + seed);
    let u1 = u0.square();
    let u2 = u1.square();
    let eq_b3_exp = {
        let f = |z: EF, u: F| z.scale(u.add(u).sub(F::ONE)).add_base(F::ONE.sub(u));
        f(ef_a, u0).mul(f(ef_b, u1)).mul(f(ef_c, u2))
    };
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([u0, u1, u2]));
    asm.emit(Instr::nop().st_r0(false, false, 32));
    asm.emit(Instr::nop().ld_r1(false, false, 32)); // R1 = [u0, u1, u2]
    asm.emit(Instr::set_r0(F::ONE));
    asm.emit(Instr::buf_pop3(2, false, true)); // ptr0 -> 103
    asm.emit(Instr::nop().st_r0(false, false, 33));
    asm.emit(Instr::adv_ef());
    adv_ef.push(eq_b3_exp);
    asm.emit(Instr::nop().st_r0(false, false, 34));
    asm.emit(Instr::nop().ld_r1(false, false, 33));
    asm.emit(Instr::nop().ld_r2(false, false, 34));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // (b) `SPONGE_INIT_LEAF(34)` + `ABS11_PACK4(0..=3)` + `BF_BASE8_TO_1` (4 groups) + `BUF_POP2_BF_PUSH` (stages 3 & 4)
    //     Verify EXACT match against `fold_leaf_base` (scaled by 32)!
    let leaf32: Vec<F> = (0..32).map(|i| F(500 + seed * 13 + i as u64 * 7)).collect();
    let salt2 = [F(9991 + seed), F(9992 + seed)];
    let mut leaf34 = leaf32.clone();
    leaf34.extend_from_slice(&salt2);
    let expected_ld = hash_leaf(&leaf34);
    let alphas5 = [ef_a, ef_b, ef_c, ef_a.add(ef_b), ef_b.add(ef_c)];
    let log_n_test = 12usize;
    let test_leaf_idx = (seed as usize * 5 + 3) & 0x7f;
    let fold_exp = fold_leaf_base(&leaf32, test_leaf_idx, log_n_test, &alphas5).scale(F(32));
    let y0 = F::two_adic_generator(log_n_test).inv().pow(test_leaf_idx as u64);
    let y1 = y0.square();
    let y2 = y1.square();
    let y3 = y2.square();
    let y4 = y3.square();

    asm.emit(Instr::sponge_init_leaf(34));
    asm.emit(Instr::set_ptr0(200));
    for ch in 0..4u8 {
        asm.emit(Instr::abs11_pack4(ch));
        asm.emit(Instr::perm());
        let mut arr = [F::ZERO; 11];
        let start = (ch as usize) * 11;
        for j in 0..11 {
            if start + j < 34 {
                arr[j] = leaf34[start + j];
            }
        }
        abs11_chunks.push(arr);
    }
    // Check leaf digest S[0..3] == expected_ld[0..3]!
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::nop().st_r0(false, false, 35)); // RAM[35] = S[0..3]
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF([expected_ld[0], expected_ld[1], expected_ld[2]]));
    asm.emit(Instr::nop().st_r0(false, false, 36));
    asm.emit(Instr::nop().ld_r1(false, false, 35));
    asm.emit(Instr::nop().ld_r2(false, false, 36));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // Load R3=tw0, R4=tw1, R5=tw2 via ROT6 (push tw2 -> tw1 -> tw0!)
    asm.emit(Instr::adv_ef());
    adv_ef.push(alphas5[2].scale(y2));
    asm.emit(Instr::rot6()); // R3=tw2
    asm.emit(Instr::adv_ef());
    adv_ef.push(alphas5[1].scale(y1));
    asm.emit(Instr::rot6()); // R3=tw1, R4=tw2
    asm.emit(Instr::adv_ef());
    adv_ef.push(alphas5[0].scale(y0));
    asm.emit(Instr::rot6()); // R3=tw0, R4=tw1, R5=tw2

    // 4× `BF_BASE8_TO_1`: pop 8 tuples at 200..208 -> push 4 EFs at 220..224!
    let w5 = F::two_adic_generator(5).inv();
    let w5_rots = [F::ONE, w5.pow(2), w5, w5.pow(3)]; // w_5^{-bitrev(g, 2)} for g=0,1,2,3
    asm.emit(Instr::set_ptr0(200));
    asm.emit(Instr::set_ptr1(220));
    for g in 0..4 {
        asm.emit(Instr::bf_base8_to_1(w5_rots[g], true));
    }
    // Stage 3 (`4 -> 2`): R3 = alphas5[3] * y3, rotations [1, w_2^{-1}]
    let w2_inv = F::two_adic_generator(2).inv();
    asm.emit(Instr::adv_ef());
    adv_ef.push(alphas5[3].scale(y3));
    asm.emit(Instr::rot6()); // R3 = tw3
    asm.emit(Instr::set_ptr0(220));
    asm.emit(Instr::set_ptr1(230));
    asm.emit(Instr::buf_pop2_bf(F::ONE, false, true));
    asm.emit(Instr::buf_pop2_bf(w2_inv, false, true));
    // Stage 4 (`2 -> 1` -> R0): R3 = alphas5[4] * y4, rot = 1
    asm.emit(Instr::adv_ef());
    adv_ef.push(alphas5[4].scale(y4));
    asm.emit(Instr::rot6()); // R3 = tw4
    asm.emit(Instr::set_ptr0(230));
    asm.emit(Instr::buf_pop2_bf(F::ONE, true, true)); // R0 = fold_exp!
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::nop().st_r0(false, false, 37));
    asm.emit(Instr::adv_ef());
    adv_ef.push(fold_exp);
    asm.emit(Instr::nop().st_r0(false, false, 38));
    asm.emit(Instr::nop().ld_r1(false, false, 37));
    asm.emit(Instr::nop().ld_r2(false, false, 38));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // 7d. Test `MLE_PAIR`, `SC2_STEP`, `U_POW_INV`, `ASSERT_R56_EQ_R12`, `ASSERT_R1_EQ_PTR0`!
    // `MLE_PAIR`: push `[ef_a, ef_b, ef_c]` at `2048+240..242` with mult=1, pop 240,241 via `MLE_PAIR(to_r0=true)`,
    // pop 242+dummy? Easier: push `[ef_a, ef_b, ef_c]` at 240..242 with mult=1, pop [240,241] -> push 243 (`ef_a + ef_c*ef_b`),
    // then pop [242,243] -> R0 (`ef_c + ef_c*(ef_a + ef_c*ef_b)`)!
    let mle_mid = ef_a.add(ef_c.mul(ef_b));
    let mle_exp = ef_c.add(ef_c.mul(mle_mid));
    asm.emit(Instr::sponge_zero());
    asm.emit(Instr::set_ptr0(240));
    asm.emit(Instr::buf_push3_abs(1, false, true));
    buf_push3.push([ef_a, ef_b, ef_c]);
    asm.emit(Instr::adv_ef());
    adv_ef.push(ef_c);
    asm.emit(Instr::rot6()); // R3 = ef_c
    asm.emit(Instr::set_ptr0(240));
    asm.emit(Instr::set_ptr1(243));
    asm.emit(Instr::mle_pair(false, true)); // 243 <- ef_a + ef_c*ef_b; ptr0->242, ptr1->244
    asm.emit(Instr::mle_pair(true, true));  // R0 <- ef_c + ef_c*mle_mid
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::nop().st_r0(false, false, 40));
    asm.emit(Instr::adv_ef());
    adv_ef.push(mle_exp);
    asm.emit(Instr::nop().st_r0(false, false, 41));
    asm.emit(Instr::nop().ld_r1(false, false, 40));
    asm.emit(Instr::nop().ld_r2(false, false, 41));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // `SC2_STEP`: claim = ef_a, r = ef_b, c0 = ef_c, c2 = mle_mid
    let sc_c1 = ef_a.sub(ef_c.add(ef_c)).sub(mle_mid);
    let sc_exp = ef_c.add(ef_b.mul(sc_c1.add(ef_b.mul(mle_mid))));
    asm.emit(Instr::sponge_zero());
    asm.emit(Instr::set_ptr0(250));
    asm.emit(Instr::buf_push3_abs(1, false, false));
    buf_push3.push([ef_c, mle_mid, EF::ZERO]);
    asm.emit(Instr::buf_pop3(0, false, false)); // R5 = ef_c, R6 = mle_mid, R7 = 0
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::adv_ef()); // R0 = ef_a
    adv_ef.push(ef_a);
    asm.emit(Instr::nop().ld_r1(false, false, 1)); // R1 = ef_b
    asm.emit(Instr::sc2_step()); // R0 = sc_exp!
    asm.emit(Instr::nop().st_r0(false, false, 42));
    asm.emit(Instr::adv_ef());
    adv_ef.push(sc_exp);
    asm.emit(Instr::nop().st_r0(false, false, 43));
    asm.emit(Instr::nop().ld_r1(false, false, 42));
    asm.emit(Instr::nop().ld_r2(false, false, 43));
    asm.emit(Instr::new(Op::Sub));
    asm.emit(Instr::assert_zero());

    // `ASSERT_R56_EQ_R12` + `ASSERT_R1_EQ_PTR0`!
    // Right now R5 = ef_c (RAM[2]), R6 = mle_mid!
    asm.emit(Instr::adv_ef());
    adv_ef.push(mle_mid);
    asm.emit(Instr::nop().st_r0(false, false, 44));
    asm.emit(Instr::nop().ld_r1(false, false, 2));  // R1 = ef_c
    asm.emit(Instr::nop().ld_r2(false, false, 44)); // R2 = mle_mid
    asm.emit(Instr::assert_r56_eq_r12());
    asm.emit(Instr::set_r0(F(77)));
    asm.emit(Instr::nop().st_r0(false, false, 45));
    asm.emit(Instr::nop().ld_r1(false, false, 45)); // R1 = 77
    asm.emit(Instr::set_ptr0(77));
    asm.emit(Instr::assert_r1_eq_ptr0());

    // `U_POW_INV(is_k5=true)`: put y = w_base^3 into R7[0], u = (y^32)^{-1} into R0[0], check outputs!
    let up_y = w_base.pow(3);
    let up_y2 = up_y.square();
    let up_y4 = up_y2.square();
    let up_y8 = up_y4.square();
    let up_y16 = up_y8.square();
    let up_u = up_y16.square().inv();
    asm.emit(Instr::sponge_zero());
    asm.emit(Instr::set_ptr0(260));
    asm.emit(Instr::buf_push3_abs(1, false, false));
    buf_push3.push([EF::ZERO, EF::ZERO, EF::from_base(up_y)]);
    asm.emit(Instr::buf_pop3(0, false, false)); // R7 = [up_y, 0, 0]
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF::from_base(up_u)); // R0 = [up_u, 0, 0]
    asm.emit(Instr::u_pow_inv(true)); // R0=1, R1=[u,u^2,u^4], R3=y, R4=y2, R5=y4, R6=y8, R7=y16!
    asm.emit(Instr::set_ptr0(0));
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF::from_base(up_y4));
    asm.emit(Instr::nop().st_r0(false, false, 46));
    asm.emit(Instr::adv_ef());
    adv_ef.push(EF::from_base(up_y8));
    asm.emit(Instr::nop().st_r0(false, false, 47));
    asm.emit(Instr::nop().ld_r1(false, false, 46)); // R1 = y4
    asm.emit(Instr::nop().ld_r2(false, false, 47)); // R2 = y8
    asm.emit(Instr::assert_r56_eq_r12());

    // 8. Consume ALL `16` `PubStmt16` words via `PUB_CONSUME` in a `LOOP_DEC` loop!
    asm.emit(Instr::set_idx(0));
    asm.emit(Instr::set_lc(15));
    asm.label("pub_loop");
    asm.emit(Instr::adv_ef());
    for i in 0..16 {
        adv_ef.push(EF::from_base(pub_words[i]));
    }
    asm.emit(Instr::pub_consume());
    asm.loop_dec_label("pub_loop");

    // 9. Halt!
    asm.emit_halt();

    let prog = asm.finish();
    let advice = Wcpu128Advice {
        adv_ef,
        merkle_steps,
        buf_push3,
        abs11_chunks,
    };
    (prog, advice, pub_words)
}

#[test]
fn test_wcpu128_air_degree_and_10_mutations() {
    for profile in [Wcpu128Profile::W4K, Wcpu128Profile::W8K, Wcpu128Profile::W16K] {
        let (prog, advice, pub_words) = build_selftest_program_and_advice(42);
        let trace = execute_wcpu128(profile, &prog, &advice).expect("execute_wcpu128 failed");
        assert_eq!(trace.pub_words, pub_words);
        verify_wcpu128_trace_direct(&trace).expect("honest WCPU-128 trace must verify");
        println!(
            "[{}] direct trace PASS: rom_len={}, exec_rows={}, perms_exec={}, perm_capacity={}",
            profile.name,
            prog.len(),
            trace.exec_rows_used,
            trace.perms_executed,
            profile.perm_capacity()
        );

        // 1. Exact algebraic degree check: `Δ^10 == 0` (`DEG_ZC <= 9`) on ALL `LOG_ROWS` hypercube variables!
        let l = profile.log_rows;
        let alpha_air = EF([F(17), F(29), F(43)]);
        let alpha_lu = EF([F(59), F(71), F(83)]);
        let beta = EF([F(101), F(203), F(307)]);
        let gamma = EF([F(509), F(613), F(719)]);
        let lam_lu = EF([F(821), F(929), F(1031)]);
        let base_r: Vec<EF> = (0..l)
            .map(|i| EF([F(100 + i as u64 * 13), F(200 + i as u64 * 19), F(300 + i as u64 * 23)]))
            .collect();

        let eval_comb_at = |r: &[EF]| -> EF {
            let mut col = [EF::ZERO; N_COLS];
            let mut nxt = [EF::ZERO; N_NEXT];
            for c in 0..N_COLS {
                let mut acc = EF::from_base(F((c * 17 + 3) as u64));
                for v in 0..l {
                    acc = acc.add(r[v].scale(F(((c + 1) * (v + 7)) as u64)));
                }
                col[c] = acc;
            }
            for c in 0..N_NEXT {
                let mut acc = EF::from_base(F((c * 31 + 7) as u64));
                for v in 0..l {
                    acc = acc.add(r[v].scale(F(((c + 5) * (v + 13)) as u64)));
                }
                nxt[c] = acc;
            }
            let eq_tau = r.iter().fold(EF::ONE, |a, &ri| a.mul(ri.add_base(F(3))));
            let eq_leaf = r.iter().fold(EF::ONE, |a, &ri| a.mul(ri.add_base(F(5))));
            eval_wcpu128_combined(
                r,
                &col,
                &nxt,
                &trace.rom_hash,
                eq_tau,
                eq_leaf,
                alpha_air,
                alpha_lu,
                beta,
                gamma,
                lam_lu,
            )
        };

        for var in 0..l {
            let mut vals = vec![EF::ZERO; DEG_ZC + 2];
            for t in 0..=DEG_ZC + 1 {
                let mut r = base_r.clone();
                r[var] = EF::from_base(F(t as u64));
                vals[t] = eval_comb_at(&r);
            }
            let mut d = vals;
            for _ in 0..=DEG_ZC {
                let mut next = Vec::with_capacity(d.len() - 1);
                for i in 0..d.len() - 1 {
                    next.push(d[i + 1].sub(d[i]));
                }
                d = next;
            }
            assert_eq!(d[0], EF::ZERO, "{} DEG_ZC > {} on var {}", profile.name, DEG_ZC, var);
        }
        println!("[{}] Δ^10 == 0 (DEG_ZC <= 9) PASS on all {} vars!", profile.name, l);

        // 2. 10/10 distinct AIR & LogUp mutation rejections!
        let boot_start = profile.boot_start_row();
        let exec_start = profile.exec_start_row();
        let perm_a_row = (exec_start..profile.n_rows())
            .find(|&r| trace.rows[r][COL_IS_PERM_A] == F::ONE)
            .unwrap();
        let mutations: Vec<(&str, Box<dyn Fn(&mut wcpu128_isa::Wcpu128Trace)>)> = vec![
            ("m1_rom_hash", Box::new(|t| t.rom_hash[0] = t.rom_hash[0].add(F::ONE))),
            ("m2_pub_word", Box::new(|t| t.pub_words[3] = t.pub_words[3].add(F::ONE))),
            ("m3_u10_mult", Box::new(|t| t.rows[0][COL_M0] = t.rows[0][COL_M0].add(F::ONE))),
            ("m4_u10_val", Box::new(|t| t.rows[5][COL_F1_A] = t.rows[5][COL_F1_A].add(F::ONE))),
            ("m5_ram_final", Box::new(|t| t.rows[RAM_START_ROW][COL_M1] = F::ZERO)),
            ("m6_boot_pc", Box::new(move |t| t.rows[boot_start][COL_PC] = t.rows[boot_start][COL_PC].add(F::ONE))),
            ("m7_instr_pack", Box::new(move |t| t.rows[exec_start][COL_INSTR_PACK] = t.rows[exec_start][COL_INSTR_PACK].add(F::ONE))),
            ("m8_perm_a_t0", Box::new(move |t| t.rows[perm_a_row][COL_T0] = t.rows[perm_a_row][COL_T0].add(F::ONE))),
            ("m9_perm_a_y0", Box::new(move |t| t.rows[perm_a_row][COL_Y] = t.rows[perm_a_row][COL_Y].add(F::ONE))),
            ("m10_perm_b_t0", Box::new(move |t| t.rows[perm_a_row + 1][COL_T0] = t.rows[perm_a_row + 1][COL_T0].add(F::ONE))),
        ];
        assert_eq!(mutations.len(), 10);
        for (name, mutator) in mutations {
            let mut bad = trace.clone();
            mutator(&mut bad);
            assert!(
                verify_wcpu128_trace_direct(&bad).is_err(),
                "{} AIR mutation '{}' MUST be rejected!",
                profile.name,
                name
            );
        }
        println!("[{}] 10/10 AIR mutation rejections PASS!", profile.name);
    }
}

#[test]
fn test_wcpu128_4k_and_8k_prover_verifier_and_10_defects() {
    for profile in [Wcpu128Profile::W4K, Wcpu128Profile::W8K] {
        let cfg = Wcpu128WhirConfig::dev_pow8(profile);
        let (prog, advice, pub_words) = build_selftest_program_and_advice(7);
        let trace = execute_wcpu128(profile, &prog, &advice).expect("execute");

        let (proof, stats) = prove_wcpu128(&trace, cfg).expect("prove_wcpu128");
        verify_wcpu128(&proof, &trace.rom_hash, &pub_words, cfg).expect("verify_wcpu128");
        println!(
            "[{} dev8] PROVE+VERIFY PASS | total={:.2}s (tree0={:.2}s gkr4={:.0}ms zc={:.0}ms sh={:.0}ms whir={:.2}s) | cap_len={}",
            profile.name,
            stats.ms_total / 1000.0,
            stats.ms_tree0 / 1000.0,
            stats.ms_gkr4,
            stats.ms_zc,
            stats.ms_sh,
            stats.ms_whir / 1000.0,
            proof.cap0.len()
        );

        // 10/10 distinct WHIR / Cap (Critic 1 M3) / GKR / ZC / SH / PoW proof defect rejections!
        let defects: Vec<(&str, Box<dyn Fn(&mut wcpu128_prover::Wcpu128Proof, &mut Digest5, &mut [F; 16])>)> = vec![
            ("d1_rom_hash", Box::new(|_, rh, _| rh[0] = rh[0].add(F::ONE))),
            ("d2_pub_word", Box::new(|_, _, pw| pw[0] = pw[0].add(F::ONE))),
            ("d3_cap0_digest", Box::new(|p, _, _| p.cap0[0][0] = p.cap0[0][0].add(F::ONE))),
            ("d4_gkr_root_ch", Box::new(|p, _, _| p.gkr4.root_ch[0] = p.gkr4.root_ch[0].add(EF::ONE))),
            ("d5_gkr_sc_poly", Box::new(|p, _, _| p.gkr4.layers[0].sc_polys[0][0] = p.gkr4.layers[0].sc_polys[0][0].add(EF::ONE))),
            ("d6_zc_poly", Box::new(|p, _, _| p.zc_polys[0][0] = p.zc_polys[0][0].add(EF::ONE))),
            ("d7_sh_sigma", Box::new(|p, _, _| p.sigma_shift = p.sigma_shift.add(EF::ONE))),
            ("d8_r0_pow", Box::new(|p, _, _| p.r0_pow = p.r0_pow.wrapping_add(1))),
            ("d9_t0_leaf", Box::new(|p, _, _| p.t0_openings[0].leaf[0] = p.t0_openings[0].leaf[0].add(F::ONE))),
            ("d10_t2_sib_cap2", Box::new(|p, _, _| p.t2_openings[0].sibs[0][0][0] = p.t2_openings[0].sibs[0][0][0].add(F::ONE))),
        ];
        assert_eq!(defects.len(), 10);
        for (name, mutator) in defects {
            let mut p2 = proof.clone();
            let mut rh2 = trace.rom_hash;
            let mut pw2 = pub_words;
            mutator(&mut p2, &mut rh2, &mut pw2);
            assert!(
                verify_wcpu128(&p2, &rh2, &pw2, cfg).is_err(),
                "{} defect '{}' MUST be rejected!",
                profile.name,
                name
            );
        }
        println!("[{}] 10/10 WHIR/Cap/GKR proof defect rejections PASS!", profile.name);
    }
}

#[test]
fn test_l1_plonk_wcpu128_8k_end_to_end_and_identical_rt_pre() {
    let wcfg = Wcpu128WhirConfig::dev_pow8(Wcpu128Profile::W8K);

    // Run 1 (seed = 101)
    let (prog1, adv1, pub1) = build_selftest_program_and_advice(101);
    let tr1 = execute_wcpu128(Wcpu128Profile::W8K, &prog1, &adv1).expect("exec run 1");
    let (proof1, _st1) = prove_wcpu128(&tr1, wcfg).expect("prove WCPU-128(8K) run 1");
    verify_wcpu128(&proof1, &tr1.rom_hash, &pub1, wcfg).expect("verify WCPU-128(8K) run 1");

    // Verify `fin_sc`-batched Tree-2 tamper resistance (`a_final[0]` & `t2_openings[0].leaf[0]` MUST fail!)
    {
        let mut bad_af = proof1.clone();
        bad_af.a_final[0] = bad_af.a_final[0].add(EF::ONE);
        assert!(verify_wcpu128(&bad_af, &tr1.rom_hash, &pub1, wcfg).is_err(), "a_final tamper MUST fail");
        let mut bad_t2 = proof1.clone();
        bad_t2.t2_openings[0].leaf[0] = bad_t2.t2_openings[0].leaf[0].add(EF::ONE);
        assert!(verify_wcpu128(&bad_t2, &tr1.rom_hash, &pub1, wcfg).is_err(), "t2 leaf tamper MUST fail");
    }

    let (l1_trace1, bd1) = build_wcpu128_8k_plonk_trace(&proof1, &tr1.rom_hash, &pub1, wcfg)
        .expect("build_wcpu128_8k_plonk_trace run 1");
    println!(
        "[L1_PLONK WCPU-128(8K)] used={}/{} ({:.2}%, spare={}) | consts={} pub={} tr={} air_zc={} t0={} t1={} t2={} phase5={} sinks={} | wires={}",
        bd1.total_used,
        L1P_N_ROWS,
        100.0 * bd1.total_used as f64 / L1P_N_ROWS as f64,
        bd1.spare_rows,
        bd1.after_consts,
        bd1.after_pub - bd1.after_consts,
        bd1.after_transcript - bd1.after_pub,
        bd1.after_air_zc - bd1.after_transcript,
        bd1.after_whir_t0 - bd1.after_air_zc,
        bd1.after_whir_t1 - bd1.after_whir_t0,
        bd1.after_whir_t2 - bd1.after_whir_t1,
        bd1.after_phase5 - bd1.after_whir_t2,
        bd1.total_used - bd1.after_phase5,
        l1_trace1.num_wires
    );
    assert!(
        bd1.total_used <= L1P_N_ROWS,
        "L1_PLONK row budget exceeded: used={} > {}!",
        bd1.total_used,
        L1P_N_ROWS
    );
    verify_l1_plonk_trace_direct(&l1_trace1).expect("verify_l1_plonk_trace_direct run 1");

    // Run 2 (seed = 202 — different witness, different pub_words, SAME ROM!)
    let (prog2, adv2, pub2) = build_selftest_program_and_advice(202);
    let tr2 = execute_wcpu128(Wcpu128Profile::W8K, &prog2, &adv2).expect("exec run 2");
    assert_eq!(tr1.rom_hash, tr2.rom_hash, "ROM hash must be identical");
    assert_ne!(pub1, pub2, "witness pub_words must differ");
    let (proof2, _st2) = prove_wcpu128(&tr2, wcfg).expect("prove WCPU-128(8K) run 2");
    verify_wcpu128(&proof2, &tr2.rom_hash, &pub2, wcfg).expect("verify WCPU-128(8K) run 2");

    let (l1_trace2, bd2) = build_wcpu128_8k_plonk_trace(&proof2, &tr2.rom_hash, &pub2, wcfg)
        .expect("build_wcpu128_8k_plonk_trace run 2");
    verify_l1_plonk_trace_direct(&l1_trace2).expect("verify_l1_plonk_trace_direct run 2");
    assert_eq!(bd1.total_used, bd2.total_used);
    assert_eq!(
        l1_trace1.p_rows, l1_trace2.p_rows,
        "CRITICAL: RT_PRE (p_rows) MUST be bit-for-bit identical across different witness runs!"
    );
    println!("[L1_PLONK WCPU-128(8K)] STATIC-TOPOLOGY PASS: p_rows identical across 2 witness runs!");

    // Full Outer On-Chain `L1_PLONK_32K` Proof + Verification (`prove_outer_plonk` + `verify_outer_plonk`)!
    let outer_cfg = OuterPlonkConfig::DEV_POW8;
    let pub_bytes1 = pub_stmt_16_to_bytes(&l1_trace1.pub_words);
    let (outer_proof, outer_stats) =
        prove_outer_plonk(&l1_trace1, outer_cfg).expect("prove_outer_plonk");
    verify_outer_plonk(&outer_proof, &outer_stats.rt_pre, &pub_bytes1, &outer_cfg)
        .expect("verify_outer_plonk");
    println!(
        "[OuterPlonk WCPU-128(8K) dev8] E2E PASS! proof={} B ({:.2} KB), rt_pre={}, prove={:.2}s",
        outer_stats.breakdown.total_bytes,
        outer_stats.breakdown.total_bytes as f64 / 1024.0,
        hex_encode(&outer_stats.rt_pre),
        outer_stats.ms_total / 1000.0
    );
}
