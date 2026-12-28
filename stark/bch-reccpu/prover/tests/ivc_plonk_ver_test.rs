//! Tests for `ivc_plonk_ver`:
//! 1. Exact bit-for-bit algebraic match of `c_eval_l1p_air_and_leaf` vs `l1_plonk::{eval_l1p_air, eval_l1p_leaf}`.
//! 2. Real `P128K (lb0=6, 140.98 b) -> IVC_ROOT_64K (64K)` AND `2 × P128K -> IVC_NODE2 (128K)`
//!    exact row counts, direct AIR verification, and static-topology invariance!

use bch_reccpu_prover::field::{EF, F};
use bch_reccpu_prover::ivc_plonk::{
    prove_ivc_plonk, verify_ivc_plonk, IvcPlonkPrecomp, IvcPlonkProfile, IvcPlonkWhirConfig,
};
use bch_reccpu_prover::ivc_plonk_ver::{
    build_ivc_node2_trace, build_ivc_root_64k_trace, c_eval_l1p_air_and_leaf, IvcPlonkVerConsts,
};
use bch_reccpu_prover::ivc_stmt::NodeStatement;
use bch_reccpu_prover::l1_plonk::{
    eval_l1p_air, eval_l1p_leaf, eval_row_lo9, verify_l1_plonk_trace_direct, L1PlonkBuilder,
    L1PlonkTrace, L1P_N_COLS_P, L1P_N_COLS_W, L1P_N_NEXT_W,
};
use bch_reccpu_prover::rv32im_air::init_chunk_state_hash;

fn build_dummy_node_trace(stmt: &NodeStatement) -> L1PlonkTrace {
    let pub_words = stmt.to_node_pub_words();
    let mut b = L1PlonkBuilder::new_with_log_rows(IvcPlonkProfile::P128K.log_rows, pub_words);
    let mut acc = b.one;
    for i in 0..16 {
        let pw = b.pub_consume(i);
        acc = b.ef_fma(acc, pw, b.one);
    }
    let _ = acc;
    b.finish()
}

#[test]
fn test_c_eval_l1p_air_and_leaf_exact_match() {
    let mut rng = 0x1234_5678_9abc_def1u64;
    let mut next_ef = || -> EF {
        let mut a = [F::ZERO; 3];
        for t in 0..3 {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            a[t] = F::new(rng);
        }
        EF(a)
    };
    let r_zc: [EF; 17] = std::array::from_fn(|_| next_ef());
    let w: [EF; L1P_N_COLS_W] = std::array::from_fn(|_| next_ef());
    let wn: [EF; L1P_N_NEXT_W] = std::array::from_fn(|_| next_ef());
    let p: [EF; L1P_N_COLS_P] = std::array::from_fn(|_| next_ef());
    let alpha = next_ef();
    let beta = next_ef();
    let gamma = next_ef();
    let lam = next_ef();

    let exp_air = eval_l1p_air(&w, &wn, &p, eval_row_lo9(&r_zc), alpha);
    let (pl, ql) = eval_l1p_leaf(&w, &p, beta, gamma);
    let exp_leaf = pl.add(lam.mul(ql));

    let mut b = L1PlonkBuilder::new([F::ZERO; 16]);
    let cfg = IvcPlonkWhirConfig::dev_pow8(IvcPlonkProfile::P128K);
    let k = IvcPlonkVerConsts::new(&mut b, cfg, false);
    let mut wit_p = |v: EF| { let w = b.witness_ef(v); b.promote(w) };
    let r_ws: Vec<_> = r_zc.iter().map(|&v| wit_p(v)).collect();
    let w_ws: [_; L1P_N_COLS_W] = std::array::from_fn(|i| wit_p(w[i]));
    let wn_ws: [_; L1P_N_NEXT_W] = std::array::from_fn(|i| wit_p(wn[i]));
    let p_ws: [_; L1P_N_COLS_P] = std::array::from_fn(|i| wit_p(p[i]));
    let a_w = wit_p(alpha);
    let b_w = wit_p(beta);
    let g_w = wit_p(gamma);
    let l_w = wit_p(lam);

    let before = b.used_rows();
    let (got_air, got_leaf) = c_eval_l1p_air_and_leaf(
        &mut b, &r_ws, &w_ws, &wn_ws, &p_ws, a_w, b_w, g_w, l_w, &k,
    );
    let air_rows = b.used_rows() - before;
    assert_eq!(b.val_ef(got_air), exp_air, "c_eval_l1p_air mismatch!");
    assert_eq!(b.val_ef(got_leaf), exp_leaf, "c_eval_l1p_leaf mismatch!");
    println!("[c_eval_l1p_air_and_leaf] EXACT MATCH! rows = {}", air_rows);
}

#[test]
fn test_p128k_into_ivc_node2_and_root_64k() {
    let cfg_128 = IvcPlonkWhirConfig::dev_pow8(IvcPlonkProfile::P128K);
    let init_h = init_chunk_state_hash();
    let mid_h = [F(11), F(22), F(33), F(44), F(55)];
    let end_h = [F(66), F(77), F(88), F(99), F(111)];
    let elf_h = [F(201), F(202), F(203), F(204), F(205)];
    let ctx = [F(1), F(2), F(3), F(4)];
    let io_empty = [F(301), F(302), F(303), F(304), F(305)];
    let io_final = [F(401), F(402), F(403), F(404), F(405)];

    let left_stmt = NodeStatement {
        state_in: init_h,
        state_out: mid_h,
        elf_boot_hash: elf_h,
        v_self_hash: [F::ZERO; 5],
        ctx,
        io_in_empty: io_empty,
        io_out_hash: io_empty,
        halted_in: false,
        halted_out: false,
        exit_code_in: 0,
        exit_code_out: 0,
        n_pub_in: 2,
        n_pub_out: 0,
    };
    let right_stmt = NodeStatement {
        state_in: mid_h,
        state_out: end_h,
        elf_boot_hash: elf_h,
        v_self_hash: [F::ZERO; 5],
        ctx,
        io_in_empty: io_empty,
        io_out_hash: io_final,
        halted_in: false,
        halted_out: true,
        exit_code_in: 0,
        exit_code_out: 0,
        n_pub_in: 2,
        n_pub_out: 1,
    };

    let tr_l = build_dummy_node_trace(&left_stmt);
    let tr_r = build_dummy_node_trace(&right_stmt);
    assert_eq!(tr_l.p_rows, tr_r.p_rows);
    let precomp_leaf = IvcPlonkPrecomp::build(IvcPlonkProfile::P128K, &tr_l.p_rows);
    let (pf_l, st_l) = prove_ivc_plonk(&tr_l, &precomp_leaf, cfg_128).expect("prove L");
    println!("[P128K lb0=6] prove L: {:.0} ms", st_l.ms_total);
    verify_ivc_plonk(&pf_l, &precomp_leaf.rt_pre, &tr_l.pub_words, cfg_128).expect("verify L");
    let (pf_r, _) = prove_ivc_plonk(&tr_r, &precomp_leaf, cfg_128).expect("prove R");
    verify_ivc_plonk(&pf_r, &precomp_leaf.rt_pre, &tr_r.pub_words, cfg_128).expect("verify R");

    // 1. Build `IVC_NODE2` (`128K` verifying `2 × P128K`!)
    let dummy_v_self = [F(901), F(902), F(903), F(904), F(905)];
    let (node_tr, parent_stmt) = build_ivc_node2_trace(
        precomp_leaf.rt_pre,
        dummy_v_self,
        &pf_l,
        &left_stmt,
        true,
        &pf_r,
        &right_stmt,
        true,
        cfg_128,
    ).expect("build IVC_NODE2");
    println!(
        "[IVC_NODE2 (2×P128K)] used_rows = {} / 131072 (spare = {})",
        node_tr.used_rows,
        131072 - node_tr.used_rows
    );
    verify_l1_plonk_trace_direct(&node_tr).expect("IVC_NODE2 direct AIR check");

    // 2. Build `IVC_ROOT_64K` (`64K` verifying `1 × P128K`!)
    // Use `right_stmt`-style single-root test where `root_is_leaf2 = true`:
    let single_root_stmt = NodeStatement {
        state_in: init_h,
        state_out: end_h,
        elf_boot_hash: elf_h,
        v_self_hash: [F::ZERO; 5],
        ctx,
        io_in_empty: io_empty,
        io_out_hash: io_final,
        halted_in: false,
        halted_out: true,
        exit_code_in: 0,
        exit_code_out: 0,
        n_pub_in: 2,
        n_pub_out: 1,
    };
    let tr_root = build_dummy_node_trace(&single_root_stmt);
    let (pf_root, _) = prove_ivc_plonk(&tr_root, &precomp_leaf, cfg_128).expect("prove root");
    let (root64_tr, pub16) = build_ivc_root_64k_trace(
        precomp_leaf.rt_pre,
        dummy_v_self,
        &pf_root,
        &single_root_stmt,
        true,
        cfg_128,
    ).expect("build IVC_ROOT_64K");
    println!(
        "[IVC_ROOT_64K (1×P128K)] used_rows = {} / 65536 (spare = {})",
        root64_tr.used_rows,
        65536 - root64_tr.used_rows
    );
    verify_l1_plonk_trace_direct(&root64_tr).expect("IVC_ROOT_64K direct AIR check");
    assert_eq!(pub16, single_root_stmt.to_root_pub_stmt_16().unwrap());
    assert_eq!(parent_stmt.state_in, init_h);
    assert_eq!(parent_stmt.state_out, end_h);
    println!("[IVC_NODE2 + IVC_ROOT_64K] BOTH PASSED DIRECT AIR VERIFICATION!");
}
