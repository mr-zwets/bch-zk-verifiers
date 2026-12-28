//! Unit & adversarial tamper tests for unified `IVC_PLONK` (`P64K` & `P128K`).

use bch_reccpu_prover::field::{EF, F};
use bch_reccpu_prover::ivc_plonk::{
    ivc_plonk_round_geoms, prove_ivc_plonk, verify_ivc_plonk, IvcPlonkPrecomp, IvcPlonkProfile,
    IvcPlonkWhirConfig,
};
use bch_reccpu_prover::l1_plonk::{verify_l1_plonk_trace_direct, L1PlonkBuilder, L1PlonkTrace};

fn build_dummy_trace(log_rows: usize, seed: u64) -> L1PlonkTrace {
    let pub_words: [F; 16] = std::array::from_fn(|i| F(seed + 100 + i as u64));
    let mut b = L1PlonkBuilder::new_with_log_rows(log_rows, pub_words);
    let mut acc = b.one;
    for i in 0..16 {
        let pw = b.pub_consume(i);
        acc = b.ef_fma(acc, pw, b.one);
    }
    let u = b.witness_u11(1234);
    let u2 = b.witness_u11(77);
    let c42 = b.const_f(F(42));
    let p = b.pack3(u, u2, c42);
    let [x0, x1, x2] = b.unpack3(p);
    b.assert_eq(x0, u);
    b.assert_eq(x1, u2);
    b.assert_eq(x2, c42);
    let [w0, w1, w2, w3] = b.witness3_batch4([
        b.val_ef(acc).0,
        b.val_ef(p).0,
        b.val_ef(b.one).0,
        b.val_ef(b.zero).0,
    ]);
    let w0 = b.ef_fma(w0, b.zero, w0);
    let w3 = b.ef_fma(w3, b.zero, w3);
    let _sum = b.ef_add(w0, w1);
    let _prod = b.ef_mul(w2, w3);
    b.finish()
}

#[test]
fn ivc_plonk_p64k_and_p128k_roundtrip_and_tampers() {
    for &profile in &[IvcPlonkProfile::P64K, IvcPlonkProfile::P128K] {
        let geoms = ivc_plonk_round_geoms(profile);
        println!(
            "[{}] m_w={} m_pre={} gkr_layers={} r0_len={} caps={:?} path_depths={:?} tree_hs={:?}",
            profile.name,
            profile.m_w(),
            profile.m_pre(),
            profile.gkr_layers(),
            profile.gkr_r0_len(),
            geoms.map(|g| g.cap_len),
            geoms.map(|g| g.path_depth),
            geoms.map(|g| g.tree_h),
        );
        if profile == IvcPlonkProfile::P64K {
            assert_eq!(geoms.map(|g| g.cap_len), [1, 1, 1]);
        } else {
            assert_eq!(geoms.map(|g| g.cap_len), [6, 8, 6]);
        }

        let trace = build_dummy_trace(profile.log_rows, 7);
        verify_l1_plonk_trace_direct(&trace).expect("direct AIR check");

        let precomp = IvcPlonkPrecomp::build(profile, &trace.p_rows);
        let cfg = IvcPlonkWhirConfig::dev_pow8(profile);
        let (proof, stats) = prove_ivc_plonk(&trace, &precomp, cfg).expect("prove");
        println!("[{}] prove stats: {:?}", profile.name, stats);
        verify_ivc_plonk(&proof, &precomp.rt_pre, &trace.pub_words, cfg).expect("valid IVC_PLONK proof");

        // Adversarial tampers
        // 1. Wrong rt_pre
        let mut bad_rt = precomp.rt_pre;
        bad_rt[0] = bad_rt[0].add(F::ONE);
        assert!(verify_ivc_plonk(&proof, &bad_rt, &trace.pub_words, cfg).is_err(), "tamper rt_pre");

        // 2. Wrong pub_words
        let mut bad_pub = trace.pub_words;
        bad_pub[0] = bad_pub[0].add(F::ONE);
        assert!(verify_ivc_plonk(&proof, &precomp.rt_pre, &bad_pub, cfg).is_err(), "tamper pub_words");

        // 3. Wrong cap_pre
        let mut bad_cap = proof.clone();
        bad_cap.cap_pre[0][0] = bad_cap.cap_pre[0][0].add(F::ONE);
        assert!(verify_ivc_plonk(&bad_cap, &precomp.rt_pre, &trace.pub_words, cfg).is_err(), "tamper cap_pre");

        // 4. Wrong Tree_w leaf
        let mut bad_leaf = proof.clone();
        bad_leaf.t0_w_openings[0].leaf[0] = bad_leaf.t0_w_openings[0].leaf[0].add(F::ONE);
        assert!(verify_ivc_plonk(&bad_leaf, &precomp.rt_pre, &trace.pub_words, cfg).is_err(), "tamper t0_w leaf");

        // 5. Wrong Tree_pre leaf
        let mut bad_pre_leaf = proof.clone();
        bad_pre_leaf.t0_p_openings[0].leaf[0] = bad_pre_leaf.t0_p_openings[0].leaf[0].add(F::ONE);
        assert!(verify_ivc_plonk(&bad_pre_leaf, &precomp.rt_pre, &trace.pub_words, cfg).is_err(), "tamper t0_p leaf");

        // 6. Wrong GKR root
        let mut bad_gkr = proof.clone();
        bad_gkr.gkr4.root_ch[0] = bad_gkr.gkr4.root_ch[0].add(EF::ONE);
        assert!(verify_ivc_plonk(&bad_gkr, &precomp.rt_pre, &trace.pub_words, cfg).is_err(), "tamper gkr root");

        // 7. Wrong a_final
        let mut bad_af = proof.clone();
        bad_af.a_final[0] = bad_af.a_final[0].add(EF::ONE);
        assert!(verify_ivc_plonk(&bad_af, &precomp.rt_pre, &trace.pub_words, cfg).is_err(), "tamper a_final");

        println!("[{}] roundtrip + 7/7 tampers PASSED!", profile.name);
    }
}
