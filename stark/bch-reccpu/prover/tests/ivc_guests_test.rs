use bch_reccpu_prover::emu::emulate_elf_chunked;
use bch_reccpu_prover::field::F;
use bch_reccpu_prover::ivc_demos::load_ivc_guest;
use bch_reccpu_prover::ivc_tree::next_ivc_chunk_count;
use bch_reccpu_prover::rv32im_air::{build_rv32im_chunk_trace, verify_trace_direct, PublicStatement};
use bch_reccpu_prover::sha256::hex_encode;

#[test]
fn test_ivc_rust_demos_emulation_and_tampers() {
    let ctx_u64 = [
        0x0012_3456_789A_BCDE,
        0x00FE_DCBA_9876_5432,
        0x00AA_BBCC_DDEE_FF01,
        0x0001_0203_0405_0607,
    ];
    let ctx_f = ctx_u64.map(F);

    // ------------------------------------------------------------------
    // 1. rust_rollup_pq_32tx (`K = 8` chunks)
    // ------------------------------------------------------------------
    {
        let (elf, pub_in, wit, exp_out, exp_k) =
            load_ivc_guest("rust_rollup_pq_32tx", ctx_u64).expect("load rust_rollup_pq_32tx");
        let exec = emulate_elf_chunked(&elf, &pub_in, &wit, &ctx_u64, 64 * 4095, 0)
            .expect("emulate rust_rollup_pq_32tx");
        assert_eq!(exec.exit_code, 0, "rollup_pq_32tx exit_code != 0");
        let total_cycles: usize = exec.chunks.iter().map(|c| c.steps.len()).sum();
        let total_p2: usize = exec.chunks.iter().map(|c| c.p2_calls.len()).sum();
        let active_chunks = exec.chunks.len();
        let k = next_ivc_chunk_count(active_chunks).unwrap();
        assert_eq!(exec.pub_outputs.len(), 8);
        for i in 0..8 {
            assert_eq!(exec.pub_outputs[&(i as u32)], exp_out[i], "rollup pub_out[{}] mismatch", i);
        }
        // Verify chunk 0 trace directly against AIR (also checks boot ROM + RO .rodata fit!)
        let st0 = PublicStatement::from_elf_chunk(&elf, &exec.chunks[0], &pub_in, ctx_f).unwrap();
        let tr0 = build_rv32im_chunk_trace(&exec.chunks[0], &st0);
        verify_trace_direct(&tr0, &st0).expect("rollup chunk 0 AIR verify failed");

        let mut ph_bytes = [0u8; 40];
        for i in 0..5 {
            ph_bytes[8 * i..8 * i + 8].copy_from_slice(&st0.prog_hash_gl16[i].to_le_bytes());
        }
        println!(
            "[DEMO 1: rust_rollup_pq_32tx] exit=0 | cycles={} | p2_calls={} | active_chunks={} | K={} (exp={}) | rom={} | prog_hash_gl16={}",
            total_cycles, total_p2, active_chunks, k, exp_k, st0.rom.len(), hex_encode(&ph_bytes)
        );
        assert!(k <= exp_k, "rust_rollup_pq_32tx needs K={} > expected {}", k, exp_k);

        // Adversarial tampers on rollup witness:
        // (a) Corrupt a WOTS+C signature word -> must fail with non-zero exit code (30 = old_root mismatch)
        let mut bad_sig = wit.clone();
        let last = bad_sig.len() - 1;
        bad_sig[last] ^= 1;
        let r_bad_sig = emulate_elf_chunked(&elf, &pub_in, &bad_sig, &ctx_u64, 64 * 4095, 0).unwrap();
        assert_ne!(r_bad_sig.exit_code, 0, "tampered WOTS+C sig unexpectedly exited 0!");

        // (b) Corrupt live CTX -> must fail with non-zero exit code (signatures bound to CTX!)
        let mut bad_ctx = ctx_u64;
        bad_ctx[0] ^= 1;
        let r_bad_ctx = emulate_elf_chunked(&elf, &pub_in, &wit, &bad_ctx, 64 * 4095, 0).unwrap();
        assert_ne!(r_bad_ctx.exit_code, 0, "tampered CTX unexpectedly exited 0!");

        // (c) Corrupt a tx amount (breaks state_root / sig) -> non-zero exit
        let mut bad_amt = wit.clone();
        bad_amt[34 + 2] += 1;
        let r_bad_amt = emulate_elf_chunked(&elf, &pub_in, &bad_amt, &ctx_u64, 64 * 4095, 0).unwrap();
        assert_ne!(r_bad_amt.exit_code, 0, "tampered tx amount unexpectedly exited 0!");
    }

    // ------------------------------------------------------------------
    // 2. rust_spv_header_chain (`K = 16` chunks)
    // ------------------------------------------------------------------
    {
        let (elf, pub_in, wit, exp_out, exp_k) =
            load_ivc_guest("rust_spv_header_chain", ctx_u64).expect("load rust_spv_header_chain");
        let exec = emulate_elf_chunked(&elf, &pub_in, &wit, &ctx_u64, 64 * 4095, 0)
            .expect("emulate rust_spv_header_chain");
        assert_eq!(exec.exit_code, 0, "spv_header_chain exit_code != 0");
        let total_cycles: usize = exec.chunks.iter().map(|c| c.steps.len()).sum();
        let total_p2: usize = exec.chunks.iter().map(|c| c.p2_calls.len()).sum();
        let active_chunks = exec.chunks.len();
        let k = next_ivc_chunk_count(active_chunks).unwrap();
        assert_eq!(exec.pub_outputs.len(), 8);
        for i in 0..8 {
            assert_eq!(exec.pub_outputs[&(i as u32)], exp_out[i], "spv pub_out[{}] mismatch", i);
        }
        let st0 = PublicStatement::from_elf_chunk(&elf, &exec.chunks[0], &pub_in, ctx_f).unwrap();
        let tr0 = build_rv32im_chunk_trace(&exec.chunks[0], &st0);
        verify_trace_direct(&tr0, &st0).expect("spv chunk 0 AIR verify failed");

        let mut ph_bytes = [0u8; 40];
        for i in 0..5 {
            ph_bytes[8 * i..8 * i + 8].copy_from_slice(&st0.prog_hash_gl16[i].to_le_bytes());
        }
        println!(
            "[DEMO 2: rust_spv_header_chain] exit=0 | cycles={} | p2_calls={} | active_chunks={} | K={} (exp={}) | rom={} | prog_hash_gl16={}",
            total_cycles, total_p2, active_chunks, k, exp_k, st0.rom.len(), hex_encode(&ph_bytes)
        );
        assert!(k <= exp_k, "rust_spv_header_chain needs K={} > expected {}", k, exp_k);

        // Adversarial tampers on SPV chain:
        // (a) Corrupt nonce of header 2 -> breaks PoW target (exit 82)
        let mut bad_nonce = wit.clone();
        bad_nonce[9 + 2 * 20 + 19] ^= 1;
        let r_bad_nonce = emulate_elf_chunked(&elf, &pub_in, &bad_nonce, &ctx_u64, 64 * 4095, 0).unwrap();
        assert_ne!(r_bad_nonce.exit_code, 0, "tampered PoW nonce unexpectedly exited 0!");

        // (b) Corrupt prevBlockHash of header 1 -> breaks linkage (exit 51)
        let mut bad_prev = wit.clone();
        bad_prev[9 + 20 + 1] ^= 1;
        let r_bad_prev = emulate_elf_chunked(&elf, &pub_in, &bad_prev, &ctx_u64, 64 * 4095, 0).unwrap();
        assert_eq!(r_bad_prev.exit_code, 51, "tampered prev_hash should exit 51");

        // (c) Corrupt anchor pub_in -> exit 45
        let mut bad_anc = pub_in.clone();
        bad_anc[0] ^= 1;
        let r_bad_anc = emulate_elf_chunked(&elf, &bad_anc, &wit, &ctx_u64, 64 * 4095, 0).unwrap();
        assert_eq!(r_bad_anc.exit_code, 45, "tampered anchor should exit 45");
    }
}
