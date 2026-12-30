#![allow(dead_code)]
//! Witness generators & ELF loaders for the real safe `#![no_std]` Rust Multi-Chunk IVC guests:
//! 1. **`rust_rollup_pq_32tx`** (`K = 8` chunks):
//!    32-tx / 16-account Poseidon2 Merkle Rollup + 4 independent 128-bit Post-Quantum `WOTS+C`
//!    (`w=16, L=36, S=360`, `EUF-CMA`, key-rotating, live `CTX`-bound) committee signatures.
//! 2. **`rust_spv_header_chain`** (`K = 16` chunks):
//!    4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier (`prevBlockHash` linkage +
//!    compact `nBits` PoW target check + monotonic `nTime` + live `CTX` binding).

use std::path::PathBuf;

use crate::dm_gl16::compress16_u32;
use crate::elf::ElfImage;
use crate::emu::ctx_limbs_to_u32_words;
use crate::sha256::sha256;

const DOMAIN_P2_LEAF2: u32 = 0x5032_4C32;
const DOMAIN_P2_STATE: u32 = 0x5032_5354;
const DOMAIN_COMMITTEE_PK: u32 = 0x4350_4B34; // "CPK4"
const DOMAIN_WOTS_PK: u32 = 0x5750_4B30;
const DOMAIN_WOTS_MSG: u32 = 0x574D_5347;
const DOMAIN_WOTS_CHAIN: u32 = 0x574F_5453;
const WOTS_L: usize = 36;
const WOTS_MAX_STEP: u32 = 15;
const WOTS_TARGET_SUM: u32 = 360;
const FEE_DENOM: u32 = 10_000;
const HALF_FEE_DENOM: u32 = 5_000;

const DOMAIN_SPV_ANCHOR: u32 = 0x5350_5641; // "SPVA"
const DOMAIN_SPV_BIND: u32 = 0x5350_5634;   // "SPV4"
pub const SPV_N_HEADERS: usize = 4;

fn p2_pair(l: &[u32; 8], r: &[u32; 8]) -> [u32; 8] {
    let mut inp = [0u32; 16];
    inp[0..8].copy_from_slice(l);
    inp[8..16].copy_from_slice(r);
    compress16_u32(&inp)
}

fn compute_p2_state_root_16(accts: &[(u32, u32); 16], fee_pool: u32) -> [u32; 8] {
    let mut mid = [[0u32; 8]; 4];
    for g in 0..4 {
        let a0 = 4 * g;
        let mut inp = [0u32; 16];
        inp[0] = DOMAIN_P2_LEAF2;
        inp[1] = (2 * g) as u32;
        inp[2] = accts[a0].0;
        inp[3] = accts[a0].1;
        inp[4] = accts[a0 + 1].0;
        inp[5] = accts[a0 + 1].1;
        let l = compress16_u32(&inp);

        inp[1] = (2 * g + 1) as u32;
        inp[2] = accts[a0 + 2].0;
        inp[3] = accts[a0 + 2].1;
        inp[4] = accts[a0 + 3].0;
        inp[5] = accts[a0 + 3].1;
        let r = compress16_u32(&inp);

        mid[g] = p2_pair(&l, &r);
    }
    let q0 = p2_pair(&mid[0], &mid[1]);
    let q1 = p2_pair(&mid[2], &mid[3]);
    let root_only = p2_pair(&q0, &q1);
    let meta = [DOMAIN_P2_STATE, 16, fee_pool, 0, 0, 0, 0, 0];
    p2_pair(&root_only, &meta)
}

fn hash_committee_4(pks: &[[u32; 8]; 4]) -> [u32; 8] {
    let l = p2_pair(&pks[0], &pks[1]);
    let r = p2_pair(&pks[2], &pks[3]);
    let top = p2_pair(&l, &r);
    let dom = [DOMAIN_COMMITTEE_PK, 4, 0, 0, 0, 0, 0, 0];
    p2_pair(&top, &dom)
}

fn wots_c_chain_128(
    start: &[u32; 4],
    pk_seed: &[u32; 4],
    ch: u32,
    from_step: u32,
    to_step: u32,
) -> [u32; 4] {
    let mut inp = [0u32; 16];
    inp[0..4].copy_from_slice(start);
    inp[4] = DOMAIN_WOTS_CHAIN;
    inp[5..9].copy_from_slice(pk_seed);
    inp[9] = ch;
    for step in from_step..to_step {
        inp[10] = step;
        let out = compress16_u32(&inp);
        inp[0..4].copy_from_slice(&out[4..8]);
    }
    inp[0..4].try_into().unwrap()
}

/// Build real 32-tx / 16-account Poseidon2 Merkle Rollup + 4 independent 128-bit PQ `WOTS+C`
/// committee signatures witness + public I/O for `rust_rollup_pq_32tx.elf`.
pub fn build_rollup_pq_32tx_io(ctx_u64: [u64; 4]) -> (Vec<u32>, Vec<u32>, [u32; 8]) {
    let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
    let old_fee_pool: u32 = 5_000;
    let mut accts: [(u32, u32); 16] = std::array::from_fn(|i| {
        (50_000 + (i as u32) * 3_500, (i as u32) % 3)
    });
    let old_state_root = compute_p2_state_root_16(&accts, old_fee_pool);

    // Build 32 deterministic valid transfers exercising all 16 accounts & varied fee_bps
    let mut txs: Vec<[u32; 5]> = Vec::with_capacity(32);
    let mut cur_accts = accts;
    let mut fee_pool = old_fee_pool;
    for t in 0..32u32 {
        let from = (t * 5 + 1) & 15;
        let mut to = (t * 7 + 3) & 15;
        if to == from {
            to = (to + 1) & 15;
        }
        let amount = 1_000 + (t * 173) % 2_500;
        let expected_nonce = cur_accts[from as usize].1;
        let fee_bps = 25 + (t % 5) * 15; // 25..85 bps
        let prod = amount * fee_bps;
        let mut fee = prod / FEE_DENOM;
        if (prod % FEE_DENOM) >= HALF_FEE_DENOM && fee < amount {
            fee += 1;
        }
        let net = amount - fee;
        cur_accts[from as usize].0 -= amount;
        cur_accts[from as usize].1 += 1;
        cur_accts[to as usize].0 += net;
        fee_pool += fee;
        txs.push([from, to, amount, expected_nonce, fee_bps]);
    }
    let new_state_root = compute_p2_state_root_16(&cur_accts, fee_pool);

    // 4 independent 128-bit PQ WOTS+C committee signers (`s = 0..4`) with key rotation!
    let mut old_pks = [[0u32; 8]; 4];
    let mut next_pks = [[0u32; 8]; 4];
    let mut sk_seeds = [[0u32; 4]; 4];
    let mut pk_seeds = [[0u32; 4]; 4];
    let mut all_sks = [[[0u32; 4]; WOTS_L]; 4];

    for s in 0..4usize {
        let sid = s as u32;
        sk_seeds[s] = [
            0x514B_534B ^ (sid * 0x0101_0101),
            0x1337_CAFE ^ (sid * 0x1111_2222),
            0xDEAD_BEEF ^ (sid * 0x3333_4444),
            0x2026_0515 + sid,
        ];
        pk_seeds[s] = [
            0x504B_5344 ^ (sid * 0x0505_0505),
            0x4243_4821 + sid * 17,
            0x900D_F00D ^ (sid * 0x0F0F_0F0F),
            0x0001_2800 + sid,
        ];
        let mut next_in = [0u32; 16];
        next_in[0] = 0x4E45_5854 ^ sid;
        next_in[1..5].copy_from_slice(&pk_seeds[s]);
        next_in[5] = 0x2026_0516 + sid;
        next_pks[s] = compress16_u32(&next_in);

        let mut tops = [[0u32; 4]; WOTS_L];
        for ch in 0..WOTS_L {
            let mut s_in = [0u32; 16];
            s_in[0] = 0x5753_4B30 ^ sid;
            s_in[1..5].copy_from_slice(&sk_seeds[s]);
            s_in[5] = ch as u32;
            let out = compress16_u32(&s_in);
            all_sks[s][ch] = out[0..4].try_into().unwrap();
            tops[ch] = wots_c_chain_128(&all_sks[s][ch], &pk_seeds[s], ch as u32, 0, WOTS_MAX_STEP);
        }
        let mut pk_buf = [0u32; 16];
        pk_buf[0] = DOMAIN_WOTS_PK;
        pk_buf[1..5].copy_from_slice(&pk_seeds[s]);
        pk_buf[5] = WOTS_L as u32;
        pk_buf[6] = sid;
        for pair in 0..(WOTS_L / 2) {
            pk_buf[8..12].copy_from_slice(&tops[2 * pair]);
            pk_buf[12..16].copy_from_slice(&tops[2 * pair + 1]);
            let out = compress16_u32(&pk_buf);
            pk_buf[0..8].copy_from_slice(&out);
        }
        old_pks[s] = pk_buf[0..8].try_into().unwrap();
    }

    let old_committee_root = hash_committee_4(&old_pks);
    let next_committee_root = hash_committee_4(&next_pks);
    let old_root = p2_pair(&old_state_root, &old_committee_root);
    let new_root = p2_pair(&new_state_root, &next_committee_root);

    let h1 = p2_pair(&old_root, &new_root);
    let h_msg = p2_pair(&h1, &ctx_words);

    // Assemble witness
    let mut wit = Vec::with_capacity(34 + 32 * 5 + 32 + 4 * 151);
    wit.push(old_fee_pool);
    for &(bal, nonce) in &accts {
        wit.push(bal);
        wit.push(nonce);
    }
    wit.push(txs.len() as u32);
    for tx in &txs {
        wit.extend_from_slice(tx);
    }
    for pk in &next_pks {
        wit.extend_from_slice(pk);
    }

    // Grind constant-sum WOTS+C counter for each of the 4 independent signers
    for s in 0..4usize {
        let sid = s as u32;
        let (salt0, salt1) = {
            let mut s_in = [0u32; 16];
            s_in[0] = 0x5753_4C54 ^ sid;
            s_in[1..5].copy_from_slice(&sk_seeds[s]);
            s_in[5..13].copy_from_slice(&h_msg);
            let out = compress16_u32(&s_in);
            (out[0] | 1, out[1] | 1)
        };
        let msg_hdr_base = [
            DOMAIN_WOTS_MSG ^ sid,
            0,
            pk_seeds[s][0],
            pk_seeds[s][1],
            pk_seeds[s][2],
            pk_seeds[s][3],
            salt0,
            salt1,
        ];
        let mut ctr = 0u32;
        let digits: [u32; WOTS_L] = loop {
            let mut hdr = msg_hdr_base;
            hdr[1] = ctr;
            let digest = p2_pair(&hdr, &h_msg);
            let mut digs = [0u32; WOTS_L];
            let mut sum = 0u32;
            let mut pos = 0usize;
            for wi in 0..5 {
                let mut word = digest[wi];
                let count = if wi < 4 { 8 } else { 4 };
                for _ in 0..count {
                    let d = word & 0xf;
                    digs[pos] = d;
                    sum += d;
                    word >>= 4;
                    pos += 1;
                }
            }
            if sum == WOTS_TARGET_SUM {
                break digs;
            }
            ctr = ctr.checked_add(1).expect("WOTS+C counter overflow");
        };

        wit.push(ctr);
        wit.extend_from_slice(&pk_seeds[s]);
        wit.push(salt0);
        wit.push(salt1);
        for ch in 0..WOTS_L {
            let sig_i = wots_c_chain_128(&all_sks[s][ch], &pk_seeds[s], ch as u32, 0, digits[ch]);
            wit.extend_from_slice(&sig_i);
        }
    }

    // Silence unused-mut lint on `accts`
    let _ = &mut accts;
    (old_root.to_vec(), wit, new_root)
}

// =========================================================================
// Guest 2: 4-Header Bitcoin/BCH Double-SHA-256 PoW SPV Chain Verifier
// =========================================================================

fn bytes32_to_be_u32s(b: &[u8; 32]) -> [u32; 8] {
    std::array::from_fn(|i| u32::from_be_bytes(b[4 * i..4 * i + 4].try_into().unwrap()))
}

fn be_u32s_to_bytes(ws: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(ws.len() * 4);
    for &w in ws {
        out.extend_from_slice(&w.to_be_bytes());
    }
    out
}

fn decode_nbits_target_be(nbits: u32) -> [u32; 8] {
    let mut target = [0u32; 8];
    let exp = (nbits >> 24) as usize;
    let mant = nbits & 0x007f_ffff;
    assert!(mant != 0 && (nbits & 0x0080_0000) == 0 && exp <= 32);
    if exp <= 3 {
        target[7] = mant >> (8 * (3 - exp));
        return target;
    }
    let start_byte = 32 - exp;
    let bytes = [(mant >> 16) & 0xff, (mant >> 8) & 0xff, mant & 0xff];
    for (bi, &bv) in bytes.iter().enumerate() {
        let pos = start_byte + bi;
        if pos < 32 {
            let word_idx = pos >> 2;
            let shift = (3 - (pos & 3)) << 3;
            target[word_idx] |= bv << shift;
        }
    }
    target
}

fn u256_be_le(a: &[u32; 8], b: &[u32; 8]) -> bool {
    for i in 0..8 {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

fn double_sha256_header80(hdr_be: &[u32; 20]) -> [u32; 8] {
    let raw = be_u32s_to_bytes(hdr_be);
    assert_eq!(raw.len(), 80);
    let inner = sha256(&raw);
    let outer = sha256(&inner);
    bytes32_to_be_u32s(&outer)
}

fn hash_wire_to_pow_be(h_wire: &[u32; 8]) -> [u32; 8] {
    std::array::from_fn(|i| h_wire[7 - i].swap_bytes())
}

/// Build 4 genuinely mined, chained 80-byte Bitcoin/BCH headers (real FIPS 180-4 Double-SHA-256 PoW,
/// `nBits = 0x1f00ffff` = 16 leading zero bits per header, monotonic `nTime`, strict `prevBlockHash`
/// linkage, and live CashToken `CTX` binding) for `rust_spv_header_chain.elf`.
pub fn build_spv_header_chain_io(ctx_u64: [u64; 4]) -> (Vec<u32>, Vec<u32>, [u32; 8]) {
    let ctx_words = ctx_limbs_to_u32_words(&ctx_u64);
    // Real Bitcoin/BCH genesis-anchored deterministic prevBlockHash
    let anchor_bytes = sha256(b"BCH-2026-SPV-ANCHOR-GENESIS-v1");
    let anchor_prev = bytes32_to_be_u32s(&anchor_bytes);
    // Compact target `0x1f00ffff`: target = 0x0000ffff << 224 (16-bit real PoW, ~65k hashes/header, ~15 ms total)
    let max_nbits: u32 = 0x1f00_ffff;
    let target_be = decode_nbits_target_be(max_nbits);

    // Public input: `P2(DOMAIN_SPV_ANCHOR, max_nbits, SPV_N_HEADERS || anchor_prev)`
    let anc_hdr = [DOMAIN_SPV_ANCHOR, max_nbits, SPV_N_HEADERS as u32, 0, 0, 0, 0, 0];
    let pub_in = p2_pair(&anc_hdr, &anchor_prev).to_vec();

    let mut wit = Vec::with_capacity(9 + 20 * SPV_N_HEADERS);
    wit.extend_from_slice(&anchor_prev);
    wit.push(max_nbits);

    let mut prev_hash = anchor_prev;
    let base_ntime: u32 = 1_778_803_200; // 2026-05-15 00:00:00 UTC (BCH-2026 May Upgrade!)

    for h in 0..SPV_N_HEADERS {
        let mut hdr = [0u32; 20];
        // Version = 0x2000_0000 in wire LE order -> packed big-endian u32 is `0x0000_0020`
        hdr[0] = (0x2000_0000u32).swap_bytes();
        hdr[1..9].copy_from_slice(&prev_hash);
        let merkle_tag = format!("BCH-SPV-MERKLE-ROOT-HDR-{}", h);
        let merkle_be = bytes32_to_be_u32s(&sha256(merkle_tag.as_bytes()));
        hdr[9..17].copy_from_slice(&merkle_be);
        let ntime = base_ntime + (h as u32) * 600;
        hdr[17] = ntime.swap_bytes();
        hdr[18] = max_nbits.swap_bytes();

        // Real PoW nonce grind (`double_sha256(hdr) <= target(max_nbits)`)
        let mut nonce = 0u32;
        let mined_hash = loop {
            hdr[19] = nonce.swap_bytes();
            let h_wire = double_sha256_header80(&hdr);
            let pow_be = hash_wire_to_pow_be(&h_wire);
            if u256_be_le(&pow_be, &target_be) {
                break h_wire;
            }
            nonce = nonce.checked_add(1).expect("SPV PoW nonce overflow");
        };
        wit.extend_from_slice(&hdr);
        prev_hash = mined_hash;
    }

    // Expected public output: `P2(P2(DOMAIN_SPV_BIND || tip_hash) || ctx)`
    let bind_hdr = [DOMAIN_SPV_BIND, SPV_N_HEADERS as u32, max_nbits, 0, 0, 0, 0, 0];
    let tip_tag = p2_pair(&bind_hdr, &prev_hash);
    let expected_out = p2_pair(&tip_tag, &ctx_words);

    (pub_in, wit, expected_out)
}

/// Read a binary witness file of little-endian `u32` words.
pub fn load_witness_u32_le(path: &std::path::Path) -> Result<Vec<u32>, String> {
    let raw = std::fs::read(path)
        .map_err(|e| format!("failed to read witness {}: {}", path.display(), e))?;
    if raw.len() % 4 != 0 {
        return Err(format!(
            "witness file {} length {} is not a multiple of 4 bytes",
            path.display(),
            raw.len()
        ));
    }
    let mut out = Vec::with_capacity(raw.len() / 4);
    for chunk in raw.chunks_exact(4) {
        out.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
    }
    Ok(out)
}

/// Resolve & load a multi-chunk IVC Rust guest ELF + its witness & public inputs for live `ctx_u64`.
/// Supports optional `--elf <path>` and `--witness <path>` overrides (used by `rust_rollup_bridge`).
/// Returns `(elf, pub_inputs, priv_witness, expected_pub_out_opt, default_k)`.
pub fn load_ivc_guest_with_overrides(
    program: &str,
    ctx_u64: [u64; 4],
    elf_override: Option<&std::path::Path>,
    witness_override: Option<&std::path::Path>,
) -> Result<(ElfImage, Vec<u32>, Vec<u32>, Option<[u32; 8]>, usize), String> {
    let guests_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../guests-rs/build");
    let read_elf = |default_name: &str| -> Result<ElfImage, String> {
        let elf_path = elf_override
            .map(PathBuf::from)
            .unwrap_or_else(|| guests_dir.join(default_name));
        let bytes = std::fs::read(&elf_path)
            .map_err(|e| format!("failed to read {}: {}", elf_path.display(), e))?;
        ElfImage::parse(&bytes)
    };
    match program {
        "rust_rollup_pq_32tx" | "rollup_pq_32tx" => {
            let elf = read_elf("rust_rollup_pq_32tx.elf")?;
            let (pub_in, wit, exp_out) = build_rollup_pq_32tx_io(ctx_u64);
            Ok((elf, pub_in, wit, Some(exp_out), 8))
        }
        "rust_spv_header_chain" | "spv_header_chain" => {
            let elf = read_elf("rust_spv_header_chain.elf")?;
            let (pub_in, wit, exp_out) = build_spv_header_chain_io(ctx_u64);
            Ok((elf, pub_in, wit, Some(exp_out), 16))
        }
        "rust_rollup_bridge" | "rollup_bridge" => {
            let elf = read_elf("rust_rollup_bridge.elf")?;
            let wit_path = witness_override.ok_or_else(|| {
                "rust_rollup_bridge requires --witness <path-to-u32le-bin>".to_string()
            })?;
            let wit = load_witness_u32_le(wit_path)?;
            Ok((elf, vec![0u32; 8], wit, None, 32))
        }
        other => Err(format!(
            "unknown IVC guest '{}': expected 'rust_rollup_pq_32tx', 'rust_spv_header_chain', or 'rust_rollup_bridge'",
            other
        )),
    }
}

/// Resolve & load a multi-chunk IVC Rust guest ELF + its witness & public inputs for live `ctx_u64`.
/// Returns `(elf, pub_inputs, priv_witness, expected_pub_out, default_k)`.
pub fn load_ivc_guest(
    program: &str,
    ctx_u64: [u64; 4],
) -> Result<(ElfImage, Vec<u32>, Vec<u32>, [u32; 8], usize), String> {
    let (elf, pub_in, wit, exp_opt, default_k) =
        load_ivc_guest_with_overrides(program, ctx_u64, None, None)?;
    let exp_out = exp_opt.ok_or_else(|| format!("guest '{}' has no fixed expected output", program))?;
    Ok((elf, pub_in, wit, exp_out, default_k))
}
