use std::env;
use std::fs;
use std::path::Path;

fn parse_hex_env(name: &str, default_hex: &str, expected_len: usize) -> Vec<u8> {
    println!("cargo:rerun-if-env-changed={name}");
    let raw = env::var(name).unwrap_or_else(|_| default_hex.to_string());
    let s = raw.trim().strip_prefix("0x").unwrap_or(raw.trim());
    assert_eq!(
        s.len(),
        expected_len * 2,
        "{name} must be {expected_len} bytes ({} hex chars), got {}",
        expected_len * 2,
        s.len()
    );
    (0..expected_len)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("valid hex"))
        .collect()
}

fn fmt_bytes(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!("0x{b:02x}"));
    }
    s.push(']');
    s
}

fn fmt_u32_le_words(bytes: &[u8]) -> String {
    assert_eq!(bytes.len() % 4, 0);
    let mut s = String::from("[");
    for (i, chunk) in bytes.chunks_exact(4).enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        s.push_str(&format!("0x{w:08x}"));
    }
    s.push(']');
    s
}

fn main() {
    let manifest_dir = env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search={manifest_dir}");
    println!("cargo:rerun-if-changed=linker.ld");
    println!("cargo:rerun-if-changed=linker_chunk.ld");

    // Stage 4 Rollup Bridge compile-time deployment pins (Step 3 of Acyclic Genesis DAG):
    // ONLY vaultCat (32 B), ticketGateHash (32 B -> P2SH32 0xaa20||hash||0x87), and sequencerExitPkh (20 B).
    let vault_cat = parse_hex_env("BRIDGE_VAULT_CAT_HEX", &"a1".repeat(32), 32);
    let ticket_gate_hash = parse_hex_env("BRIDGE_TICKET_GATE_HASH_HEX", &"cc".repeat(32), 32);
    let seq_pkh = parse_hex_env("BRIDGE_SEQ_EXIT_PKH_HEX", &"11".repeat(20), 20);

    // Pre-pack constant byte prefixes into .rodata (saves hundreds of bytes of RV32IM .text!).
    let mut ticket_prefix = Vec::with_capacity(45);
    ticket_prefix.extend_from_slice(b"bch-rollup-v2");
    ticket_prefix.extend_from_slice(&vault_cat);

    // OUT 1 suffix: amt(8)=0 || lockLen(4)=35 || 0xaa 0x20 || ticketGateHash(32) || 0x87 = 47 B
    let mut out1_suffix = Vec::with_capacity(47);
    out1_suffix.extend_from_slice(&[0u8; 8]);
    out1_suffix.extend_from_slice(&35u32.to_le_bytes());
    out1_suffix.extend_from_slice(&[0xaa, 0x20]);
    out1_suffix.extend_from_slice(&ticket_gate_hash);
    out1_suffix.push(0x87);

    // Pack ALL constant slices into ONE single .rodata BLOB so LLVM loads its base pointer ONCE:
    //   [0..45]    TICKET_PREFIX = b"bch-rollup-v2" || vaultCat(32)
    //   [45..92]   OUT1_SUFFIX   = 0u64 || 35u32_le || 0xaa20 || ticketGateHash(32) || 0x87
    //   [92..110]  MID           = [0x02, 0×11, 25, 0, 0, 0, 32, 0]
    //   [110..116] P2PKH + 33    = [0x76, 0xa9, 0x14, 0x88, 0xac, 33]
    let mut blob = Vec::with_capacity(116);
    blob.extend_from_slice(&ticket_prefix);
    blob.extend_from_slice(&out1_suffix);
    blob.extend_from_slice(&[0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 32, 0]);
    blob.extend_from_slice(&[0x76, 0xa9, 0x14, 0x88, 0xac, 33]);
    assert_eq!(blob.len(), 116);

    let out_dir = env::var("OUT_DIR").unwrap();
    let code = format!(
        "pub const PIN_BLOB: [u8; 116] = {};\npub const PINNED_SEQ_EXIT_PKH: [u32; 5] = {};\n",
        fmt_bytes(&blob),
        fmt_u32_le_words(&seq_pkh),
    );
    fs::write(Path::new(&out_dir).join("bridge_pins.rs"), code).unwrap();
}
