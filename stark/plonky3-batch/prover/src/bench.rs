//! Benchmark interface (BENCH.md): the commands a grading harness calls.
//!
//!   tree    --tree T --out F [--notes]       the benchmark tree T<T>: seed, ROOT, self-check
//!   vk      --set SET --out F                verifying-key data of M1 under SET (no proof is made)
//!   stmt    --tree T --note I --outputs FILE|- --zk-seed K --set SET --out F
//!           [--index N] [--profile N] [--seed-hex HEX] [--rev GIT] [--full-out F] [--vk-out F]
//!                                            prove "note I of tree T, bound to these outputs" and
//!                                            write a stark-vector-v1 file
//!   version                                  crate, Plonky3 pin, digest of the sources in this binary
//!
//! `stmt` writes nothing that depends on the run (no timings), so the same inputs give the same file.
//! Exit codes: 0 done; 2 bad arguments or outputs; 1 or a panic (101) an internal failure.

use p3_batch_stark::ProverData;
use serde_json::{Map, Value, json};

use crate::airs::case;
use crate::cfg::*;
use crate::tree::{NOTES, TREE_DOMAIN, ctx_lanes, dec, sha256, tree};
use crate::{PLONKY3_REV, SETUP_SEED, arg, dag, hex, run_case, shape, unhex, wire, write_vector};

pub const VECTOR_SCHEMA: &str = "stark-vector-v1";
pub const VK_SCHEMA: &str = "stark-vk-v1";
pub const TREE_SCHEMA: &str = "stark-tree-v1";
pub const STATEMENT: &str = "private-spend/M1";
/// JSON numbers must survive a JavaScript reader.
const MAX_SAFE: u64 = (1 << 53) - 1;

/// Every file that decides what this binary computes, in the order `version` hashes them.
const SOURCES: &[(&str, &[u8])] = &[
    ("Cargo.lock", include_bytes!("../Cargo.lock")),
    ("Cargo.toml", include_bytes!("../Cargo.toml")),
    ("src/airs.rs", include_bytes!("airs.rs")),
    ("src/bench.rs", include_bytes!("bench.rs")),
    ("src/cfg.rs", include_bytes!("cfg.rs")),
    ("src/dag.rs", include_bytes!("dag.rs")),
    ("src/defect.rs", include_bytes!("defect.rs")),
    ("src/main.rs", include_bytes!("main.rs")),
    ("src/s2.rs", include_bytes!("s2.rs")),
    ("src/shape.rs", include_bytes!("shape.rs")),
    ("src/stmt.rs", include_bytes!("stmt.rs")),
    ("src/tree.rs", include_bytes!("tree.rs")),
    ("src/wire.rs", include_bytes!("wire.rs")),
];

/// SHA-256 of the text `sha256sum Cargo.lock Cargo.toml src/*.rs` prints in the crate folder
/// (one line per file: "<hex>  <name>\n", names in the order of SOURCES = sorted).
pub fn src_sha256() -> String {
    let mut listing = String::new();
    for (name, bytes) in SOURCES {
        listing += &format!("{}  {}\n", hex(&sha256(&[bytes])), name);
    }
    hex(&sha256(&[listing.as_bytes()]))
}

fn prover_json(rev: Option<String>) -> Value {
    let mut m = Map::new();
    m.insert("crate".into(), json!(env!("CARGO_PKG_NAME")));
    m.insert("version".into(), json!(env!("CARGO_PKG_VERSION")));
    m.insert("plonky3".into(), json!(PLONKY3_REV));
    m.insert("srcSha256".into(), json!(src_sha256()));
    if let Some(r) = rev {
        m.insert("rev".into(), json!(r));
    }
    Value::Object(m)
}

pub fn cmd_version() {
    let mut v = prover_json(None);
    v["files"] = json!(SOURCES.iter().map(|(n, _)| *n).collect::<Vec<_>>());
    println!("{}", serde_json::to_string_pretty(&v).unwrap());
}

fn fail(msg: impl AsRef<str>) -> ! {
    eprintln!("error: {}", msg.as_ref());
    std::process::exit(2);
}

fn num_arg(args: &[String], k: &str) -> Option<u64> {
    arg(args, k).map(|s| {
        let n: u64 = s.parse().unwrap_or_else(|_| fail(format!("{k}: a decimal integer is expected")));
        if n > MAX_SAFE {
            fail(format!("{k}: must be at most 2^53 - 1"));
        }
        n
    })
}

// ---------------------------------------------------------------------------------------- tree

pub fn cmd_tree(args: &[String]) {
    let id = num_arg(args, "--tree").unwrap_or(0) as u32;
    let out = arg(args, "--out").unwrap_or_else(|| fail("--out"));
    let t = tree(id);
    let root = t.root();
    // self-check: the native relation on every note's witness gives that note's NF and the one ROOT
    let mut same_root = true;
    for i in 0..NOTES {
        let (nf, r) = crate::stmt::native(&t.witness(i));
        same_root &= r == root && nf == t.notes[i].nf;
    }
    let distinct = |mut v: Vec<Vec<String>>| {
        v.sort();
        v.dedup();
        v.len() == NOTES
    };
    let nf_distinct = distinct(t.notes.iter().map(|n| dec(&n.nf)).collect());
    let pos_distinct = distinct(t.notes.iter().map(|n| vec![format!("{:010}", n.leaf_index)]).collect());
    let ok = same_root && nf_distinct && pos_distinct;
    let mut v = json!({
        "schema": TREE_SCHEMA,
        "statement": STATEMENT,
        "tree": id,
        "domain": TREE_DOMAIN,
        "seedHex": hex(&t.seed),
        "depth": crate::stmt::DEPTH,
        "noteCount": NOTES,
        "emptyLeaf": dec(&t.empty[0]),
        "root": dec(&root),
        "selfCheck": {"notes": NOTES, "everyNoteGivesRoot": same_root, "nullifiersDistinct": nf_distinct,
            "leafIndicesDistinct": pos_distinct},
    });
    if args.iter().any(|a| a == "--notes") {
        v["notes"] = json!(t.notes.iter().enumerate().map(|(i, n)| json!({"note": i, "leafIndex": n.leaf_index,
            "nf": dec(&n.nf), "leaf": dec(&n.leaf)})).collect::<Vec<_>>());
    }
    write_vector(&out, &v);
    eprintln!("tree T{id}: seed {} root {:?} notes {NOTES}: every note gives ROOT {same_root}, nullifiers distinct \
        {nf_distinct}, leaf indices distinct {pos_distinct} -> {}", hex(&t.seed), dec(&root), if ok { "OK" } else { "FAIL" });
    if !ok {
        std::process::exit(1);
    }
}

// ------------------------------------------------------------------------------------------ vk

/// Verifying-key data of M1 under `set`, from the AIR and the set alone.
fn vk_value(set: &Params) -> Value {
    let c = case("m1@T0@0", 0); // AIR and height only; the verifying key does not depend on the tree
    let zk = set.zk as usize;
    let degs: Vec<usize> = c.log_heights.iter().map(|l| l + zk).collect();
    with_cfg!(set, 1, SETUP_SEED, |config, setup_cfg| {
        let _ = &config;
        let pd = ProverData::from_airs_and_degrees(&setup_cfg, &c.airs, &degs).expect("setup");
        let pre_order = pd.common.preprocessed.as_ref().map(|g| g.matrix_to_instance.clone());
        let sh = shape::derive(set, &c.airs, &c.log_heights, &pd.common.lookups, pre_order.as_deref());
        let dags: Vec<Value> = c.airs.iter().enumerate().map(|(i, a)| dag::export(a, &pd.common.lookups[i])).collect();
        let pc = pd.common.preprocessed.as_ref().map(|g| serde_json::to_value(&g.commitment).unwrap()).unwrap_or(Value::Null);
        json!({
            "schema": VK_SCHEMA,
            "statement": STATEMENT,
            "set": set.name,
            "format": wire::FORMAT,
            "params": set,
            "shape": sh,
            "dag": dags,
            "preprocessedCommitment": pc,
            "prover": prover_json(None),
        })
    })
}

pub fn cmd_vk(args: &[String]) {
    let set = get_set(&arg(args, "--set").unwrap_or_else(|| fail("--set")));
    write_vector(&arg(args, "--out").unwrap_or_else(|| fail("--out")), &vk_value(&set));
}

// ----------------------------------------------------------------------------------------- stmt

fn hex_field(v: &Value, what: &str) -> Result<Vec<u8>, String> {
    let s = v.as_str().ok_or(format!("{what}: a hex string is expected"))?;
    if s.len() % 2 != 0 || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("{what}: not hex"));
    }
    Ok(unhex(s))
}
fn dec_field(v: &Value, what: &str) -> Result<u64, String> {
    let s = v.as_str().ok_or(format!("{what}: a decimal string is expected"))?;
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
        return Err(format!("{what}: not a canonical decimal"));
    }
    s.parse().map_err(|_| format!("{what}: does not fit 64 bits"))
}
fn only_keys(o: &Map<String, Value>, allowed: &[&str], what: &str) -> Result<(), String> {
    match o.keys().find(|k| !allowed.contains(&k.as_str())) {
        Some(k) => Err(format!("{what}: unknown field {k}")),
        None => Ok(()),
    }
}

/// The outputs of the verdict transaction: (serialization of FORMAT.md "CTX serialization", the
/// outputs again in normal form). Each output is
///   {"lockingBytecode": hex, "valueSatoshis": decimal string,
///    "token"?: {"category": 64 hex, "amount"?: decimal string, "capability"?: "none"|"mutable"|"minting",
///               "commitment"?: hex}}
/// `category` is in the byte order of block explorers (libauth's `token.category`); the VM pushes the
/// reverse. A token has an NFT exactly when `capability` is present.
pub fn outputs_ser(v: &Value) -> Result<(Vec<u8>, Value), String> {
    let list = v.as_array().ok_or("outputs: an array is expected")?;
    if list.is_empty() {
        return Err("outputs: at least one output is needed".into());
    }
    let mut ser = (list.len() as u32).to_le_bytes().to_vec();
    let mut norm = Vec::new();
    for (i, o) in list.iter().enumerate() {
        let w = format!("outputs[{i}]");
        let o = o.as_object().ok_or(format!("{w}: an object is expected"))?;
        only_keys(o, &["lockingBytecode", "valueSatoshis", "token"], &w)?;
        let lb = hex_field(o.get("lockingBytecode").unwrap_or(&Value::Null), &format!("{w}.lockingBytecode"))?;
        let value = dec_field(o.get("valueSatoshis").unwrap_or(&Value::Null), &format!("{w}.valueSatoshis"))?;
        let mut n = Map::new();
        n.insert("lockingBytecode".into(), json!(hex(&lb)));
        n.insert("valueSatoshis".into(), json!(value.to_string()));
        let (mut cat, mut com, mut amount) = (Vec::new(), Vec::new(), 0u64);
        if let Some(t) = o.get("token").filter(|t| !t.is_null()) {
            let w = format!("{w}.token");
            let t = t.as_object().ok_or(format!("{w}: an object is expected"))?;
            only_keys(t, &["category", "amount", "capability", "commitment"], &w)?;
            let category = hex_field(t.get("category").unwrap_or(&Value::Null), &format!("{w}.category"))?;
            if category.len() != 32 {
                return Err(format!("{w}.category: 32 bytes are expected"));
            }
            if let Some(a) = t.get("amount") {
                amount = dec_field(a, &format!("{w}.amount"))?;
            }
            if amount > i64::MAX as u64 {
                return Err(format!("{w}.amount: above the maximum token amount"));
            }
            let mut tn = Map::new();
            tn.insert("category".into(), json!(hex(&category)));
            tn.insert("amount".into(), json!(amount.to_string()));
            cat = category.iter().rev().copied().collect();
            match t.get("capability") {
                None => {
                    if t.contains_key("commitment") {
                        return Err(format!("{w}.commitment: needs capability (\"none\" for a plain NFT)"));
                    }
                    if amount == 0 {
                        return Err(format!("{w}: a token needs an NFT or a nonzero amount"));
                    }
                }
                Some(c) => {
                    match c.as_str() {
                        Some("none") => {}
                        Some("mutable") => cat.push(1),
                        Some("minting") => cat.push(2),
                        _ => return Err(format!("{w}.capability: none, mutable or minting")),
                    }
                    if let Some(c) = t.get("commitment") {
                        com = hex_field(c, &format!("{w}.commitment"))?;
                    }
                    if com.len() > u16::MAX as usize {
                        return Err(format!("{w}.commitment: too long"));
                    }
                    tn.insert("capability".into(), c.clone());
                    tn.insert("commitment".into(), json!(hex(&com)));
                }
            }
            n.insert("token".into(), Value::Object(tn));
        }
        ser.extend_from_slice(&value.to_le_bytes());
        ser.push(cat.len() as u8);
        ser.extend_from_slice(&cat);
        ser.extend_from_slice(&(com.len() as u16).to_le_bytes());
        ser.extend_from_slice(&com);
        ser.extend_from_slice(&amount.to_le_bytes());
        ser.extend_from_slice(&(lb.len() as u32).to_le_bytes());
        ser.extend_from_slice(&lb);
        norm.push(Value::Object(n));
    }
    Ok((ser, Value::Array(norm)))
}

/// The prover's section map with one unit per section. A sibling list (u16 count, then digests) is
/// split into `<name>.count` and `<name>`.
///   lane 8 B (base element), ext 24 B (3 lanes), digest 32 B, pow 8 B (a base element), count 2 B.
fn sections_with_units(sections: &Value) -> Value {
    let mut out = Vec::new();
    for s in sections.as_array().unwrap() {
        let (name, at, len) = (s["name"].as_str().unwrap(), s["at"].as_u64().unwrap(), s["len"].as_u64().unwrap());
        let mut push = |name: String, at: u64, len: u64, unit: &str, size: u64| {
            assert!(len % size == 0, "section {name}: length {len} is not a multiple of its unit");
            out.push(json!({"name": name, "at": at, "len": len, "unit": unit}));
        };
        if name.ends_with(".siblings") {
            push(format!("{name}.count"), at, 2, "count", 2);
            push(name.into(), at + 2, len - 2, "digest", 32);
        } else if name.starts_with("root.") || name == "fri.roots" {
            push(name.into(), at, len, "digest", 32);
        } else if name.starts_with("pow.") {
            push(name.into(), at, len, "pow", 8);
        } else if name.ends_with(".rows") || name.ends_with(".salts") {
            push(name.into(), at, len, "lane", 8);
        } else if name.starts_with("terminal[") || name.starts_with("ood[") || name == "random_values" || name == "final_poly"
            || name.ends_with(".values")
        {
            push(name.into(), at, len, "ext", 24);
        } else {
            panic!("section {name}: no unit is defined");
        }
    }
    Value::Array(out)
}

/// What `stmt` and `defects` read from the command line: the statement and where to write.
pub struct StmtIn {
    pub tree_id: u64,
    pub note: u64,
    pub zk_seed: u64,
    pub set: Params,
    pub out: String,
    /// the outputs in normal form, and SHA-256 of their CTX serialization
    pub outputs: Value,
    pub ctx: [u8; 32],
    pub seed_hex: Option<String>,
}

pub fn stmt_input(args: &[String]) -> StmtIn {
    let need = |k: &str| arg(args, k).unwrap_or_else(|| fail(format!("{k} is required")));
    let tree_id = num_arg(args, "--tree").unwrap_or(0);
    let note = num_arg(args, "--note").unwrap_or_else(|| fail("--note is required"));
    let zk_seed = num_arg(args, "--zk-seed").unwrap_or_else(|| fail("--zk-seed is required"));
    let set = get_set(&need("--set"));
    let out = need("--out");
    if tree_id > u32::MAX as u64 || note >= NOTES as u64 {
        fail(format!("--tree must fit 32 bits and --note must be below {NOTES}"));
    }
    if !set.zk {
        fail("the statement requires a zero-knowledge set");
    }
    let src = need("--outputs");
    let text = if src == "-" {
        std::io::read_to_string(std::io::stdin()).unwrap_or_else(|e| fail(format!("stdin: {e}")))
    } else {
        std::fs::read_to_string(&src).unwrap_or_else(|e| fail(format!("{src}: {e}")))
    };
    let parsed: Value = serde_json::from_str(&text).unwrap_or_else(|e| fail(format!("--outputs: {e}")));
    let (ser, outputs) = outputs_ser(&parsed).unwrap_or_else(|e| fail(e));
    let ctx = sha256(&[&ser]);
    let seed_hex = arg(args, "--seed-hex").map(|s| {
        let b = hex_field(&json!(s), "--seed-hex").unwrap_or_else(|e| fail(e));
        if b.len() != 32 {
            fail("--seed-hex: 32 bytes are expected");
        }
        hex(&b)
    });
    StmtIn { tree_id, note, zk_seed, set, out, outputs, ctx, seed_hex }
}

/// The public values of "note `note` of tree `tree_id`, bound to outputs with this CTX hash":
/// ROOT[4], NF[4], CTX[4], as decimal strings.
pub fn statement_pvs(tree_id: u64, note: u64, ctx: &[u8; 32]) -> Vec<String> {
    let t = tree(tree_id as u32);
    let mut pv = dec(&t.root());
    pv.extend(dec(&t.notes[note as usize].nf));
    pv.extend(dec(&ctx_lanes(ctx)));
    pv
}

/// The fields every statement file starts with (`stark-vector-v1`, `stark-defects-v1`).
pub fn statement_fields(schema: &str, a: &StmtIn, args: &[String], pv: &[String]) -> Map<String, Value> {
    let mut g = Map::new();
    g.insert("tree".into(), json!(a.tree_id));
    g.insert("note".into(), json!(a.note));
    g.insert("zkSeed".into(), json!(a.zk_seed));
    if let Some(p) = num_arg(args, "--profile") {
        g.insert("profile".into(), json!(p));
    }
    if let Some(s) = &a.seed_hex {
        g.insert("seedHex".into(), json!(s));
    }
    let mut m = Map::new();
    m.insert("schema".into(), json!(schema));
    m.insert("statement".into(), json!(STATEMENT));
    m.insert("set".into(), json!(a.set.name));
    if let Some(i) = num_arg(args, "--index") {
        m.insert("index".into(), json!(i));
    }
    m.insert("format".into(), json!(wire::FORMAT));
    m.insert("prover".into(), prover_json(arg(args, "--rev")));
    m.insert("gen".into(), Value::Object(g));
    m.insert("publicValues".into(), json!(pv));
    m.insert("outputs".into(), a.outputs.clone());
    m.insert("ctx".into(), json!(hex(&a.ctx)));
    m
}

pub fn cmd_stmt(args: &[String]) {
    let a = stmt_input(args);
    let (tree_id, note, zk_seed, set, out, ctx) = (a.tree_id, a.note, a.zk_seed, a.set.clone(), a.out.clone(), a.ctx);

    let case_name = format!("m1@T{tree_id}@{note}@{}", hex(&ctx));
    let o = run_case(&case_name, &set, "0", zk_seed, false);
    if !o.ok {
        eprintln!("error: the proof failed its self-check");
        std::process::exit(1);
    }
    let v = &o.vector;
    // the statement the proof is for: ROOT of the tree, the note's nullifier, CTX of the outputs
    let pv = statement_pvs(tree_id, note, &ctx);
    assert_eq!(v["public_values"], json!([pv]), "public values of the proof");
    // the verifying-key data of this proof is the set's, as `vk` writes it
    let vk = vk_value(&set);
    assert!(vk["shape"] == v["shape"] && vk["dag"] == v["dag"] && vk["preprocessedCommitment"] == v["preprocessed_commitment"]);

    let proof = unhex(v["proof_hex"].as_str().unwrap());
    let mut m = statement_fields(VECTOR_SCHEMA, &a, args, &pv);
    m.insert("proofHex".into(), v["proof_hex"].clone());
    m.insert("proofSha256".into(), json!(hex(&sha256(&[&proof]))));
    m.insert("sections".into(), sections_with_units(&v["sections"]));
    write_vector(&out, &Value::Object(m));
    if let Some(f) = arg(args, "--full-out") {
        write_vector(&f, v);
    }
    if let Some(f) = arg(args, "--vk-out") {
        write_vector(&f, &vk);
    }
}
