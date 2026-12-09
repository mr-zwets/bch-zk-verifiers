//! Defective proofs of true statements (BENCH.md, "Defective proofs"): rejection vectors.
//!
//!   defects --tree T --note I --outputs FILE|- --zk-seed K --set SET --out F
//!           [--index N] [--profile N] [--seed-hex HEX] [--rev GIT]
//!
//! A blind edit of a valid proof changes the Fiat-Shamir challenges, so a verifier rejects it even
//! when it skips an algebraic check. The proofs made here are the other kind: the prover deviates in
//! exactly one place and plays the rest of the protocol honestly, so the transcript is consistent and
//! exactly one check of a verifier fails.
//!
//! Every one of them is a proof of a TRUE statement: the public values are those of the note and the
//! outputs, as in `stmt`. Nothing here proves, or tries to prove, a false statement. Every one is
//! REJECTED by Plonky3's `verify_batch`; the command refuses to write a file otherwise. A verifier
//! that accepts one of them lacks the check named in `rejectedBy`.
//!
//!   witness#k   one cell of the trace is changed after the witness was generated (the public values
//!               are not). The quotient is then not a polynomial identity: the constraint check at
//!               zeta fails. Low-degree test, openings and PoW are honest.
//!   pow-batch   the witness of one grinding site is replaced by one that does not meet the
//!   pow-commit  difficulty; the transcript goes on from that witness, as a verifier replays it.
//!   pow-query   Only that PoW check fails. A site with 0 bits has no case.
//!   fold        the prover folds the first commit round with beta + 1 where the transcript gives
//!               beta. What it commits next (the final polynomial, or the codeword of the second
//!               round) is then not the fold of the committed codeword: the comparison of the folded
//!               value fails, for every query.
//!   deep        the prover batches the openings with alpha + 1 where the transcript gives alpha. The
//!               committed codeword is then not the reduced opening: a verifier that computes the
//!               reduced opening itself gets a row that is not under the commit-phase Merkle root.
//!
//! How the deviation is made. The Fiat-Shamir challenger of every config is `DevChallenger`, a wrapper
//! around Plonky3's challenger that delegates every call. Only between `begin` and `end` (around
//! `prove_batch` of this module) does it count the prover's grinding calls and base-field samples, and
//! deviate at the one index it was given. Outside of that, and in every other command, it is the
//! inner challenger: `stmt` writes the same bytes as before this module existed.
//!
//! The honest run comes first and gives the counts; it is also the proof `stmt` writes for the same
//! arguments (`honestProofSha256`).

use std::sync::Mutex;

use p3_batch_stark::{BatchProof, ProverData, StarkInstance, prove_batch, verify_batch};
use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, FieldChallenger, GrindingChallenger, HashChallenger, SerializingChallenger64,
};
use p3_air::BaseAir;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use serde_json::{Value, json};

use crate::airs::{TestAir, case};
use crate::bench::{statement_fields, statement_pvs, stmt_input};
use crate::cfg::*;
use crate::tree::sha256;
use crate::wire::{decode, encode};
use crate::{SETUP_SEED, dag, hex, shape, write_vector};

pub const DEFECTS_SCHEMA: &str = "stark-defects-v1";
/// Trace cells changed, one proof each.
const WITNESS_CASES: usize = 3;

pub type InnerChallenger = SerializingChallenger64<Val, HashChallenger<u8, TapSha256, 32>>;

/// The one place where the prover leaves the protocol. Both `None`: an honest run that is counted.
#[derive(Clone, Copy, Debug, Default)]
pub struct Deviation {
    /// index, among the grinding calls with a positive difficulty, of the call whose witness is
    /// replaced by one that does not meet the difficulty
    pub weak_grind: Option<usize>,
    /// index of the base-field sample that the prover reads as (sample + 1)
    pub wrong_sample: Option<usize>,
}

struct State {
    on: bool,
    dev: Deviation,
    grinds: usize,
    samples: usize,
}
static STATE: Mutex<State> =
    Mutex::new(State { on: false, dev: Deviation { weak_grind: None, wrong_sample: None }, grinds: 0, samples: 0 });

fn begin(dev: Deviation) {
    *STATE.lock().unwrap() = State { on: true, dev, grinds: 0, samples: 0 };
}
/// (grinding calls, base-field samples) since `begin`.
fn end() -> (usize, usize) {
    let mut s = STATE.lock().unwrap();
    s.on = false;
    (s.grinds, s.samples)
}

/// Plonky3's challenger, with the two hooks above. A transparent wrapper unless a run was begun.
#[derive(Clone, Debug)]
pub struct DevChallenger(pub InnerChallenger);

impl<T> CanObserve<T> for DevChallenger
where
    InnerChallenger: CanObserve<T>,
{
    fn observe(&mut self, value: T) {
        self.0.observe(value);
    }
    fn observe_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        self.0.observe_slice(values);
    }
}

impl CanSample<Val> for DevChallenger {
    fn sample(&mut self) -> Val {
        let v = <InnerChallenger as CanSample<Val>>::sample(&mut self.0);
        let mut s = STATE.lock().unwrap();
        if !s.on {
            return v;
        }
        let i = s.samples;
        s.samples += 1;
        if s.dev.wrong_sample == Some(i) { v + Val::ONE } else { v }
    }
}

/// An extension element is its base coefficients sampled in order, as in the inner challenger.
impl CanSample<EF> for DevChallenger {
    fn sample(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| <Self as CanSample<Val>>::sample(self))
    }
}

impl CanSampleBits<usize> for DevChallenger {
    fn sample_bits(&mut self, bits: usize) -> usize {
        self.0.sample_bits(bits)
    }
}

impl FieldChallenger<Val> for DevChallenger {}

impl GrindingChallenger for DevChallenger {
    type Witness = Val;

    fn grind(&mut self, bits: usize) -> Val {
        // a site with 0 bits may still call here; it has no witness and is not counted
        let weak = {
            let mut s = STATE.lock().unwrap();
            if !s.on || bits == 0 {
                false
            } else {
                let i = s.grinds;
                s.grinds += 1;
                s.dev.weak_grind == Some(i)
            }
        };
        if !weak {
            return self.0.grind(bits);
        }
        // the honest witness, found on a copy; then the next field element that does NOT meet the
        // difficulty. The transcript absorbs it exactly as a verifier replays it (check_witness).
        let honest = self.0.clone().grind(bits);
        let mut w = honest + Val::ONE;
        while self.0.clone().check_witness(bits, w) {
            w += Val::ONE;
        }
        let met = self.0.check_witness(bits, w);
        assert!(!met);
        w
    }

    fn check_witness(&mut self, bits: usize, witness: Val) -> bool {
        self.0.check_witness(bits, witness)
    }
}

// --------------------------------------------------------------------------------------------

struct Proved {
    bytes: Vec<u8>,
    /// Plonky3's verdict on the decoded bytes: Ok, or the error it returned
    verdict: Result<(), String>,
    grinds: usize,
    samples: usize,
    rounds: usize,
    sections: Vec<crate::wire::Section>,
}

/// Base constraints of the AIR that are nonzero on rows `row - 1` and `row` of `trace`.
fn violated(air: &TestAir, d: &Value, trace: &p3_matrix::dense::RowMajorMatrix<Val>, pvs: &[Val], row: usize) -> usize {
    let n = trace.height();
    let periodic = <TestAir as BaseAir<Val>>::periodic_columns(air);
    let mut hits = 0;
    for r in [row - 1, row] {
        let at = |k: usize| trace.row_slice(k % n).unwrap().to_vec();
        let per: Vec<Val> = periodic.iter().map(|col| col[r % col.len()]).collect();
        let sel = (
            if r == 0 { Val::ONE } else { Val::ZERO },
            if r == n - 1 { Val::ONE } else { Val::ZERO },
            if r == n - 1 { Val::ZERO } else { Val::ONE },
        );
        let vals = dag::eval_base_row(d, &at(r), &at(r + 1), &[], &[], &per, pvs, sel);
        hits += vals.into_iter().flatten().filter(|v| *v != Val::ZERO).count();
    }
    hits
}

/// The cell of witness case `k`: a row and a column from a hash of the case, moved on to the next
/// column until the changed cell violates a base constraint (a cell no constraint reads would leave
/// the proof valid).
fn pick_cell(case_name: &str, k: usize) -> (usize, usize, usize) {
    let c = case(case_name, 0);
    let (air, t) = (&c.airs[0], &c.traces[0]);
    assert!(<TestAir as BaseAir<Val>>::preprocessed_width(air) == 0 && c.airs.len() == 1, "one table without preprocessed columns");
    let d = dag::export(air, &Default::default());
    let (n, w) = (t.height(), t.width());
    assert_eq!(violated(air, &d, t, &c.pvs[0], 1), 0, "the honest trace violates a constraint");
    let h = sha256(&[b"verifier.cash stark defect cell v1", case_name.as_bytes(), &[k as u8]]);
    let word = |i: usize| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap()) as usize;
    let row = 1 + word(0) % (n - 2);
    let col0 = word(1) % w;
    for step in 0..w {
        let col = (col0 + step) % w;
        let mut tv = t.values.clone();
        tv[row * w + col] += Val::ONE;
        let tb = p3_matrix::dense::RowMajorMatrix::new(tv, w);
        let hits = violated(air, &d, &tb, &c.pvs[0], row);
        if hits > 0 {
            return (row, col, hits);
        }
    }
    panic!("row {row}: no cell violates a base constraint");
}

fn prove_dev(case_name: &str, set: &Params, seed: u64, dev: Deviation, cell: Option<(usize, usize)>) -> Proved {
    let mut c = case(case_name, 0);
    if let Some((row, col)) = cell {
        let w = c.traces[0].width();
        c.traces[0].values[row * w + col] += Val::ONE;
    }
    let zk = set.zk as usize;
    let degs: Vec<usize> = c.log_heights.iter().map(|l| l + zk).collect();
    let trefs: Vec<&_> = c.traces.iter().collect();
    with_cfg!(set, seed, SETUP_SEED, |config, setup_cfg| {
        let pd = ProverData::from_airs_and_degrees(&setup_cfg, &c.airs, &degs).expect("setup");
        let inst = StarkInstance::new_multiple(&c.airs, &trefs, &c.pvs);
        begin(dev);
        let proof = prove_batch(&config, &inst, &pd).expect("prove_batch");
        let (grinds, samples) = end();
        let pj = serde_json::to_value(&proof).unwrap();
        let pre_order = pd.common.preprocessed.as_ref().map(|g| g.matrix_to_instance.clone());
        let sh = shape::derive(set, &c.airs, &c.log_heights, &pd.common.lookups, pre_order.as_deref());
        let (bytes, _sizes, sections) = encode(&pj, &sh);
        assert!(decode(&bytes, &sh).map(|v| v == pj).unwrap_or(false), "decode(encode(proof)) differs from the proof");
        let verdict = check_bytes!(&config, &c.airs, &pd.common, &bytes, &sh, &c.pvs);
        Proved { bytes, verdict, grinds, samples, rounds: sh.log_arities.len(), sections }
    })
}

pub fn cmd_defects(args: &[String]) {
    let a = stmt_input(args);
    let set = a.set.clone();
    let die = |m: String| -> ! {
        eprintln!("error: {m}");
        std::process::exit(1);
    };
    if set.ood_pow_bits != 0 || set.lookup_pow_bits != 0 {
        die("defects: the grinding sites are counted for sets without OOD and lookup PoW".into());
    }
    let case_name = format!("m1@T{}@{}@{}", a.tree_id, a.note, hex(&a.ctx));
    let pv = statement_pvs(a.tree_id, a.note, &a.ctx);

    // the honest run: the proof `stmt` writes, and the counts that place the deviations
    let honest = prove_dev(&case_name, &set, a.zk_seed, Deviation::default(), None);
    if let Err(e) = &honest.verdict {
        die(format!("the honest proof is rejected: {e}"));
    }
    let r = honest.rounds;
    // grinding calls in protocol order: batch, one per commit round, query; a site with 0 bits makes none
    let mut next = 0;
    let mut site = |bits: usize, calls: usize| {
        let at = (bits > 0).then_some(next);
        if bits > 0 {
            next += calls;
        }
        at
    };
    let (g_batch, g_commit, g_query) = (site(set.batch_pow_bits, 1), site(set.commit_pow_bits, r), site(set.query_pow_bits, 1));
    if next != honest.grinds {
        die(format!("{} grinding calls were expected, the prover made {}", next, honest.grinds));
    }
    // base-field samples: the last 3 per commit round are the folding challenges, the 3 before them
    // the challenge that batches the openings (nothing else is sampled as a field element after it)
    if r == 0 || honest.samples < D * (r + 1) {
        die("the set has no commit round".into());
    }
    let s_beta = honest.samples - D * r;
    let s_alpha = s_beta - D;

    // Where a proof must first differ from the honest one: a section, and for `fri.roots` the commit
    // round whose root it is. Everything before that point is the honest proof, so the deviation is
    // where it was placed. With one commit round the weak commit witness and the wrong fold first show
    // in `pow.commit` and `final_poly`; with more rounds they first show in the root of round 2, which
    // the bytes hold before the commit witnesses.
    let fri_root = |i: usize| ("fri.roots", Some(i));
    let after_round_1 = |one_round: &'static str| if r == 1 { (one_round, None) } else { fri_root(1) };
    // (kind, deviation, cell, what Plonky3 must say, where the proof first differs, the check that fails)
    type First = (&'static str, Option<usize>);
    let mut plan: Vec<(String, Deviation, Option<(usize, usize, usize)>, &[&str], First, &str)> = Vec::new();
    for k in 0..WITNESS_CASES {
        let cell = pick_cell(&case_name, k);
        plan.push((
            format!("witness#{k}"),
            Deviation::default(),
            Some(cell),
            &["OodEvaluationMismatch"],
            ("root.trace", None),
            "the constraint check at zeta",
        ));
    }
    let mut skipped = Vec::new();
    let pow: [(&str, Option<usize>, &'static [&'static str], First, &str); 3] = [
        ("pow-batch", g_batch, &["InvalidPowWitness(Batch)"], ("pow.batch", None), "the PoW check of the batching challenge"),
        ("pow-commit", g_commit, &["InvalidPowWitness(CommitPhase)"], after_round_1("pow.commit"), "the PoW check of the folding challenge"),
        ("pow-query", g_query, &["InvalidPowWitness(Query)"], ("pow.query", None), "the PoW check of the query indices"),
    ];
    for (kind, at, expect, first, what) in pow {
        match at {
            Some(i) => plan.push((kind.into(), Deviation { weak_grind: Some(i), wrong_sample: None }, None, expect, first, what)),
            None => skipped.push(json!({"kind": kind, "reason": "the set has 0 PoW bits at this site"})),
        }
    }
    plan.push((
        "fold".into(),
        Deviation { weak_grind: None, wrong_sample: Some(s_beta) },
        None,
        &["FinalPolyMismatch", "CommitPhaseMmcsError"],
        after_round_1("final_poly"),
        "the comparison of the folded value with the final polynomial (with more than one commit round: with the codeword of the next round)",
    ));
    plan.push((
        "deep".into(),
        Deviation { weak_grind: None, wrong_sample: Some(s_alpha) },
        None,
        // Plonky3 walks the fold chain before the shared Merkle check, so it reports the final
        // polynomial first; a verifier that checks the path first reports the path
        &["FinalPolyMismatch", "CommitPhaseMmcsError"],
        fri_root(0),
        "the reduced opening against the committed codeword (the commit-phase Merkle path, or the fold that starts from it)",
    ));

    let mut defects = Vec::new();
    for (kind, dev, cell, expect, first, what) in plan {
        let p = prove_dev(&case_name, &set, a.zk_seed, dev, cell.map(|(r, c, _)| (r, c)));
        let why = match &p.verdict {
            Ok(()) => die(format!("{kind}: Plonky3 accepts the defective proof; nothing is written")),
            Err(e) => e.clone(),
        };
        if !expect.iter().any(|e| why.contains(e)) {
            die(format!("{kind}: Plonky3 rejects with \"{why}\", expected {expect:?}"));
        }
        // the deviation is where it was placed: everything before it is the honest proof
        let at = p.bytes.iter().zip(&honest.bytes).position(|(x, y)| x != y).unwrap_or(p.bytes.len().min(honest.bytes.len()));
        let sec = honest.sections.iter().find(|s| at >= s.at && at < s.at + s.len);
        let differs = sec.map(|s| s.name.clone()).unwrap_or_default();
        // `fri.roots` holds one root per commit round, all of one size
        let round = sec.filter(|s| s.name == "fri.roots").map(|s| {
            assert!(s.len % r == 0, "fri.roots is not {r} roots of one size");
            (at - s.at) / (s.len / r)
        });
        if differs != first.0 || (first.1.is_some() && round != first.1) {
            die(format!("{kind}: the proof first differs from the honest one in \"{differs}\" (commit round {round:?}), expected {first:?}"));
        }
        if kind == "pow-commit" {
            // whatever differs first, the witness of the first commit round is the one that was replaced
            let w = honest.sections.iter().find(|s| s.name == "pow.commit").expect("pow.commit");
            if p.bytes[w.at..w.at + 8] == honest.bytes[w.at..w.at + 8] {
                die(format!("{kind}: the commit witness of round 1 is the honest one"));
            }
        }
        if p.bytes == honest.bytes || (p.grinds, p.samples, p.rounds) != (honest.grinds, honest.samples, honest.rounds) {
            die(format!("{kind}: the run does not have the shape of the honest one"));
        }
        let mut d = serde_json::Map::new();
        d.insert("kind".into(), json!(kind));
        d.insert("rejectedBy".into(), json!(what));
        d.insert("plonky3".into(), json!(why));
        d.insert("firstDifference".into(), json!(differs));
        if let Some((row, col, hits)) = cell {
            d.insert("cell".into(), json!({"row": row, "column": col, "baseConstraintsViolated": hits}));
        }
        d.insert("proofHex".into(), json!(hex(&p.bytes)));
        d.insert("proofSha256".into(), json!(hex(&sha256(&[&p.bytes]))));
        eprintln!("defect {kind}: {} bytes, Plonky3: {why}", p.bytes.len());
        defects.push(Value::Object(d));
    }

    let mut m = statement_fields(DEFECTS_SCHEMA, &a, args, &pv);
    m.insert("honestProofSha256".into(), json!(hex(&sha256(&[&honest.bytes]))));
    m.insert("defects".into(), Value::Array(defects));
    m.insert("skipped".into(), Value::Array(skipped));
    write_vector(&a.out, &Value::Object(m));
}
