#![allow(dead_code)]
//! Exact M1 private-spend statement, benchmark trees T0/T1, 16x1024 witness trace, and 51-constraint multilinear AIR.

use crate::field::{EF, F, P};
use crate::poseidon2::{apply_me, apply_mi, compress2, me_entry, nullifier, IV_NF, MATRIX_DIAG_8, RC_FINAL, RC_INIT, RC_INT};
use crate::sha256::sha256;

pub const LOG_ROWS: usize = 10;
pub const N_ROWS: usize = 1 << LOG_ROWS; // 1024
pub const N_COLS: usize = 16;            // s0..s7 (0..7), u0..u7 (8..15); z is analytic
pub const TREE_DEPTH: usize = 30;
pub const NUM_NOTES: usize = 1024;
pub const NUM_CONSTRAINTS: usize = 51;   // M1's 53 minus F0, F1 (eliminated by analytic z)

pub const T0_ROOT: [u64; 4] = [
    3641507207672338212,
    14608417632614513423,
    15668533551871998608,
    13199674436785279574,
];

pub const T1_ROOT: [u64; 4] = [
    3864705153946630960,
    5014541645508684053,
    16523995606452703434,
    824584088006278072,
];

#[derive(Clone, Debug)]
pub struct Witness {
    pub nk: [F; 4],
    pub r: [F; 4],
    pub leaf_index: u32,
    pub siblings: [[F; 4]; TREE_DEPTH],
    pub nf: [F; 4],
    pub root: [F; 4],
}

#[derive(Clone, Debug)]
pub struct PublicInputs {
    pub root: [F; 4],
    pub nf: [F; 4],
    pub ctx: [F; 4],
}

impl PublicInputs {
    pub fn to_lanes(&self) -> [F; 12] {
        [
            self.root[0], self.root[1], self.root[2], self.root[3],
            self.nf[0],   self.nf[1],   self.nf[2],   self.nf[3],
            self.ctx[0],  self.ctx[1],  self.ctx[2],  self.ctx[3],
        ]
    }
}

pub fn ctx_lanes_from_hash(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let mut v = 0u64;
        for i in (0..7).rev() {
            v = (v << 8) | (h[7 * k + i] as u64);
        }
        out[k] = F(v);
    }
    out
}

fn lanes_from_sha256(h: &[u8; 32]) -> [F; 4] {
    let mut out = [F::ZERO; 4];
    for k in 0..4 {
        let v = u64::from_le_bytes(h[8*k..8*k+8].try_into().unwrap());
        out[k] = F(v % P);
    }
    out
}

/// Build benchmark tree T_t (t = 0 for T0, t = 1 for T1) per spec/TREE.md and return witness for `note_idx`.
pub fn build_tree_witness(tree_id: u32, note_idx: usize) -> Witness {
    assert!(note_idx < NUM_NOTES);
    let mut seed_in = Vec::from(&b"verifier.cash/stark/private-spend/tree/v1"[..]);
    seed_in.extend_from_slice(&tree_id.to_le_bytes());
    let s_t = sha256(&seed_in);

    // Precompute empty subtree hashes E_0..E_20
    let mut empty = [[F::ZERO; 4]; 21];
    for d in 0..20 {
        empty[d + 1] = compress2(empty[d], empty[d]);
    }

    let mut subtree_roots = [[F::ZERO; 4]; NUM_NOTES];
    let mut target_nk = [F::ZERO; 4];
    let mut target_r = [F::ZERO; 4];
    let mut target_nf = [F::ZERO; 4];
    let mut target_index = 0u32;

    for i in 0..NUM_NOTES {
        let i_bytes = (i as u32).to_le_bytes();
        let mut buf = Vec::with_capacity(39);

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"nk");
        buf.extend_from_slice(&i_bytes);
        let nk = lanes_from_sha256(&sha256(&buf));

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"r");
        buf.extend_from_slice(&i_bytes);
        let r = lanes_from_sha256(&sha256(&buf));

        buf.clear();
        buf.extend_from_slice(&s_t);
        buf.extend_from_slice(b"pos");
        buf.extend_from_slice(&i_bytes);
        let pos_h = sha256(&buf);
        let low = u32::from_le_bytes(pos_h[0..4].try_into().unwrap()) & ((1u32 << 20) - 1);

        let nf = nullifier(nk);
        let mut cur = compress2(nf, r);
        for d in 0..20 {
            let bit = (low >> d) & 1;
            cur = if bit == 0 {
                compress2(cur, empty[d])
            } else {
                compress2(empty[d], cur)
            };
        }
        subtree_roots[i] = cur;

        if i == note_idx {
            target_nk = nk;
            target_r = r;
            target_nf = nf;
            target_index = ((i as u32) << 20) | low;
        }
    }

    // Build top 10 levels over subtree_roots[0..1024]
    let mut siblings = [[F::ZERO; 4]; TREE_DEPTH];
    for d in 0..20 {
        siblings[d] = empty[d];
    }

    let mut layer = subtree_roots.to_vec();
    let mut pos = note_idx;
    for lvl in 0..10 {
        siblings[20 + lvl] = layer[pos ^ 1];
        let mut next = Vec::with_capacity(layer.len() / 2);
        for j in (0..layer.len()).step_by(2) {
            next.push(compress2(layer[j], layer[j + 1]));
        }
        layer = next;
        pos >>= 1;
    }
    let root = layer[0];

    Witness {
        nk: target_nk,
        r: target_r,
        leaf_index: target_index,
        siblings,
        nf: target_nf,
        root,
    }
}

/// Build the exact 16-column x 1024-row M1 witness trace in column-major layout:
/// `trace[col * 1024 + row]` for col in 0..16, row in 0..1024.
pub fn build_trace(w: &Witness) -> Vec<F> {
    let mut trace = vec![F::ZERO; N_COLS * N_ROWS];
    let mut set = |row: usize, col: usize, val: F| {
        trace[col * N_ROWS + row] = val;
    };

    let mut cur_in: [F; 8] = [
        w.nk[0], w.nk[1], w.nk[2], w.nk[3],
        IV_NF[0], IV_NF[1], IV_NF[2], IV_NF[3],
    ];

    for slot in 0..32 {
        let base_row = slot * 32;
        let mut s = cur_in;

        // r = 0 (L)
        for i in 0..8 {
            set(base_row, i, s[i]);
        }
        s = apply_me(s);

        // r = 1..4 (F init)
        for r in 0..4 {
            let row = base_row + 1 + r;
            let mut next_in = [F::ZERO; 8];
            for i in 0..8 {
                set(row, i, s[i]);
                let x = s[i].add(F(RC_INIT[r][i]));
                let x2 = x.square();
                let u = x2.mul(x);
                set(row, 8 + i, u);
                next_in[i] = u.square().mul(x);
            }
            s = apply_me(next_in);
        }

        // r = 5..26 (Pt)
        for r in 0..22 {
            let row = base_row + 5 + r;
            for i in 0..8 {
                set(row, i, s[i]);
            }
            let x0 = s[0].add(F(RC_INT[r]));
            let u0 = x0.square().mul(x0);
            set(row, 8, u0);
            let mut next_in = s;
            next_in[0] = u0.square().mul(x0);
            s = apply_mi(next_in);
        }

        // r = 27..30 (F final)
        for r in 0..4 {
            let row = base_row + 27 + r;
            let mut next_in = [F::ZERO; 8];
            for i in 0..8 {
                set(row, i, s[i]);
                let x = s[i].add(F(RC_FINAL[r][i]));
                let u = x.square().mul(x);
                set(row, 8 + i, u);
                next_in[i] = u.square().mul(x);
            }
            s = apply_me(next_in);
        }

        // r = 31 (C)
        let crow = base_row + 31;
        for i in 0..8 {
            set(crow, i, s[i]);
        }
        if slot == 0 {
            for i in 0..4 {
                set(crow, 8 + i, w.r[i]);
            }
            // bit = 0 -> next input = (s[0..4], r[0..4])
            cur_in = [s[0], s[1], s[2], s[3], w.r[0], w.r[1], w.r[2], w.r[3]];
        } else if slot <= 30 {
            let lvl = slot - 1;
            let sib = w.siblings[lvl];
            let bit = (w.leaf_index >> lvl) & 1;
            for i in 0..4 {
                set(crow, 8 + i, sib[i]);
            }
            set(crow, 8 + 4, F(bit as u64));
            cur_in = if bit == 0 {
                [s[0], s[1], s[2], s[3], sib[0], sib[1], sib[2], sib[3]]
            } else {
                [sib[0], sib[1], sib[2], sib[3], s[0], s[1], s[2], s[3]]
            };
        }
    }

    trace
}

/// Precomputed 11 periodic columns of period 32: rc0..rc7 (0..7), F (8), Pt (9), C (10).
pub fn periodic_table() -> [[F; 32]; 11] {
    let mut tab = [[F::ZERO; 32]; 11];
    for r in 1..=4 {
        for i in 0..8 {
            tab[i][r] = F(RC_INIT[r - 1][i]);
        }
        tab[8][r] = F::ONE;
    }
    for r in 5..=26 {
        tab[0][r] = F(RC_INT[r - 5]);
        tab[9][r] = F::ONE;
    }
    for r in 27..=30 {
        for i in 0..8 {
            tab[i][r] = F(RC_FINAL[r - 27][i]);
        }
        tab[8][r] = F::ONE;
    }
    tab[10][31] = F::ONE;
    tab
}

/// Evaluate eq_5(r[0..5])[0..32] where index j has bit b = (j >> b) & 1.
pub fn eval_eq5(r: &[EF; 5]) -> [EF; 32] {
    let mut out = [EF::ZERO; 32];
    out[0] = EF::ONE;
    for b in 0..5 {
        let rb = r[b];
        let one_m = EF::ONE.sub(rb);
        let half = 1usize << b;
        for i in (0..half).rev() {
            let v = out[i];
            out[i] = v.mul(one_m);
            out[i + half] = v.mul(rb);
        }
    }
    out
}

/// Evaluate all 51 M1 multilinear AIR constraints at point r in F_{p^3}^{10},
/// folded with Horner `acc = acc * alpha + C_k` in exact emission order.
pub fn eval_m1_air_folded(
    r: &[EF; 10],
    s: &[EF; 8],
    u: &[EF; 8],
    s_next: &[EF; 8],
    root: &[F; 4],
    nf: &[F; 4],
    alpha: EF,
) -> EF {
    let r_lo: [EF; 5] = [r[0], r[1], r[2], r[3], r[4]];
    let eq5 = eval_eq5(&r_lo);

    // Analytic periodic selectors
    let l_sel = eq5[0];
    let c_sel = eq5[31];
    let mut f_sel = EF::ZERO;
    for &idx in &[1usize, 2, 3, 4, 27, 28, 29, 30] {
        f_sel = f_sel.add(eq5[idx]);
    }
    let mut pt_sel = EF::ZERO;
    for idx in 5..=26 {
        pt_sel = pt_sel.add(eq5[idx]);
    }

    // Analytic slot selectors (variables x_5..x_9)
    let mut z_sel = EF::ONE;
    let mut last_slot = EF::ONE;
    for i in 5..10 {
        z_sel = z_sel.mul(EF::ONE.sub(r[i]));
        last_slot = last_slot.mul(r[i]);
    }
    let not_last_slot = EF::ONE.sub(last_slot);
    let is_first = l_sel.mul(z_sel);
    let is_last = c_sel.mul(last_slot);
    let c_not_last = c_sel.mul(not_last_slot);
    let c_z = c_sel.mul(z_sel);

    // Periodic round constants rc[0..8] at r[0..5]
    let mut rc = [EF::ZERO; 8];
    for r_idx in 0..4 {
        let w_init = eq5[1 + r_idx];
        let w_fin = eq5[27 + r_idx];
        for i in 0..8 {
            rc[i] = rc[i]
                .add(w_init.scale(F(RC_INIT[r_idx][i])))
                .add(w_fin.scale(F(RC_FINAL[r_idx][i])));
        }
    }
    for r_idx in 0..22 {
        rc[0] = rc[0].add(eq5[5 + r_idx].scale(F(RC_INT[r_idx])));
    }

    let mut acc = EF::ZERO;
    let mut push = |c: EF| {
        acc = acc.mul(alpha).add(c);
    };

    // Precompute x_i = s_i + rc_i and x_i^3, u_i^2 * x_i
    let mut x = [EF::ZERO; 8];
    let mut u2x = [EF::ZERO; 8];
    for i in 0..8 {
        x[i] = s[i].add(rc[i]);
        u2x[i] = u[i].square().mul(x[i]);
    }

    // 1-8: A_i = sigma_i * (u_i - (s_i + rc_i)^3)
    let sigma0 = f_sel.add(pt_sel);
    for i in 0..8 {
        let sig = if i == 0 { sigma0 } else { f_sel };
        let x3 = x[i].square().mul(x[i]);
        push(sig.mul(u[i].sub(x3)));
    }

    // 9-16: B_i = tau_i * u_i
    let tau_mid = pt_sel.add(l_sel);
    let tau_hi = tau_mid.add(c_sel);
    for i in 0..8 {
        let tau = if i == 0 { l_sel } else if i <= 4 { tau_mid } else { tau_hi };
        push(tau.mul(u[i]));
    }

    // 17-24: C_j = (1 - C)*s'_j - [F * ME*(u^2*x) + Pt * MI*(u0^2*x0, s1..s7) + L * ME*s]
    let one_m_c = EF::ONE.sub(c_sel);
    let mut pt_sum = u2x[0];
    for i in 1..8 {
        pt_sum = pt_sum.add(s[i]);
    }
    for j in 0..8 {
        let mut me_f = EF::ZERO;
        let mut me_l = EF::ZERO;
        for i in 0..8 {
            let m = me_entry(j, i);
            me_f = me_f.add(u2x[i].scale(m));
            me_l = me_l.add(s[i].scale(m));
        }
        let pt_lane = if j == 0 { u2x[0] } else { s[j] };
        let mi_j = pt_lane.scale(F(MATRIX_DIAG_8[j])).add(pt_sum);
        let rhs = f_sel.mul(me_f).add(pt_sel.mul(mi_j)).add(l_sel.mul(me_l));
        push(one_m_c.mul(s_next[j]).sub(rhs));
    }

    // 25-32: D_j = c_not_last * (s'_j - w_j)
    for j in 0..8 {
        let wj = if j < 4 {
            s[j].add(u[4].mul(u[j].sub(s[j])))
        } else {
            u[j - 4].add(u[4].mul(s[j - 4].sub(u[j - 4])))
        };
        push(c_not_last.mul(s_next[j].sub(wj)));
    }

    // 33: E = C * u4 * (u4 - 1)
    push(c_sel.mul(u[4]).mul(u[4].sub(EF::ONE)));

    // 34: F2 = C * z * u4
    push(c_z.mul(u[4]));

    // 35-38: G_k = is_first * (s_{4+k} - IV_NF[k])
    for k in 0..4 {
        push(is_first.mul(s[4 + k].sub(EF::from_base(IV_NF[k]))));
    }

    // 39-42: H_j = C * z * (s_j - NF_j)
    for j in 0..4 {
        push(c_z.mul(s[j].sub(EF::from_base(nf[j]))));
    }

    // 43-46: I_j = is_last * (s_j - ROOT_j)
    for j in 0..4 {
        push(is_last.mul(s[j].sub(EF::from_base(root[j]))));
    }

    // 47-51: J_i = is_last * u_i (i = 0..4)
    for i in 0..5 {
        push(is_last.mul(u[i]));
    }

    acc
}

/// Evaluate `next(x, y)` (indicator for y = (x + 1) mod 1024 on {0,1}^10) at x, y in F_{p^3}^10.
pub fn eval_next_mle(x: &[EF; 10], y: &[EF; 10]) -> EF {
    // prefix[k] = prod_{i=0}^{k-1} x_i * (1 - y_i)
    let mut prefix = [EF::ONE; 11];
    for i in 0..10 {
        prefix[i + 1] = prefix[i].mul(x[i]).mul(EF::ONE.sub(y[i]));
    }
    // suffix[k] = prod_{j=k}^{9} (x_j*y_j + (1-x_j)*(1-y_j))
    let mut suffix = [EF::ONE; 11];
    for j in (0..10).rev() {
        let eq1 = x[j].mul(y[j]).add(EF::ONE.sub(x[j]).mul(EF::ONE.sub(y[j])));
        suffix[j] = suffix[j + 1].mul(eq1);
    }
    let mut acc = prefix[10]; // wrap-around term: x = 1023, y = 0
    for k in 0..10 {
        let mid = EF::ONE.sub(x[k]).mul(y[k]);
        acc = acc.add(prefix[k].mul(mid).mul(suffix[k + 1]));
    }
    acc
}

pub fn check_trace_honest(trace: &[F], root: &[F; 4], nf: &[F; 4], alpha: EF) -> bool {
    for row in 0..N_ROWS {
        let next_row = (row + 1) & (N_ROWS - 1);
        let mut r_pt = [EF::ZERO; 10];
        for b in 0..10 {
            if (row >> b) & 1 == 1 {
                r_pt[b] = EF::ONE;
            }
        }
        let mut s = [EF::ZERO; 8];
        let mut u = [EF::ZERO; 8];
        let mut sn = [EF::ZERO; 8];
        for i in 0..8 {
            s[i] = EF::from_base(trace[i * N_ROWS + row]);
            u[i] = EF::from_base(trace[(8 + i) * N_ROWS + row]);
            sn[i] = EF::from_base(trace[i * N_ROWS + next_row]);
        }
        let v = eval_m1_air_folded(&r_pt, &s, &u, &sn, root, nf, alpha);
        if v != EF::ZERO {
            return false;
        }
    }
    true
}

pub fn self_test() {
    let w0 = build_tree_witness(0, 318);
    for i in 0..4 {
        assert_eq!(w0.root[i].0, T0_ROOT[i], "T0 root mismatch at lane {}", i);
    }
    let w1 = build_tree_witness(1, 318);
    for i in 0..4 {
        assert_eq!(w1.root[i].0, T1_ROOT[i], "T1 root mismatch at lane {}", i);
    }

    let mut trace = build_trace(&w0);
    let alpha = EF([F(1234567), F(8901234), F(5678901)]);
    assert!(check_trace_honest(&trace, &w0.root, &w0.nf, alpha), "honest trace failed AIR");

    // Exhaustive single-cell mutation test: all 16,384 cells!
    let mut caught = 0usize;
    for col in 0..N_COLS {
        for row in 0..N_ROWS {
            let idx = col * N_ROWS + row;
            let orig = trace[idx];
            trace[idx] = orig.add(F::ONE);
            // Only row and (row-1) mod 1024 can be affected
            let mut broken = false;
            for &chk_row in &[row, (row + N_ROWS - 1) & (N_ROWS - 1)] {
                let next_row = (chk_row + 1) & (N_ROWS - 1);
                let mut r_pt = [EF::ZERO; 10];
                for b in 0..10 {
                    if (chk_row >> b) & 1 == 1 { r_pt[b] = EF::ONE; }
                }
                let mut s = [EF::ZERO; 8];
                let mut u = [EF::ZERO; 8];
                let mut sn = [EF::ZERO; 8];
                for i in 0..8 {
                    s[i] = EF::from_base(trace[i * N_ROWS + chk_row]);
                    u[i] = EF::from_base(trace[(8 + i) * N_ROWS + chk_row]);
                    sn[i] = EF::from_base(trace[i * N_ROWS + next_row]);
                }
                if eval_m1_air_folded(&r_pt, &s, &u, &sn, &w0.root, &w0.nf, alpha) != EF::ZERO {
                    broken = true;
                    break;
                }
            }
            trace[idx] = orig;
            if broken {
                caught += 1;
            }
        }
    }
    assert_eq!(caught, N_COLS * N_ROWS, "single-cell mutation completeness failed: {}/{}", caught, N_COLS * N_ROWS);
}
