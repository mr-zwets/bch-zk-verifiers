//! Stage 4 Prover-Agnostic BCH-2026 CashTokens Rollup Vault Bridge Guest (`rust_rollup_bridge`).
//!
//! Ultra-compact `#![no_std]` RV32IM guest strictly inside unmodified `bch-reccpu` `RT_PRE_IVC_PROD`:
//! - `<= 1,024` ELF init words (`<= 4,096 B` `.text + .rodata`, `0 B` `.bss`)
//! - `<= 3,968 B` RW RAM (`daBlob` streamed word-by-word via `SYSCALL_READ_WIT`)
//! - `<= 262,080` RV32IM cycles (`K <= 64` chunks)

use core::mem::MaybeUninit;
use crate::abi::HostIo;
use crate::sha256::{compress_schedule, IV};

include!(concat!(env!("OUT_DIR"), "/bridge_pins.rs"));

const DOMAIN_P2_ACCT: u32 = 0x5242_4138; // "RBA8"

// PIN_BLOB offsets (115 B single .rodata table):
//   [0..45]    TICKET_PREFIX
//   [45..92]   OUT1_SUFFIX
//   [92..103]  OUT0_MID  ([0x02, 0×10])
//   [93..96]   3 zeros   (upper 3 bytes of u32_le(id))
//   [93..108]  OUT2_MID  ([0×11, 25, 0, 0, 0])
//   [108..110] OUT1_HDR  ([32, 0])
//   [110..113] P2PKH_PRE ([0x76, 0xa9, 0x14])
//   [113..115] P2PKH_SUF ([0x88, 0xac])

// Compact 2-byte CTX preimage byte-program: [a1, (op << 6) | a2]
//   op 0: wit(base, len) — base = wi + a1 (or w_v1 + (a1 - 128) if a1 >= 128); len = 4+r_vault_len if a2 == 0
//   op 1: blob(a1, a2)
//   op 2: bytes(ticket, 32)
const CTX_PROG: [[u8; 2]; 14] = [
    [0, (0 << 6) | 12],   // n_out(4) || out0_val(8)
    [115, (1 << 6) | 1],  // 33 = has_token | has_nft | cap_minting
    [3, (0 << 6) | 32],   // verifierCat(32)
    [92, (1 << 6) | 11],  // OUT0_MID = 0x02 || 0×10
    [11, (0 << 6) | 0],   // r_vault_len(4) || r_vault(r_vault_len)
    [128, (0 << 6) | 8],  // out1_val(8)
    [108, (1 << 6) | 1],  // 32 = has_token | has_nft | cap_none
    [3, (0 << 6) | 32],   // verifierCat(32)
    [108, (1 << 6) | 2],  // OUT1_HDR = [32, 0]
    [0, (2 << 6) | 0],    // ticket(32)
    [45, (1 << 6) | 47],  // OUT1_SUFFIX(47)
    // --- n_out == 3 only ---
    [130, (0 << 6) | 8],  // out2_val(8)
    [93, (1 << 6) | 15],  // OUT2_MID = 0×11 || 25u32_le
    [132, (0 << 6) | 25], // out2_lock(25)
];

#[inline(always)]
fn u32_as_le_bytes(ptr: *const u32, n_words: usize) -> &'static [u8] {
    #[cfg(target_endian = "big")]
    compile_error!("rollup_bridge requires little-endian target");
    unsafe { core::slice::from_raw_parts(ptr as *const u8, n_words << 2) }
}

struct Sha {
    st: [u32; 8],
    buf: [u8; 64],
    w: [u32; 64],
    len: u32,
}

impl Sha {
    #[inline(never)]
    fn init(&mut self) {
        let mut i = 0usize;
        while i < 8 {
            self.st[i] = IV[i];
            i += 1;
        }
        self.len = 0;
    }

    #[inline(never)]
    fn flush(&mut self) {
        let p = self.buf.as_ptr();
        let mut i = 0usize;
        while i < 16 {
            let b = i << 2;
            self.w[i] = unsafe {
                ((*p.add(b) as u32) << 24)
                    | ((*p.add(b + 1) as u32) << 16)
                    | ((*p.add(b + 2) as u32) << 8)
                    | (*p.add(b + 3) as u32)
            };
            i += 1;
        }
        compress_schedule(&mut self.st, &mut self.w);
    }

    #[inline(never)]
    fn byte(&mut self, b: u8) {
        self.buf[(self.len & 63) as usize] = b;
        self.len = self.len.wrapping_add(1);
        if (self.len & 63) == 0 {
            self.flush();
        }
    }

    #[inline(never)]
    fn bytes(&mut self, s: &[u8]) {
        for &b in s {
            self.byte(b);
        }
    }

    #[inline(never)]
    fn blob(&mut self, off: usize, len: usize) {
        self.bytes(unsafe { core::slice::from_raw_parts(PIN_BLOB.as_ptr().add(off), len) });
    }

    #[inline(never)]
    fn wit<IO: HostIo>(&mut self, io: &mut IO, base: u32, nbytes: u32) {
        let mut i = 0u32;
        let mut cur = 0u32;
        while i < nbytes {
            if (i & 3) == 0 {
                cur = io.read_wit(base + (i >> 2));
            }
            self.byte(cur as u8);
            cur >>= 8;
            i += 1;
        }
    }

    /// Finalize SHA-256 into `out` (32 BE digest bytes stored in 8 LE `u32` words),
    /// then automatically re-initialize `self` for the next hash!
    #[inline(never)]
    fn finish(&mut self, out: &mut [u32; 8]) {
        let bits = self.len << 3;
        self.byte(0x80);
        while (self.len & 63) != 60 {
            self.byte(0);
        }
        let mut x = bits;
        let mut p = 64usize;
        while p > 60 {
            p -= 1;
            unsafe { *self.buf.as_mut_ptr().add(p) = x as u8; }
            x >>= 8;
        }
        self.flush();
        let dst = out.as_mut_ptr() as *mut u8;
        let mut i = 0usize;
        while i < 32 {
            unsafe {
                *dst.add(i) = (self.st[i >> 2] >> ((3 - (i & 3)) << 3)) as u8;
            }
            i += 1;
        }
        self.init();
    }
}

#[inline(never)]
fn rw<IO: HostIo>(io: &mut IO, idx: u32) -> u32 {
    io.read_wit(idx)
}

#[inline(never)]
fn rw_copy<IO: HostIo>(io: &mut IO, base: u32, dst: *mut u32, n: usize) {
    let mut i = 0usize;
    while i < n {
        unsafe {
            *dst.add(i) = io.read_wit(base + i as u32);
        }
        i += 1;
    }
}

#[inline(always)]
fn add_checked(dst: &mut u32, amt: u32) -> bool {
    let v = dst.wrapping_add(amt);
    *dst = v;
    v >= amt
}

#[inline(never)]
fn push_wdr<IO: HostIo>(
    io: &mut IO,
    wdr: &mut [[u32; 7]; 8],
    wdr_cnt: &mut usize,
    pkh_wi: u32,
    amt: u32,
) -> bool {
    let c = *wdr_cnt;
    if c >= 6 {
        return false;
    }
    let slot = &mut wdr[c & 7];
    rw_copy(io, pkh_wi, slot.as_mut_ptr(), 5);
    slot[5] = amt;
    slot[6] = 0;
    *wdr_cnt = c + 1;
    true
}

/// Computes Poseidon2 L2 root IN-PLACE into `buf[0..8]` (using `buf[8..16]` as scratch!).
#[inline(never)]
fn p2_l2_root_in_place<IO: HostIo>(io: &mut IO, accts: &[u32; 64], buf: &mut [u32; 16]) {
    let mut j = 0usize;
    while j < 8 {
        buf[j] = core::hint::black_box(0);
        j += 1;
    }
    buf[15] = DOMAIN_P2_ACCT;
    let mut i = 0usize;
    while i < 8 {
        let mut k = 0usize;
        while k < 7 {
            buf[8 + k] = unsafe { *accts.as_ptr().add((i << 3) + k) };
            k += 1;
        }
        io.poseidon2_compress_in_place(buf);
        i += 1;
    }
}

#[inline(never)]
fn u64_lt<IO: HostIo>(io: &mut IO, idx: u32, min_lo: u32) -> bool {
    io.read_wit(idx + 1) == 0 && io.read_wit(idx) < min_lo
}

/// Complete Stage 4 Rollup Bridge Batch transition + CTX-bound ProofTicket verifier.
///
/// Unified L2 Ops (`n_ops <= 16`):
///   - `to < 8`:  L2 transfer `(from, to, amt, fee)` — 4 witness words
///   - `to == 8`: L2 withdrawal `(from, 8, amt, dest_pkh[5])` — 8 witness words
pub fn run_rollup_bridge_batch<IO: HostIo>(io: &mut IO) -> u32 {
    // 1. Load header (5 words) + 8 accounts (64 words) in ONE contiguous rw_copy!
    let mut raw_u = MaybeUninit::<[u32; 69]>::uninit();
    let raw = unsafe { &mut *raw_u.as_mut_ptr() };
    rw_copy(io, 0, raw.as_mut_ptr(), 69);
    let n_dep = raw[1];
    let n_forc = raw[2];
    let n_ops = raw[3];
    let da_len = raw[4];
    if raw[0] >= 0x7fff_ffff || n_dep > 4 || n_forc > 2 || n_ops > 16 || da_len > 1024 {
        return 1;
    }
    let accts: &mut [u32; 64] = unsafe { &mut *(raw.as_mut_ptr().add(5) as *mut [u32; 64]) };
    let mut wi = 69u32;
    let mut a = 0usize;
    while a < 8 {
        if accts[(a << 3) + 7] != 0 || (a < 5 && accts[1 + a] != PINNED_SEQ_EXIT_PKH[a]) {
            return 1;
        }
        a += 1;
    }

    // Contiguous 4 x 32-byte hash block for single-call ticketDigest hashing:
    //   hashes[0] = old_l2, hashes[1] = new_l2, hashes[2] = exit_root, hashes[3] = da_hash
    let mut hashes_u = MaybeUninit::<[[u32; 8]; 4]>::uninit();
    let hashes = unsafe { &mut *hashes_u.as_mut_ptr() };
    p2_l2_root_in_place(io, accts, unsafe { &mut *(hashes.as_mut_ptr() as *mut [u32; 16]) });

    // 2. Deposits: (acctId, pkh[5], amt_lo, amt_hi==0) — starts at fixed witness word 69
    let mut d = 0u32;
    while d < n_dep {
        let id = rw(io, wi);
        let amt = rw(io, wi + 6);
        let b = ((id & 7) as usize) << 3;
        if id.wrapping_sub(1) >= 7 || rw(io, wi + 7) != 0 || amt < 10_000 || !add_checked(&mut accts[b + 6], amt) {
            return 1;
        }
        let mut nz = 0u32;
        let mut k = 0usize;
        while k < 5 {
            nz |= accts[b + 1 + k];
            k += 1;
        }
        if nz == 0 {
            rw_copy(io, wi + 1, unsafe { accts.as_mut_ptr().add(b + 1) }, 5);
        }
        wi += 8;
        d += 1;
    }

    // 3. Forced Exits (MANDATED TWO-CASE RULE — processed BEFORE L2 ops!)
    let mut wdr_u = MaybeUninit::<[[u32; 7]; 8]>::uninit(); // slots 0..6 used
    let wdr = unsafe { &mut *wdr_u.as_mut_ptr() };
    let mut wdr_cnt = 0usize;
    let w_fex_base = wi;
    let mut f = 0u32;
    while f < n_forc {
        let id = rw(io, wi);
        let nonce = rw(io, wi + 6);
        let bond = rw(io, wi + 7);
        if rw(io, wi + 8) != 0 || bond < 200_000 || !add_checked(&mut accts[6], bond) {
            return 1;
        }
        if id.wrapping_sub(1) < 7 {
            let b = ((id & 7) as usize) << 3;
            let mut diff = accts[b] ^ nonce;
            let mut k = 0usize;
            while k < 5 {
                diff |= accts[b + 1 + k] ^ rw(io, wi + 1 + k as u32);
                k += 1;
            }
            if diff == 0 && accts[b + 6] >= 1_000 {
                if !push_wdr(io, wdr, &mut wdr_cnt, wi + 1, accts[b + 6]) {
                    return 1;
                }
                accts[b + 6] = 0;
                accts[b] = accts[b].wrapping_add(1);
            }
        }
        wi += 9;
        f += 1;
    }

    // 4. Unified L2 Ops: transfer (to < 8: from, to, amt, fee) OR withdrawal (to == 8: from, 8, amt, pkh[5])
    let mut t = 0u32;
    while t < n_ops {
        let from = rw(io, wi);
        let to = rw(io, wi + 1);
        let amt = rw(io, wi + 2);
        let fb = (((from & 7) as usize) << 3) + 6;
        if from >= 8 {
            return 1;
        }
        if to < 8 {
            let fee = rw(io, wi + 3);
            wi += 4;
            let tot = amt.wrapping_add(fee);
            let tb = (((to & 7) as usize) << 3) + 6;
            if from == to || tot < amt || accts[fb] < tot {
                return 1;
            }
            accts[fb] -= tot;
            if !add_checked(&mut accts[tb], amt) || !add_checked(&mut accts[6], fee) {
                return 1;
            }
        } else {
            if to != 8 || amt < 1_000 || accts[fb] < amt || !push_wdr(io, wdr, &mut wdr_cnt, wi + 3, amt) {
                return 1;
            }
            accts[fb] -= amt;
            wi += 8;
        }
        t += 1;
    }

    // 5. Stream daBlob -> daHash (hashes[3]) + new_l2 (hashes[1]) + exitRoot (hashes[2])
    let mut sha_u = MaybeUninit::<Sha>::uninit();
    let sha = unsafe { &mut *sha_u.as_mut_ptr() };
    sha.init();
    sha.wit(io, wi, da_len);
    sha.finish(&mut hashes[3]);
    wi += (da_len + 3) >> 2;

    p2_l2_root_in_place(io, accts, unsafe { &mut *(hashes.as_mut_ptr().add(1) as *mut [u32; 16]) });

    let mut exit_nodes_u = MaybeUninit::<[[u32; 8]; 8]>::uninit(); // 0..4 leaves, 4..6 L1
    let exit_nodes = unsafe { &mut *exit_nodes_u.as_mut_ptr() };
    let mut id = 0usize;
    while id < 8 {
        if (id & 1) == 0 {
            sha.byte(0x00);
        }
        let id_w = id as u32;
        sha.bytes(u32_as_le_bytes(&id_w, 1));
        sha.bytes(u32_as_le_bytes(unsafe { accts.as_ptr().add(id << 3) }, 8));
        if (id & 1) != 0 {
            sha.finish(&mut exit_nodes[id >> 1]);
        }
        id += 1;
    }
    let mut j = 0usize;
    while j < 3 {
        sha.byte(0x01);
        sha.bytes(u32_as_le_bytes(exit_nodes[(j << 1) & 7].as_ptr(), 16));
        let dst = if j < 2 { &mut exit_nodes[(4 + j) & 7] } else { &mut hashes[2] };
        sha.finish(dst);
        j += 1;
    }

    // 6. Single-pass concatenated ticketDigest (sha already auto-initialized by finish!)
    sha.blob(0, 45); // TICKET_PREFIX
    sha.wit(io, 0, 4); // old_batch_id
    sha.bytes(u32_as_le_bytes(hashes.as_ptr() as *const u32, 32));
    sha.byte(n_dep as u8);
    sha.wit(io, 69, n_dep << 5);
    sha.byte(n_forc as u8);
    sha.wit(io, w_fex_base, n_forc * 36);
    sha.byte(wdr_cnt as u8);
    let mut wk = 0usize;
    while wk < wdr_cnt {
        let slot = &wdr[wk & 7];
        sha.blob(110, 3); // P2PKH_PRE
        sha.bytes(u32_as_le_bytes(slot.as_ptr(), 5));
        sha.blob(113, 2); // P2PKH_SUF
        sha.bytes(u32_as_le_bytes(unsafe { slot.as_ptr().add(5) }, 2));
        wk += 1;
    }
    let mut ticket_u = MaybeUninit::<[u32; 8]>::uninit();
    let ticket = unsafe { &mut *ticket_u.as_mut_ptr() };
    sha.finish(ticket);

    // 7. Acyclic CTX Preimage Verification (table-driven, sha auto-initialized by finish!)
    let n_out = rw(io, wi);
    let r_vault_len = rw(io, wi + 11);
    let w_v1 = wi + 12 + ((r_vault_len + 3) >> 2);
    if n_out.wrapping_sub(2) > 1
        || u64_lt(io, wi + 1, 20_000)
        || (r_vault_len != 61 && r_vault_len != 105)
        || u64_lt(io, w_v1, 1_200)
    {
        return 1;
    }

    let end = if n_out == 3 { 14 } else { 11 };
    let mut pc = 0usize;
    while pc < end {
        let ins = unsafe { *CTX_PROG.as_ptr().add(pc) };
        let a1 = ins[0] as u32;
        let op = ins[1] >> 6;
        let a2 = (ins[1] & 63) as u32;
        if op == 0 {
            let base = if a1 >= 128 { w_v1 + (a1 - 128) } else { wi + a1 };
            let len = if a2 == 0 { 4 + r_vault_len } else { a2 };
            sha.wit(io, base, len);
        } else if op == 1 {
            sha.blob(a1 as usize, a2 as usize);
        } else {
            sha.bytes(u32_as_le_bytes(ticket.as_ptr(), 8));
        }
        pc += 1;
    }
    let mut ctx_u = MaybeUninit::<[u32; 8]>::uninit();
    let ctx_w = unsafe { &mut *ctx_u.as_mut_ptr() };
    sha.finish(ctx_w);

    // Verify trunc224(ctx_w) == io.read_ctx(0..8)
    let ctx_b = u32_as_le_bytes(ctx_w.as_ptr(), 8);
    let mut i = 0usize;
    let mut o = 0usize;
    while i < 8 {
        let n = 4 - (i & 1);
        let mut v = 0u32;
        let mut b = 0usize;
        while b < n {
            v |= (unsafe { *ctx_b.as_ptr().add(o + b) } as u32) << (b << 3);
            b += 1;
        }
        if io.read_ctx(i as u32) != v {
            return 1;
        }
        o += n;
        i += 1;
    }

    let mut o = 0usize;
    while o < 8 {
        io.write_out(o as u32, ticket[o]);
        o += 1;
    }
    0
}
