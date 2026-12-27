#![allow(dead_code)]
//! Goldilocks base field F_p (p = 2^64 - 2^32 + 1) and cubic binomial extension F_{p^3} = F_p[X]/(X^3 - 7).

pub const P: u64 = 0xFFFF_FFFF_0000_0001; // 2^64 - 2^32 + 1
pub const EPSILON: u64 = 0xFFFF_FFFF;     // 2^32 - 1 = 2^64 mod p
pub const W: u64 = 7;                     // cubic non-residue (X^3 - 7 is irreducible mod p)
pub const INV_2: u64 = 0x7FFF_FFFF_8000_0001; // (P + 1) / 2
pub const PRIMITIVE_ROOT_32: u64 = 0x1856_29dc_da58_878c; // 7^((p-1)/2^32) mod p

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct F(pub u64);

impl F {
    pub const ZERO: F = F(0);
    pub const ONE: F = F(1);

    #[inline(always)]
    pub const fn new(v: u64) -> F {
        if v >= P { F(v - P) } else { F(v) }
    }

    #[inline(always)]
    pub fn from_u128(x: u128) -> F {
        F((x % (P as u128)) as u64)
    }

    #[inline(always)]
    pub fn add(self, rhs: F) -> F {
        let (sum, carry) = self.0.overflowing_add(rhs.0);
        let (mut res, c2) = sum.overflowing_add(if carry { EPSILON } else { 0 });
        if c2 {
            res = res.wrapping_add(EPSILON);
        }
        if res >= P {
            res -= P;
        }
        F(res)
    }

    #[inline(always)]
    pub fn sub(self, rhs: F) -> F {
        if self.0 >= rhs.0 {
            F(self.0 - rhs.0)
        } else {
            F(self.0.wrapping_sub(rhs.0).wrapping_sub(EPSILON))
        }
    }

    #[inline(always)]
    pub fn neg(self) -> F {
        if self.0 == 0 { F::ZERO } else { F(P - self.0) }
    }

    #[inline(always)]
    pub fn mul(self, rhs: F) -> F {
        // Fast Goldilocks reduction: x = x_lo + 2^64 * x_hi = x_lo + (2^32 - 1) * x_hi
        // Write x_hi = x_hi_hi * 2^32 + x_hi_lo (x_hi_lo < 2^32, x_hi_hi < 2^32)
        // x ≡ x_lo - x_hi_hi + (x_hi_lo << 32) - x_hi_lo (mod p)
        let prod = (self.0 as u128) * (rhs.0 as u128);
        let x_lo = prod as u64;
        let x_hi = (prod >> 64) as u64;
        let x_hi_hi = x_hi >> 32;
        let x_hi_lo = x_hi & EPSILON;

        let (mut t0, borrow) = x_lo.overflowing_sub(x_hi_hi);
        if borrow {
            t0 = t0.wrapping_sub(EPSILON);
        }
        let t1 = x_hi_lo * EPSILON;
        let (mut res, carry) = t0.overflowing_add(t1);
        if carry {
            res = res.wrapping_add(EPSILON);
        }
        if res >= P {
            res -= P;
        }
        F(res)
    }

    #[inline(always)]
    pub fn square(self) -> F {
        self.mul(self)
    }

    pub fn pow(self, mut exp: u64) -> F {
        let mut base = self;
        let mut acc = F::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    pub fn inv(self) -> F {
        assert!(self.0 != 0, "division by zero in Goldilocks");
        self.pow(P - 2)
    }

    pub fn two_adic_generator(log_n: usize) -> F {
        assert!(log_n <= 32);
        let mut g = F(PRIMITIVE_ROOT_32);
        for _ in log_n..32 {
            g = g.square();
        }
        g
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline(always)]
    pub fn from_le_bytes_checked(b: &[u8]) -> Option<F> {
        let v = u64::from_le_bytes(b[0..8].try_into().ok()?);
        if v < P { Some(F(v)) } else { None }
    }
}

/// Cubic extension F_{p^3} = F_p[X] / (X^3 - 7).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct EF(pub [F; 3]);

impl EF {
    pub const ZERO: EF = EF([F::ZERO, F::ZERO, F::ZERO]);
    pub const ONE: EF = EF([F::ONE, F::ZERO, F::ZERO]);
    pub const U: EF = EF([F::ZERO, F::ONE, F::ZERO]);
    pub const U2: EF = EF([F::ZERO, F::ZERO, F::ONE]);

    #[inline(always)]
    pub const fn from_base(x: F) -> EF {
        EF([x, F::ZERO, F::ZERO])
    }

    #[inline(always)]
    pub fn add(self, rhs: EF) -> EF {
        EF([
            self.0[0].add(rhs.0[0]),
            self.0[1].add(rhs.0[1]),
            self.0[2].add(rhs.0[2]),
        ])
    }

    #[inline(always)]
    pub fn sub(self, rhs: EF) -> EF {
        EF([
            self.0[0].sub(rhs.0[0]),
            self.0[1].sub(rhs.0[1]),
            self.0[2].sub(rhs.0[2]),
        ])
    }

    #[inline(always)]
    pub fn neg(self) -> EF {
        EF([self.0[0].neg(), self.0[1].neg(), self.0[2].neg()])
    }

    #[inline(always)]
    pub fn scale(self, s: F) -> EF {
        EF([self.0[0].mul(s), self.0[1].mul(s), self.0[2].mul(s)])
    }

    #[inline(always)]
    pub fn add_base(self, b: F) -> EF {
        EF([self.0[0].add(b), self.0[1], self.0[2]])
    }

    #[inline(always)]
    pub fn mul(self, rhs: EF) -> EF {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let w = F(W);
        // c0 = a0*b0 + 7*(a1*b2 + a2*b1)
        let c0 = a0.mul(b0).add(w.mul(a1.mul(b2).add(a2.mul(b1))));
        // c1 = a0*b1 + a1*b0 + 7*a2*b2
        let c1 = a0.mul(b1).add(a1.mul(b0)).add(w.mul(a2.mul(b2)));
        // c2 = a0*b2 + a1*b1 + a2*b0
        let c2 = a0.mul(b2).add(a1.mul(b1)).add(a2.mul(b0));
        EF([c0, c1, c2])
    }

    #[inline(always)]
    pub fn square(self) -> EF {
        self.mul(self)
    }

    pub fn inv(self) -> EF {
        let [a0, a1, a2] = self.0;
        let w = F(W);
        let d0 = a0.square().sub(w.mul(a1.mul(a2)));
        let d1 = w.mul(a2.square()).sub(a0.mul(a1));
        let d2 = a1.square().sub(a0.mul(a2));
        // norm = a0*d0 + 7*(a1*d2 + a2*d1)
        let norm = a0.mul(d0).add(w.mul(a1.mul(d2).add(a2.mul(d1))));
        let inv_n = norm.inv();
        EF([d0.mul(inv_n), d1.mul(inv_n), d2.mul(inv_n)])
    }

    pub fn to_le_bytes(self) -> [u8; 24] {
        let mut out = [0u8; 24];
        out[0..8].copy_from_slice(&self.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.0[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.0[2].to_le_bytes());
        out
    }

    pub fn from_le_bytes_checked(b: &[u8]) -> Option<EF> {
        if b.len() < 24 { return None; }
        Some(EF([
            F::from_le_bytes_checked(&b[0..8])?,
            F::from_le_bytes_checked(&b[8..16])?,
            F::from_le_bytes_checked(&b[16..24])?,
        ]))
    }
}

pub fn self_test() {
    // Check Goldilocks arithmetic against u128
    let vals = [0u64, 1, 2, 7, EPSILON, P - 1, P - 2, 0x1234_5678_9abc_def0, 0xFFFF_FFFF_0000_0000];
    for &a in &vals {
        for &b in &vals {
            let fa = F(a);
            let fb = F(b);
            assert_eq!(fa.add(fb).0 as u128, ((a as u128) + (b as u128)) % (P as u128));
            assert_eq!(fa.sub(fb).0 as u128, ((a as u128) + (P as u128) - (b as u128)) % (P as u128));
            assert_eq!(fa.mul(fb).0 as u128, ((a as u128) * (b as u128)) % (P as u128));
        }
    }
    assert_eq!(F(2).mul(F(INV_2)), F::ONE);
    let w32 = F::two_adic_generator(32);
    assert_eq!(w32.0, PRIMITIVE_ROOT_32);
    assert_eq!(w32.pow(1u64 << 31), F(P - 1));
    assert_eq!(w32.pow(1u64 << 32), F::ONE);

    // Check EF mul & inv
    let x = EF([F(12345678901234567), F(9876543210987654), F(5555555555555555)]);
    let y = EF([F(P - 3), F(42), F(P - 777)]);
    assert_eq!(x.mul(x.inv()), EF::ONE);
    assert_eq!(x.mul(y).mul(y.inv()), x);
}
