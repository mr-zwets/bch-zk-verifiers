#!/usr/bin/env python3
"""Verify algebraic properties of 31-bit fields (KoalaBear, BabyBear, M31) vs Goldilocks."""
import math

FIELDS = {
    'goldilocks': 2**64 - 2**32 + 1,
    'koalabear':  2**31 - 2**24 + 1,
    'babybear':   2**31 - 2**27 + 1,
    'm31':        2**31 - 1,
}

def two_adicity(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k

def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_mod(a, m, p):
    a = list(a)
    dm = len(m) - 1
    inv_lead = pow(m[-1], p - 2, p)
    while len(a) - 1 >= dm:
        if a[-1] != 0:
            coef = (a[-1] * inv_lead) % p
            shift = len(a) - 1 - dm
            for i in range(dm + 1):
                a[shift + i] = (a[shift + i] - coef * m[i]) % p
        a.pop()
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def poly_powmod(base, exp, modp, p):
    res = [1]
    b = poly_mod(base, modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), modp, p)
        b = poly_mod(poly_mul(b, b, p), modp, p)
        exp >>= 1
    return res

def poly_gcd(a, b, p):
    while b and b != [0]:
        a, b = b, poly_mod(a, b, p)
    return a

def is_irreducible(f, p):
    """Rabin's irreducibility test for monic polynomial f over F_p."""
    d = len(f) - 1
    # Check x^(p^d) == x mod f
    xp = poly_powmod([0, 1], p**d, f, p)
    if xp != [0, 1]:
        return False
    # Prime divisors of d
    divs = []
    n = d
    for q in range(2, d + 1):
        if n % q == 0:
            divs.append(q)
            while n % q == 0:
                n //= q
    for q in divs:
        xpk = poly_powmod([0, 1], p**(d // q), f, p)
        # xpk - x
        diff = list(xpk)
        if len(diff) < 2:
            diff += [0] * (2 - len(diff))
        diff[1] = (diff[1] - 1) % p
        while len(diff) > 1 and diff[-1] == 0:
            diff.pop()
        g = poly_gcd(f, diff, p)
        if len(g) > 1:
            return False
    return True

def is_binomial_irred(deg, w, p):
    """Check if X^deg - w is irreducible over F_p."""
    f = [(-w) % p] + [0] * (deg - 1) + [1]
    return is_irreducible(f, p)

print("=== Field Basic Properties ===")
for name, p in FIELDS.items():
    t_mul = two_adicity(p - 1)
    t_circ = two_adicity(p + 1)
    print(f"{name:12s}: p={p} ({math.log2(p):.4f} bits) | 2-adicity(p-1)={t_mul} | 2-adicity(p+1)={t_circ} | (p-1)%3={(p-1)%3} | (p-1)%5={(p-1)%5} | (p-1)%6={(p-1)%6}")

print("\n=== Smallest Irreducible Binomials X^D - w ===")
for name, p in FIELDS.items():
    for D in (2, 3, 4, 5, 6):
        found = None
        for w in range(2, 50):
            if is_binomial_irred(D, w, p):
                found = w
                break
        if found is None:
            for w in [p - 1, p - 2, p - 3, p - 5, p - 7]:
                if is_binomial_irred(D, w, p):
                    found = w - p
                    break
        print(f"  {name:10s}^D={D} ({D*math.log2(p):6.2f} bits): X^{D} - ({found})")

print("\n=== Smallest Irreducible Trinomial for M31^5 ===")
p = FIELDS['m31']
for a in [1, -1, 2, -2]:
    for c in range(1, 20):
        for sgn in [1, -1]:
            f = [(sgn * c) % p, a % p, 0, 0, 0, 1]
            if is_irreducible(f, p):
                print(f"  M31^5 irreducible: X^5 + ({a})*X + ({sgn*c})")
                break
        else:
            continue
        break

print("\n=== Check if 2 is a 2^k-th root of unity (LSHIFTNUM twiddles) ===")
for name, p in FIELDS.items():
    # Compute multiplicative order of 2 mod p (at least check if 2^(2^k) == -1 for small k)
    for exp in [1, 2, 4, 8, 16, 32, 64, 96, 128]:
        if pow(2, exp, p) == p - 1:
            print(f"  {name}: 2^{exp} == -1 mod p (order of 2 = {2*exp})")
            break
    else:
        # find order of 2 for 31-bit primes
        if p < 2**32:
            # factor p-1
            n = p - 1
            facs = set()
            d = 2
            tmp = n
            while d * d <= tmp:
                while tmp % d == 0:
                    facs.add(d)
                    tmp //= d
                d += 1
            if tmp > 1:
                facs.add(tmp)
            ord2 = n
            for q in facs:
                while ord2 % q == 0 and pow(2, ord2 // q, p) == 1:
                    ord2 //= q
            print(f"  {name}: ord(2) = {ord2} (NOT a small power-of-2; 2-adic roots are NOT ±2^s!)")
