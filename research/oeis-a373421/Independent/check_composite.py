"""Check Euler coefficients with elementary root counts and test composite certificates."""

from collections import Counter
from math import gcd, isqrt
from check_mod_eight import fmpz, pent, practical


def trial_factor(n):
    return [(int(p), int(e)) for p, e in fmpz(n).factor()]


def divisors(n):
    d = [1]
    for p, e in trial_factor(n):
        d = [a*p**j for a in d for j in range(e+1)]
    return d


def mobius(n):
    f = trial_factor(n)
    return 0 if any(e > 1 for p, e in f) else (-1)**len(f)


def euler_check():
    terms = 0
    for d in (73, 97, 145, 217):
        for m in range(1, 550):
            if gcd(6, m) != 1:
                continue
            roots = sum(1 for j in range(m) if (j*j-d) % m == 0)
            conv = 0
            for ell in range(1, isqrt(m)+1):
                if m % (ell*ell) == 0:
                    conv += mobius(ell) * sum(int(fmpz(d).jacobi(b)) for b in divisors(m//(ell*ell)))
            assert conv == roots, (m, d, roots, conv)
            terms += 1
    return terms


def composite_check():
    counts = Counter()
    tested = 0
    for xroot in (2500, 5000, 7500, 15500, 26500):
        x = xroot**4
        B = 1
        while B < xroot:
            B *= 3
        for r in range(5, xroot//4):
            if not (13*x < 512*B**2*r**2 and 192*B**2*r**2 < 5*x):
                continue
            if gcd(6, r) != 1 or fmpz(r).is_prime() or r % 8 not in (1, 3):
                continue
            for j in range(8):
                if B*r % 8 != (1 if j % 2 == 0 else 3):
                    continue
                for v in (0, 1, trial_factor(r)[0][0]):
                    n = x + (j-x) % 8
                    n += 8 * (((v*v-1)*pow(24, -1, r)-n)*pow(8, -1, r) % r)
                    assert 64*n <= 65*x and (24*n+1-v*v) % r == 0
                    bx = next(z for z in range(B) if (pent(z)-n) % B == 0)
                    rx = (v+1)*pow(6, -1, r) % r
                    k0 = bx+B*((rx-bx)*pow(B, -1, r) % r)
                    k = min(k0+t*B*r for t in range(8) if (pent(k0+t*B*r)-n) % 4 == 0)
                    rem = n-pent(k)
                    assert k <= 5*B*r and rem > 0 and rem % (4*B*r) == 0
                    assert practical(rem)
                    counts[j] += 1
                    tested += 1
    assert len(counts) == 8 and tested > 0
    return [counts[i] for i in range(8)]


if __name__ == "__main__":
    print("Exact Euler coefficient comparisons:", euler_check())
    print("Composite certificates by n mod 8:", composite_check())
