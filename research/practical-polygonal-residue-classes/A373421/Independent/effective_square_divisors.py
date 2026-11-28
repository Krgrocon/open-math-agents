"""Verify the explicit ramified extension of the ordinary pentagonal classification."""

from fractions import Fraction
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path


BASE = Path(__file__).resolve().parents[1]
PRIMES = [p for p in range(5, 337) if all(p % d for d in range(2, isqrt(p)+1))]


def old_condition(split):
    return (5 in split or 7 in split or
            11 in split and bool(split & {13, 17, 19, 23}) or
            13 in split and bool(split & {17, 19}))


def density(ramified):
    small = PRIMES[:7]
    assert small == [5, 7, 11, 13, 17, 19, 23]
    complement = Fraction()
    for mask in product([False, True], repeat=len(small)):
        if old_condition({p for p, yes in zip(small, mask) if yes}):
            continue
        weight = Fraction(1)
        for p, yes in zip(small, mask):
            square = Fraction(p-1, 2*p)
            weight *= square if yes else 1-square-Fraction(ramified, p*p)
        complement += weight
    return 1-complement*prod(1-Fraction(ramified, p*p) for p in PRIMES[7:])


def check_first_periods():
    # F(k) mod 4 picks two consecutive circular classes after the 81p substitution.
    for n in range(162):
        roots = [k for k in range(324) if (3*k*k-k-2*n) % 324 == 0]
        assert len(roots) == 2 and (roots[0]-roots[1]) % 162 == 81
        for p in PRIMES:
            cuts = sorted(k+324*((pow(6,-1,p)-k)*pow(324,-1,p) % p) for k in roots)
            assert max(cuts[1]-cuts[0], 324*p+cuts[0]-cuts[1]) == 243*p
            assert cuts[0] < 243*p


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    data = json.loads((BASE/'Finite/result-A373421.json').read_bytes())
    assert data['limit'] == 10**10 and data['exception_count'] == len(data['exceptions']) == 13
    assert all(p <= 364 and 3*(243*p)**2 < 2*data['limit'] for p in PRIMES)
    check_first_periods()
    ramified = [n for n in data['exceptions'] if any((24*n+1) % (p*p) == 0 for p in PRIMES)]
    union = [n for n in data['exceptions'] if n in ramified or old_condition(
        {p for p in PRIMES[:7] if pow(24*n+1, (p-1)//2, p) == 1})]
    assert ramified == [15,22] and union == [10,15,22,27,103,114,244,494]
    assert density(0) == 1-Fraction(5092056,37182145)
    print(json.dumps(dict(primes=len(PRIMES), largest=PRIMES[-1], ramified_exceptions=ramified,
        union_exceptions=union, union_density=str(density(1)), decimal=float(density(1))),indent=2))


if __name__ == '__main__':
    main()
