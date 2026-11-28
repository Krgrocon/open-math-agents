"""Exact interval certificates for one ordinary pentagonal plus one practical number."""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json


HERE = Path(__file__).resolve().parent
T = 10**10
MAX_PRIME = 199
PRIMES = [p for p in range(5, MAX_PRIME + 1)
          if all(p % d for d in range(2, isqrt(p) + 1))]


def signed(x, modulus):
    x %= modulus
    return min(x, modulus - x)


def first_gap(bounds, end):
    right = T - 1
    for left, high in sorted(bounds):
        if left > right + 1:
            break
        right = max(right, high)
        if right >= end:
            return None
    return right + 1


def smooth(max_s, max_a=None):
    for a in range(1, min(max_s.bit_length(), max_a or max_s.bit_length()) + 1):
        s, b = 2**a, 0
        while s <= max_s:
            yield a, b, s, (2**(a+1)-1) * ((3**(b+1)-1)//2)
            s *= 3
            b += 1


def original_scan():
    result = {}
    for p in PRIMES:
        last = isqrt((4*T-1)//6) // ((p+1)//2)
        rows = [(s, pow(6*s, -1, p), p*s*((p+1)*sigma+1))
                for _, _, s, sigma in smooth(last) if s >= p]
        bad = {}
        for r in range(1, p//2+1):
            intervals = [(6*s*s*(p-signed(r*inv, p))**2+1, high)
                         for s, inv, high in rows]
            gap = first_gap(intervals, 4*T)
            if gap is not None:
                bad[r] = gap
        unseen = set(range(1, p//2+1))
        closed = []
        while unseen:
            r = min(unseen)
            orbit = []
            while r in unseen:
                unseen.remove(r)
                orbit.append(r)
                r = signed(2*r, p)
            if all(r not in bad for r in orbit):
                closed.append(orbit)
        result[p] = {
            "successful_roots": sorted(set(range(1, p//2+1)) - bad.keys()),
            "closed_orbits": closed,
            "one_failure": next(iter(bad.items()), None),
        }
    return result


@lru_cache(maxsize=None)
def rows(p, exponent, max_a):
    q = p**exponent
    sigma_q = sum(p**j for j in range(exponent+1))
    # At most four roots modulo 2M. Their largest gap is at least M/2.
    max_m = isqrt(8*(9*T+1)//3) + 1
    choices = []
    for a, b, s, sigma in smooth(max_m//q, max_a):
        if exponent and s < p:
            continue
        m = s*q
        high = m*(sigma*sigma_q+1)
        if high < T:
            continue
        odd = 3**b*q
        dyadic = 2**(a+1)
        choices.append((2*m, high, odd, dyadic-1, pow(3*odd, -1, dyadic),
                        2*s, pow(6*s, -1, q) if q > 1 else 0))
    return choices


def root_rows(p, e, max_a, r):
    data = []
    for exponent in range(e+1):
        q = p**exponent
        for period, high, odd, mask, odd_inv, twice_s, inv in rows(p, exponent, max_a):
            prime_gap = twice_s * ((r*inv) % q)
            data.append((period, high, odd, mask, odd_inv, prime_gap))
    return data


def interval_union(data, v):
    intervals = []
    for period, high, odd, mask, odd_inv, prime_gap in data:
        dyadic_gap = odd * ((v*odd_inv) & mask)
        x, y, z = sorted((dyadic_gap, prime_gap, (dyadic_gap+prime_gap) % period))
        gap = max(x, y-x, z-y, period-z)
        low = (3*gap*gap+1)//2+1
        if low <= min(high, 9*T):
            intervals.append((low, high))
    return intervals


def exam(p, e, max_a, first_only=True):
    q = p**e
    fails = []
    for r in range(1, q//2+1):
        if gcd(r, q) != 1:
            continue
        data = root_rows(p, e, max_a, r)
        for v in range(1, 2**max_a, 2):
            gap = first_gap(interval_union(data, v), 9*T)
            if gap is not None:
                fails.append([r, v, gap])
                if first_only:
                    return fails
    return fails


@lru_cache(maxsize=None)
def pair_scales(primes):
    q = prod(primes)
    minimum_gap = (q+2**len(primes)-1)//2**len(primes)
    maximum_s = isqrt((4*T-1)//6)//minimum_gap
    scales = []
    for _, _, s, sigma in smooth(maximum_s):
        if any(p > s*prod(primes[:i]) for i, p in enumerate(primes)):
            continue
        high = s*q*(sigma*prod(p+1 for p in primes)+1)
        if high >= T:
            shifts = [q//p * pow(6*s*(q//p), -1, p) for p in primes]
            scales.append((s, high, shifts))
    return scales


def pair_intervals(primes, roots):
    q = prod(primes)
    answers = []
    for s, high, shifts in pair_scales(primes):
        offsets = [0]
        for shift, root in zip(shifts, roots):
            offsets += [(x+shift*root) % q for x in offsets]
        offsets.sort()
        cyclic = offsets[1:] + [offsets[0]+q]
        gap = max(y-x for x, y in zip(offsets, cyclic))
        low = 6*s*s*gap*gap+1
        if low <= min(high, 4*T):
            answers.append((low, high))
    return answers


@lru_cache(maxsize=None)
def single_intervals(p, r):
    return pair_intervals((p,), (r,))


def complete_pair(p, q):
    for r, s in product(range(1, p//2+1), range(1, q//2+1)):
        ranges = single_intervals(p, r) + single_intervals(q, s) + pair_intervals((p,q), (r,s))
        if first_gap(ranges, 4*T) is not None:
            return False
    return True


def survivor_fraction(singles, edges):
    vertices = set(singles) | {p for edge in edges for p in edge}
    adjacent = {p: set() for p in vertices}
    for p, q in edges:
        adjacent[p].add(q)
        adjacent[q].add(p)

    @lru_cache(maxsize=None)
    def count(remaining):
        if not remaining:
            return 1
        p = max(remaining, key=lambda v: len(adjacent[v] & remaining))
        others = remaining - {p}
        near = others & adjacent[p]
        return ((p+1)//2 * count(others) + (p-1)//2 * prod((q+1)//2 for q in near)
                * count(others-near))

    good = count(frozenset(vertices-set(singles))) * prod((p+1)//2 for p in singles)
    return Fraction(good, prod(vertices))


def audit_finite():
    data = (HERE/"finite-through-ten-billion.json").read_bytes()
    if sha256(data).hexdigest() != "f1d16341fa046603a832bd6fb81bebf16bfc29e43d6b463d4d95d2e1ed3ffb7d":
        raise RuntimeError("The finite certificate differs from the independent ten-billion replay")
    finite = json.loads(data)
    if finite["limit"] != T or finite["oeis"] != "A373421":
        raise RuntimeError("Wrong finite range")
    return finite["exceptions"]


def square(n, p):
    return pow(24*n+1, (p-1)//2, p) == 1


def report():
    single_patterns = [(5, 1, 9), (7, 2, 12)]
    singles = [p for p,_,_ in single_patterns]
    for p,e,a in single_patterns:
        if exam(p,e,a):
            raise RuntimeError(f"Incomplete dyadic-root cover for {p}")
    edges = [(p,q) for p,q in combinations([p for p in PRIMES if p not in singles], 2)
             if complete_pair(p,q)]
    finite = audit_finite()
    remaining = survivor_fraction(singles, edges)
    original = original_scan()
    return {
        "finite_cutoff": T, "prime_scan_limit": MAX_PRIME,
        "original_single_rows": original,
        "effective_single_primes": [{"prime": p, "power": e, "max_a": a,
                                      "root_signatures": (p-1)*p**(e-1)//2 * 2**(a-1),
                                      "exact_exceptions": [n for n in finite if square(n,p)]}
                                     for p,e,a in single_patterns],
        "effective_pairs_beyond_singles": edges,
        "exact_exceptions_on_union": [n for n in finite if any(square(n,p) for p in singles)
                                      or any(square(n,p) and square(n,q) for p,q in edges)],
        "residue_density_outside_union": str(remaining),
        "residue_density_outside_union_decimal": float(remaining),
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--try", dest="trial", nargs=3, type=int, metavar=("PRIME", "EXP", "MAX_A"))
    args = ap.parse_args()
    if args.trial is not None:
        print(exam(*args.trial))
    else:
        print(json.dumps(report(), indent=2))
