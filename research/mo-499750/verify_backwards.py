"""Check the finite range by descending through constant-quotient blocks.

This independent Python 3 check takes no certificate as input. The standard
library is sufficient. All divisions here are integer divisions.
"""

from functools import cache
from math import isqrt


@cache
def is_odd_prime(n):
    return n >= 3 and n % 2 == 1 and all(n % d for d in range(3, isqrt(n) + 1, 2))


@cache
def next_odd_prime(n):
    p = max(3, n + 1 + n % 2)
    while not is_odd_prime(p):
        p += 2
    return p


def lower_endpoint(hi, p):
    q, r = divmod(hi, p)
    if q + r < p:
        return hi + 1
    lo = hi - (q + r - p)
    if p * p <= hi or q >= p or divmod(lo, p) != (q, p - q):
        raise ArithmeticError((lo, hi, p))
    return lo


def check(upper):
    hi = upper
    blocks = 0
    primes = set()
    while hi >= 193:
        p = next_odd_prime(isqrt(hi))
        best = hi + 1
        chosen = None
        for _ in range(12):
            lo = lower_endpoint(hi, p)
            if lo < best:
                best, chosen = lo, p
            p = next_odd_prime(p)
        while chosen is None and p <= hi:
            lo = lower_endpoint(hi, p)
            if lo <= hi:
                best, chosen = lo, p
            p = next_odd_prime(p)
        if chosen is None:
            raise ArithmeticError(f"No witness at {hi}")
        primes.add(chosen)
        hi = best - 1
        blocks += 1
    exceptions = [
        k for k in range(1, 193)
        if not any(k % p + (k // p) % p >= p for p in range(3, k + 1, 2) if is_odd_prime(p))
    ]
    if max(exceptions) != 78:
        raise ArithmeticError(exceptions)
    print(f"Covered {hi + 1} through {upper} using {blocks} backward blocks and "
          f"{len(primes)} different odd primes. Exact exceptions among 1..192: {exceptions}")


if __name__ == "__main__":
    check(2**32 - 1)
