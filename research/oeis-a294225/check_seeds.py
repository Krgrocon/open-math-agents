"""Check every finite inequality in the construction for OEIS A294225.

Run with standard Python 3.8 or later. No network, factoring service, or
floating point is used. The largest powers of 2 constructed are 2**27.
"""

from math import gcd, isqrt, prod


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def prime(p):
    return p > 1 and all(p % t for t in range(2, isqrt(p) + 1))


def divisor_weights(factorization):
    """Return all (d, phi(d)), sorted by increasing weight then divisor."""
    pairs = [(1, 1)]
    for p, e in factorization:
        require(prime(p) and p % 2 == 1 and e > 0, ("factor", p, e))
        require(all(d % p for d, _ in pairs), ("repeated prime", p))
        powers = [(1, 1)] + [
            (p**j, (p - 1) * p**(j - 1)) for j in range(1, e + 1)
        ]
        pairs = [(d * a, w * b) for d, w in pairs for a, b in powers]
    return sorted(pairs, key=lambda pair: (pair[1], pair[0]))


def two_cyclotomic(d, memo):
    """Phi_(2d)(2) for the small odd seed divisors, by exact division."""
    if d not in memo:
        denominator = prod(two_cyclotomic(e, memo) for e in range(1, d)
                           if d % e == 0)
        value, remainder = divmod(2**d + 1, denominator)
        require(remainder == 0, ("cyclotomic", d))
        memo[d] = value
    return memo[d]


def check_base(name, factorization, small_divisors, small_factors):
    pairs = divisor_weights(factorization)
    base = prod(p**e for p, e in factorization)
    total = 0
    max_deficit = 0
    for _, degree in pairs:
        max_deficit = max(max_deficit, degree - total)
        total += degree
    require(total == base and max_deficit == 3, ("degrees", name))
    require(all(base % d == 0 for d in small_divisors), ("starter", name))
    memo = {}
    require(prod(small_factors) ==
            prod(two_cyclotomic(d, memo) for d in small_divisors),
            ("starter factors", name))

    practical_prefix = 2
    for v in small_factors:
        require(1 <= v <= 2 * practical_prefix, ("small factor", name, v))
        practical_prefix *= v

    # Throughout the loop, the current practical product is at least 2**lower.
    lower = practical_prefix.bit_length() - 1
    min_margin = None
    for d, degree in pairs:
        if d in small_divisors:
            continue
        margin = lower + 1 - (degree + 2)
        require(margin >= 0, ("new factor", name, d, degree, lower))
        min_margin = margin if min_margin is None else min(min_margin, margin)
        lower += degree - 2
    print(f"{name}={base}  divisor count={len(pairs)}  "
          f"maximum degree deficit={max_deficit}  "
          f"minimum margin after the starter={min_margin}")
    return base


def check_seed(name, base, distinguished, residual, small_divisor):
    require(prime(distinguished) and base % distinguished != 0,
            ("distinguished", distinguished))
    require(6 * (distinguished - 1) <= base, ("first absorption", name))
    current = base * distinguished
    require(residual % 2 == 1 and gcd(base, residual) == 1,
            ("residual coprimality", name))
    quotient, remainder = divmod(residual, small_divisor)
    require(remainder == 0 and 6 * (small_divisor - 1) <= current,
            ("second absorption", name))
    require(6 * (quotient - 1) <= current * small_divisor,
            ("third absorption", name))
    return current * residual


def main():
    A = check_base(
        "A", [(3, 3), (13, 1), (19, 1), (29, 1), (31, 1), (43, 1),
              (53, 1), (59, 1), (67, 1), (79, 1)],
        {1, 3, 9, 13, 27}, [3, 3, 3, 3, 19, 2731, 87211])
    B = check_base(
        "B", [(5, 1), (7, 1), (11, 1), (17, 1), (23, 1), (37, 1),
              (41, 1), (47, 1), (61, 1), (71, 1), (73, 1)],
        {1, 5, 7, 11, 17}, [3, 11, 43, 683, 43691])
    u = 102
    P, R = u + 1, u - 1
    m = check_seed("m", A, P, 10721230875682254913, 397)
    n = check_seed("n", B, R, 27496484108829275497, 163)
    require(A >= 64 and B >= 64 and m % 2 == 1 and n == 2 * m + 1,
            "coupled initial indices")
    require(P**2 >= 12 * u and R**2 >= 6 * u, "inductive growth")
    print(f"m={m}\nn={n}\nn=2m+1, and both growth inequalities hold.")


if __name__ == "__main__":
    main()
