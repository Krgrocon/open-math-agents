"""Two exact certificate checks for the pure-(2,3) annular obstruction."""

from fractions import Fraction
from math import isqrt
import json


K = 84101
N = K*(3*K-1)//2


def check(truth, context):
    if not truth:
        raise ValueError(context)


def direct():
    best = None
    for k in range(K):
        remainder = N-k*(3*k-1)//2
        rest = remainder
        sigma = 1
        for p in [2,3]:
            partial = 1
            while rest % p == 0:
                rest //= p
                partial = p*partial+1
            sigma *= partial
        m = remainder//rest
        row = (Fraction(remainder,m*(sigma+1)),k,m,sigma,remainder)
        if best is None or row < best:
            best = row
    return best


def by_congruence():
    H = 6*K-1
    q = 1
    tested = usable = 0
    best = None
    while q <= K:
        two = 1
        while 2*two <= H:
            tested += 1
            # The common K-branch is excluded algebraically. On the second branch
            # h=K-k is odd, q|h and 3h=H mod 2^(a+1).
            h = q*((H*pow(3*q,-1,2*two)) % (2*two))
            if h <= K:
                usable += 1
                r = h*(H-3*h)//2
                m = two*q
                sigma = (2*two-1)*(3*q-1)//2
                row = (Fraction(r,m*(sigma+1)),K-h,m,sigma,r)
                if best is None or row<best:
                    best = row
            two *= 2
        q *= 3
    return tested, usable, best


def verify_representation():
    factors = [(2,1),(3,1),(7,1),(17,2),(97,1),(9011,1)]
    sigma = 1
    num = 1
    for p,e in factors:
        check(p>=2 and all(p%d for d in range(2,isqrt(p)+1)), f"prime {p}")
        check(p<=sigma+1, f"practical prime extension {p}")
        sigma *= sum(p**i for i in range(e+1))
        num *= p**e
    check(N==num+5, "representation with k=2")
    # A permitted row as soon as 5 is admitted; this uses only the multiplier lemma.
    m, k, t = 5*2**15, 25126, 58975
    check(N==m*t+k*(3*k-1)//2 and t<=6*(2**16-1)+1, "one extra prime witness")
    return {"index":2, "practical_remainder":num, "factorization":factors,
            "row_with_extra_prime_5":{"index":k,"M":m,"multiplier":t}}


def main():
    check(10**10<=N<=4*10**10, "base slab")
    best = direct()
    tested, usable, alternative = by_congruence()
    check(best==alternative and best[0]>1, "independent methods disagree or a row succeeds")
    ratio,k,m,sigma,r = best
    print(json.dumps({"n":N, "pentagonal_index":K, "ordinary_indices_checked":K,
                      "second_branch_exponent_pairs":tested, "pairs_with_index":usable,
                      "minimum_ratio":str(ratio), "minimizing_index":k,
                      "smooth_divisor":m, "divisor_sum":sigma, "remainder":r,
                      "representation":verify_representation()},indent=2))


if __name__=="__main__":
    main()
