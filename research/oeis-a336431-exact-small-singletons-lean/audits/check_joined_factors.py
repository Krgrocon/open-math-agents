"""Verify the 78 explicit witnesses using integer arithmetic and trial division."""

from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


@cache
def prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def check_witness(n, w):
    k = w["k"]
    polygonal = k * (5 * k - 3) // 2
    if 2 * polygonal != k * (5 * k - 3) or polygonal != w["polygonal"]:
        raise ArithmeticError("heptagonal value")
    product = 1
    divisor_sum = 1
    previous = 0
    for p, e in w["factorization"]:
        if not (previous < p <= divisor_sum + 1 and e >= 1 and prime(p)):
            raise ArithmeticError("practical-number prime-factor criterion")
        previous = p
        product *= p**e
        divisor_sum *= sum(p**j for j in range(e + 1))
    if product != w["practical"] or polygonal + product != n:
        raise ArithmeticError("full factorization or representation")
    return polygonal


def main():
    root = Path(__file__).resolve().parent
    data = json.loads((root / "joined-factor-audit.json").read_bytes())
    raw = (root / "joined-result.json").read_bytes()
    if sha256(raw).hexdigest() != data["input_sha256"]:
        raise ValueError("source result hash")
    expected = json.loads(raw)["residual_witnesses"]
    cases = data["cases"]
    if len(cases) != 39 or sorted(c["n"] for c in cases) != sorted(map(int, expected)):
        raise ValueError("input set")
    for case in cases:
        n = case["n"]
        witnesses = case["witnesses"]
        if len(witnesses) != 2 or [w["k"] for w in witnesses] != expected[str(n)]:
            raise ValueError("witness set")
        if len({check_witness(n, w) for w in witnesses}) != 2:
            raise ArithmeticError("distinctness")
    print(f"{len(cases)} inputs, 78 witnesses, {prime.cache_info().currsize} distinct prime factors checked by trial division")


if __name__ == "__main__":
    main()
