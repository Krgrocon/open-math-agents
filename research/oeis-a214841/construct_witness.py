"""Construct Sun's two practical summands for any n > 4 using integer arithmetic."""

import argparse
from functools import cache
from math import gcd

from verify import practical_table


@cache
def small_practical_numbers():
    return practical_table(9600)


def witness(n):
    if n < 5:
        raise ValueError("The theorem applies to n > 4")
    if n <= 9600:
        table = small_practical_numbers()
        for half in range(1, (n + 1) // 2):
            p, q = n - half, 2 * half
            if table[p] and table[q]:
                return p, q
        raise ArithmeticError(f"No finite witness at {n}")

    initial = n
    doublings = 0
    while initial > 38404:
        initial = (initial + 3) // 4
        doublings += 1
    seed = next(p for p in (80, 88, 100, 112, 128, 140)
                if 3 * p * p + 2 <= 2 * initial and initial <= 2 * p * p)
    scale = seed << doublings
    if not (gcd(scale, 3) == 1 and 3 * scale**2 + 2 <= 2 * n and n <= 2 * scale**2):
        raise ArithmeticError("Invalid scaled interval")
    power = 1
    while 4 * power < scale:
        power *= 3
    s = (n * pow(power, -1, scale)) % scale or scale
    v = power * s
    t, remainder = divmod(n - v, scale)
    # The practical product lemma applies to scale*t and to (2*power)*s.
    if remainder or not (1 <= t <= 2 * scale and 1 <= s <= 4 * power):
        raise ArithmeticError("Invalid factors in the product lemma")
    p, q = scale * t, 2 * v
    if not (0 < p < n and 0 < q < n and 2 * n == 2 * p + q):
        raise ArithmeticError("Invalid representation")
    return p, q


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    for n in parser.parse_args().n:
        p, q = witness(n)
        print(f"{n} = {p} + {q}/2")
