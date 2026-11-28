"""Exact interval cover for one unconditional multiplicative band in A373421."""

from fractions import Fraction
from math import isqrt


def floor_sqrt(ratio):
    return isqrt(ratio.numerator // ratio.denominator)


def ceil_sqrt(ratio):
    result = floor_sqrt(ratio)
    return result + (result * result < ratio)


def certify():
    grid = 3 * 2**13
    units = 3 * 2**28
    cell = units // grid
    root_period = 4 * grid
    reflection = 8 * grid // 3
    depth = 11
    min_scale = 2**40
    low_y = Fraction(133999, 100000)
    high_y = Fraction(134001, 100000)
    min_n = 3 * low_y**2 / 2
    max_n = 3 * high_y**2 / 2
    error = Fraction(6 * 3**depth + 2, min_scale)
    upper = floor_sqrt(Fraction(2, 3) * min_n * units**2)
    if not (units % grid == 0 and min_scale > grid and high_y < 2):
        raise ValueError("Grid and correction bounds are inconsistent")

    candidates = list(range(root_period))
    for b in range(depth + 1):
        q = 3**b
        if b:
            step = root_period * (q // 3)
            candidates = [v + j * step for j in range(3) for v in candidates]
        for e in range(-(q - 1).bit_length() - 5, 2):
            m = Fraction(2)**e * q
            if m > 4:
                continue
            period = 2 * m * units
            if period.denominator != 1 or e + 40 < 1:
                raise ValueError("Invalid test modulus")
            period = int(period)
            limit = max_n + error - (3 - Fraction(1, q)) * m**2
            lower = ceil_sqrt(max(Fraction(0), Fraction(2, 3) * limit) * units**2)
            # d measures the distance from the left end of a lifted cell to
            # the upper endpoint, modulo the integer period of the candidate.
            keep = []
            for v in candidates:
                d = (upper - v * cell) % period
                if d < cell or d > upper - lower:
                    keep.append(v)
            candidates = keep
        phases = {v % root_period for v in candidates}
        possible = {i for i in phases
                    if (reflection - i) % root_period in phases
                    or (reflection - i - 1) % root_period in phases}
        candidates = [v for v in candidates if v % root_period in possible]
        print(f"b={b:2d}   paired phases={len(possible):6d}   lifted cells={len(candidates):6d}")
        if not candidates:
            return
    raise ValueError("A pair of root cells survived")


if __name__ == "__main__":
    certify()
