"""Test every mod-8 root class and independently factor the resulting remainders."""

from collections import Counter
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "prime-verifier"))
from flint import fmpz


def pent(k):
    return k * (3 * k - 1) // 2


def practical(m):
    sigma = 1
    for p, e in sorted(fmpz(m).factor()):
        if p > sigma + 1:
            return False
        sigma *= (p ** (e + 1) - 1) // (p - 1)
    return True


def main():
    roots = [tuple(k for k in range(8) if pent(k) % 4 == i) for i in range(4)]
    assert roots == [(0, 3), (1, 2), (4, 7), (5, 6)]
    rng = random.Random(373421)
    counts = Counter()
    largest = (0, 0, 0)
    # Vary the slab scale while keeping trial search for k0 small.
    for x_root in (500, 1000, 1800, 3000, 6000, 9000, 16000):
        x = x_root**4
        B = 1
        while B < x_root:
            B *= 3
        for r in range(5, x_root // 4 + 1):
            if not (13 * x < 512 * B**2 * r**2 and 192 * B**2 * r**2 < 5 * x):
                continue
            if r % 8 not in (1, 3) or not fmpz(r).is_prime():
                continue
            M = 4 * B * r
            for residue in range(8):
                if B * r % 8 != (3 if residue % 2 else 1):
                    continue
                for ramified in (False, True):
                    for _ in range(100):
                        n = rng.randrange(x, 65 * x // 64 - 8*r)
                        n += (residue - n) % 8
                        if ramified:
                            n += 8 * ((-pow(24, -1, r) - n) * pow(8, -1, r) % r)
                        if pow((24 * n + 1) % r, (r - 1) // 2, r) == (0 if ramified else 1):
                            break
                    else:
                        raise AssertionError("failed to select test discriminant")
                    # Independently find the two congruence roots on the odd parts.
                    base_root = next(i for i in range(B) if (pent(i) - n) % B == 0)
                    prime_root = next(i for i in range(r) if (pent(i) - n) % r == 0)
                    k0 = base_root + B * ((prime_root - base_root) * pow(B, -1, r) % r)
                    options = [k0 + B*r*j for j in range(8) if pent(k0+B*r*j) % 4 == n % 4]
                    assert len(options) == 2 and sorted(((options[1] - options[0]) // (B*r),
                                                         8 - (options[1] - options[0]) // (B*r))) == [3, 5]
                    k = min(options)
                    rem = n - pent(k)
                    assert k <= 5 * B*r and rem > 0 and rem % M == 0
                    assert practical(rem)
                    counts[ramified, n % 8] += 1
                    largest = max(largest, (n, k, rem))
    assert all(counts[ramified, i] > 0 for ramified in (False, True) for i in range(8))
    print("Certified nonzero-square examples by n mod 8:", [counts[False, i] for i in range(8)])
    print("Certified zero-square examples by n mod 8:", [counts[True, i] for i in range(8)])
    print("Largest (n, k, practical remainder):", largest)


if __name__ == "__main__":
    main()
