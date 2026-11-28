"""Independent finite replay of the decimal small-representative theorem."""

import argparse
from itertools import combinations, product
from time import monotonic

ALLOWED = frozenset("0147")


def prefix_search(terms, cap):
    """Compute squares with Python integers and inspect their decimal strings."""
    powers = [10**i for i in range(cap + 1)]
    answers, visits = [], [0] * terms

    def extend(n, last, count):
        visits[count - 1] += 1
        little = str(n * n)[::-1]
        # Earlier digits were established on the recursive path.
        bad = next((i for i in range(last, len(little)) if little[i] not in ALLOWED), None)
        if bad is None:
            answers.append(n)
        if count == terms:
            return
        limit = cap if bad is None else min(cap, bad)
        for i in range(last + 1, limit + 1):
            old = int(little[i]) if i < len(little) else 0
            for digit in (1, 4, 7):
                if str((old + 2 * digit) % 10) in ALLOWED:
                    extend(n + powers[i] * digit, i, count + 1)

    extend(1, 0, 1)
    return sorted(answers), visits


def independent_small_check(cap=8):
    """Blindly square each root from a Cartesian product, without digit pruning."""
    answers = []
    for count in range(1, 6):
        for exponents in combinations(range(1, cap + 1), count - 1):
            for digits in product((1, 4, 7), repeat=count - 1):
                n = 1 + sum(d * 10**x for d, x in zip(digits, exponents))
                if all(c in ALLOWED for c in str(n * n)):
                    answers.append(n)
    found, _ = prefix_search(5, cap)
    if sorted(answers) != found:
        raise RuntimeError("independent small enumeration disagrees")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--six", action="store_true", help="also run the much slower Python six-digit search")
    args = args.parse_args()
    independent_small_check()
    cases = [(3, 16), (4, 48), (5, 128)]
    if args.six:
        cases.append((6, 400))
    for s, bound in cases:
        start = monotonic()
        found, visits = prefix_search(s, bound)
        if found != [1, 1071]:
            raise RuntimeError(f"unexpected survivors: {found}")
        print(f"s <= {s}, exponent <= {bound}, roots {found}, visits {visits}, {monotonic()-start:.3f}s", flush=True)
