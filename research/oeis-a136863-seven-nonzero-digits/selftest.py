"""Compare the affine search with direct squaring on small, nonempty cases."""
from itertools import combinations

from affine import solve


def check(digits, cap, gap, alphabet):
    allowed = set(map(str, alphabet))
    expected = set()
    for tail in combinations(range(1, cap + 1), len(digits) - 1):
        positions = (0, *tail)
        if positions[-1] - positions[-2] < gap:
            continue
        n = sum(d * 10**e for d, e in zip(digits, positions))
        if set(str(n*n)) <= allowed:
            expected.add(positions)
    actual = {tuple(x) for x in solve(digits, cap, gap, alphabet)['solutions']}
    assert actual == expected and actual, (digits, expected, actual)
    print(digits, len(actual))


if __name__ == '__main__':
    check((1, 7, 1), 12, 1, (0, 1, 4, 7))
    check((1, 7, 1, 4, 1), 9, 1, range(10))
    check((1, 7, 4, 1), 9, 3, range(10))
