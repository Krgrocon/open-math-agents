"""Exact finite and tail checks for the two ordinary pentagonal conjecture (A373687)."""

from dataclasses import dataclass
from pathlib import Path
import json
import sys


N = 3_500_000


def pent(k):
    return k * (3*k - 1) // 2


@dataclass(frozen=True)
class Interval:
    a: int
    b: int
    c: int
    m: int
    lo: int
    hi: int
    square: int


def intervals():
    for a in range(1, 20):
        for b in range(12):
            u = 2**a * 3**b
            sigma_u = (2**(a+1)-1)*(3**(b+1)-1)//2
            if 5 > sigma_u+1:
                continue
            for c in (1, 7, 11):
                if c > 6*sigma_u + 1:
                    continue
                s = u*c
                m = 5*s
                sigma_m = 6*sigma_u*(1 if c == 1 else c+1)
                lo = 54*s*s+1+pent(5*c-1)
                hi = m*sigma_m
                if lo <= hi:
                    yield Interval(a, b, c, m, lo, hi, 4*s*s % 5)


def cover_tail():
    candidates = list(intervals())
    covers = {}
    for square in (1, 4):
        point = N
        chosen = []
        while point <= 16*N+15:
            choices = [i for i in candidates if i.square == square and i.lo <= point <= i.hi]
            assert choices, (square, point)
            row = max(choices, key=lambda r: (r.hi, -r.lo, -r.c))
            chosen.append(row)
            point = row.hi + 1
        covers[square] = chosen
    return covers


def finite_check():
    limit = (1 << (N+1))-1
    raw = bytearray(N//8+1)
    m = 1
    while m <= N:
        for j in range(1, min(2*m, N//m)+1):
            val = m*j
            raw[val//8] |= 1 << (val % 8)
        m *= 2
    practical = int.from_bytes(raw, "little")
    single = 0
    i = 0
    while pent(i) <= N:
        single |= (practical << pent(i)) & limit
        i += 1
    double = 0
    for j in range(10):
        double |= (single << pent(j)) & limit
    assert double == limit-1
    return {"cutoff": N, "practical_numbers": practical.bit_count(),
            "first_indices": i, "missing_after_one": N-single.bit_count(),
            "second_indices": 10, "covered_positive_integers": double.bit_count()}


def residues():
    for n in range(5):
        assert any((24*n+2-r_sq) % 5 in {0, 1, 4} for r_sq in (1, 4))
    for c in (7, 11):
        assert {((x*x+y*y) % c) for x in range(c) for y in range(c)} == set(range(c))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every assertion is active.")
    residues()
    result = {"finite": finite_check(),
              "tail": {str(s): [row.__dict__ for row in rows] for s, rows in cover_tail().items()}}
    output = json.dumps(result, indent=2)
    if len(sys.argv) == 2 and sys.argv[1] == "--write":
        Path(__file__).with_name("certificate.json").write_text(output+"\n", encoding="utf8")
    else:
        print(output)
