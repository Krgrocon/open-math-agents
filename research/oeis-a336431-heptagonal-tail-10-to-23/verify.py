"""Independent, integer-only replay using a furthest-reachable-endpoint sweep."""
from hashlib import sha256
import json
from pathlib import Path
import sys


def intervals(lo, hi, emax, f):
    outer = lo-1
    for e in range(2, emax+1):
        q = (2**e)*(5**f)
        divisors = sum(2**i for i in range(e+1))*sum(5**j for j in range(f+1))
        target = 5*hi**2-2*q*(divisors+1)
        if target > 5*outer**2-3*outer:
            continue
        lower, upper = 0, outer
        while lower < upper:
            mid = (lower+upper)//2
            if 5*mid**2-3*mid >= target:
                upper = mid
            else:
                lower = mid+1
        if lower:
            yield 2*q, -outer, -lower
            yield 2*q, lower, outer
        else:
            yield 2*q, -outer, outer


def uncovered(x, stop, arcs):
    while x < stop:
        reached, nearest = x, stop
        for period, left, right in arcs:
            quotient = (x-left)//period
            reached = max(reached, quotient*period+right)
            nearest = min(nearest, (quotient+1)*period+left)
        if reached > x:
            x = reached
        else:
            assert nearest > x
            yield x, nearest
            x = nearest


def check(lo, hi, emax, fmax):
    period = 2**(emax+1)
    gaps = [(0,period)]
    for f in range(fmax+1):
        if f:
            gaps = [(x+k*period,y+k*period) for x,y in gaps for k in range(5)]
            period *= 5
        arcs = list(intervals(lo, hi, emax, f))
        assert all(period % d == 0 for d, _, _ in arcs)
        gaps = [pair for x,y in gaps for pair in uncovered(x,y,arcs)]
        if not gaps:
            return
    raise ValueError(f"coverage gap at radius band {lo,hi}: {gaps[0]}")


def main(path):
    data = path.read_bytes()
    cert = json.loads(data)
    assert not cert["missing"] and cert["stop"] == 2*cert["start"]
    cursor = cert["start"]
    for lo, hi, emax, fmax in cert["leaves"]:
        assert cursor == lo < hi and emax >= 2 and fmax >= 0
        check(lo, hi, emax, fmax)
        cursor = hi
    assert cursor == cert["stop"]
    print(json.dumps(dict(sha256=sha256(data).hexdigest(), bands=len(cert["leaves"]),
          radius=cert["start"], first_n=(5*cert["start"]**2+1)//2)))


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv)>1 else "upper200.json"))
