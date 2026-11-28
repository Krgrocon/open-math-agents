"""Replay fixed-prime heptagonal certificates by advancing a covered real interval."""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json


def certify(prime, row):
    base, a, b, low, high = row
    if min(a,b) < 0 or base < 4 or base % 4 or low <= 1 or high < low:
        raise ValueError("bad interval or exponents")
    divisor = base
    for p in (2,5):
        while divisor % p == 0:
            divisor //= p
    if divisor != 1:
        raise ValueError("bad smooth base")
    data = []
    for i in range(a+1):
        for j in range(b+1):
            core = base*2**i*5**j
            two = core & -core
            sig = (2*two-1)*((5*(core//two)-1)//4)
            if prime > sig+1:
                raise ValueError("the extra prime exceeds the practical multiplier bound")
            for q, sigma in ((core,sig), (core*prime,sig*(prime+1))):
                # Exact worst case over the two signs of the integer index.
                bound = 5*high**2-2*q*(sigma+1)
                inside = 0
                if bound > 0:
                    inside = (3+isqrt(9+20*bound))//10
                    inside += 5*inside**2-3*inside < bound
                    if 5*inside**2-3*inside < bound:
                        raise ArithmeticError("quadratic bound")
                outside = low-1
                if inside <= outside:
                    data.extend(((2*q,inside,outside),(2*q,-outside,-inside)))
    master = base*2**a*5**b*prime
    pos = 0
    jumps = 0
    while pos < master:
        end = max(r+step*((pos-l)//step) for step,l,r in data)
        if end <= pos:
            raise ValueError(f"uncovered position {pos} in {row} for p={prime}")
        pos = end
        jumps += 1
    return jumps


def verify(folder):
    banks = json.loads((folder / "bands.json").read_bytes())
    if sorted(map(int,banks)) != [3,7,11,13,17,19,23,29,31,37]:
        raise ValueError("the frozen ten-prime bank is missing")
    primes = []
    total = 0
    for p_text, records in banks.items():
        p = int(p_text)
        if p < 3 or p == 5 or any(p % i == 0 for i in range(2,isqrt(p)+1)):
            raise ValueError("invalid auxiliary prime")
        rows = sorted(records, key=lambda r:r[3])
        start = rows[0][3]
        reached = start
        for row in rows:
            total += certify(p,row)
            if row[3] > reached:
                raise ValueError("disconnected radial bands")
            reached = max(reached,row[4])
        if start > 62500 or reached < 125000 or 5*62500**2 > 2*10**10:
            raise ValueError("the dyadic tail does not meet the finite check")
        primes.append(p)
    failure = Fraction(1)
    for p in primes:
        failure *= Fraction((p-1)//2,p)
    return {"primes":sorted(primes),"interval_jumps":total,
            "covered_density":str(1-failure),"excluded_density":str(failure)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory",nargs="?",type=Path,default=Path(__file__).resolve().parent)
    print(json.dumps(verify(parser.parse_args().directory)))
