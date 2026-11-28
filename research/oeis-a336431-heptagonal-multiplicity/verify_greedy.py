"""Independently check the heptagonal tail by a forward sweep of each circle."""
from math import isqrt
from pathlib import Path
import json


def powers(value):
    if value < 1:
        raise ValueError("expected a positive modulus")
    result = []
    for p in (2, 5):
        exponent = 0
        while value % p == 0:
            value //= p
            exponent += 1
        result.append(exponent)
    if value != 1:
        raise ValueError("the modulus has an unsupported prime factor")
    return result


def forward_sweep(seed):
    base, twos, fives, low, high = seed
    i0, j0 = powers(base)
    if i0 < 2 or min(twos, fives) < 0 or not 1 < low <= high:
        raise ValueError("invalid seed")
    master = base * 2**twos * 5**fives
    families = []
    top = low - 1
    if 5*top**2 + 3*top >= 5*low**2:
        raise ValueError("outer radius does not ensure a positive remainder")
    for i in range(i0, i0+twos+1):
        for j in range(j0, j0+fives+1):
            q = 2**i * 5**j
            sigma = sum(2**u for u in range(i+1))*sum(5**v for v in range(j+1))
            delta = 5*high**2 - 2*q*(sigma+1)
            bottom = 0
            if delta > 0:
                # On integer r>=1 the worst sign has 2G=5r^2-3r.
                bottom = (3+isqrt(9+20*delta))//10
                if 5*bottom**2 - 3*bottom < delta:
                    bottom += 1
                if not 5*bottom**2 - 3*bottom >= delta:
                    raise ValueError("inner radius arithmetic failed")
            if bottom <= top:
                families += [(2*q, bottom, top), (2*q, -top, -bottom)]
    # Find the furthest closed right endpoint attainable from the current point.
    # Any gap is detected at its left endpoint. The final circle is symmetric.
    position = 0
    jumps = 0
    while position < master:
        reach = max(right + period*((position-left)//period)
                    for period, left, right in families)
        if reach <= position:
            raise ValueError(f"uncovered interval to the right of {position} in {seed}")
        position = reach
        jumps += 1
    return (low, high), jumps


def interval_union(intervals):
    low, high = min(intervals)
    for left, right in sorted(intervals):
        if left > high:
            raise ValueError("disconnected intervals")
        high = max(high, right)
    return low, high


def check():
    record = json.loads(Path(__file__).with_name("annulus-cutoff.json").read_bytes())
    sweeps = [forward_sweep(seed) for seed in record["seeds"]]
    bases = [interval_union([sweeps[i][0] for i in indices]) for indices in record["bases"]]
    intervals = []
    for multiplier, i in record["lifts"]:
        powers(multiplier)
        low, high = bases[i]
        intervals.append((multiplier*low, multiplier*high))
    low, high = interval_union(intervals)
    radius = record["radius"]
    if not 0 < low <= radius < 2*radius <= high:
        raise ValueError("dilated intervals do not cover an octave")
    return {"seeds": len(sweeps), "interval_jumps": sum(s[1] for s in sweeps),
            "radius": radius, "n_min": (5*radius**2+1)//2}


if __name__ == "__main__":
    print(json.dumps(check()))
