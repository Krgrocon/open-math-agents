"""Cross-check prime_race's five columns against a direct sieve and published data."""
import argparse
import json
import math
from pathlib import Path
import random
import subprocess


def query(program, cutoffs):
    rows = {}
    for start in range(0, len(cutoffs), 300):
        block = cutoffs[start:start + 300]
        output = subprocess.check_output([str(program), *map(str, block)], text=True)
        parsed = [tuple(map(int, line.split())) for line in output.splitlines()]
        if ([row[0] for row in parsed] != list(block)
                or any(len(row) != 5 for row in parsed)):
            raise ValueError("missing or malformed census output")
        rows.update((x, counts) for x, *counts in parsed)
    return rows


def check(program):
    limit = 1_000_000
    prime = bytearray(b"\1") * (limit + 1)
    prime[0:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    samples = sorted(set(range(1, 5001)) | {limit}
                     | set(random.Random(321727).sample(range(5001, limit), 512)))
    small = query(program, samples)
    total = one = two = 0
    for x, flag in enumerate(prime):
        if flag:
            total += 1
            one += x % 3 == 1
            two += x % 3 == 2
        if x in small and small[x] != [total, one, two, one - two]:
            raise ValueError(f"direct Eratosthenes mismatch at {x}")
    x = 608_981_813_029
    large = query(program, [x-1, x, 10**12])
    expect = {
        x-1: [23_338_590_791, 11_669_295_395, 11_669_295_395, 0],
        x: [23_338_590_792, 11_669_295_396, 11_669_295_395, 1],
        10**12: [37_607_912_018, 18_803_933_520, 18_803_978_497, -44_977],
    }
    if large != expect:
        raise ValueError(f"large-cutoff check failed: {large}")
    return {"direct_sieve_bound": limit, "direct_checks": len(samples),
            "columns": ["pi", "pi_1_mod_3", "pi_2_mod_3", "difference"], "large": large}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("program", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.program.resolve()), indent=2))
