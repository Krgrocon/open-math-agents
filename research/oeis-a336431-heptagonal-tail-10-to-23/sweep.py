"""Certify a continuous octave using integer radial bands and complete phase covers."""
import argparse
import json
from pathlib import Path
from time import monotonic

from single import bank


def run(start, samples, depth, limit, output):
    leaves = []
    missing = []
    def cover(lo, hi, remaining):
        a = hi.bit_length()
        f = (a*43)//100+3
        hit = bank(lo, hi, a, f, limit)
        if hit is not None:
            leaves.append([lo, hi, a, hit])
        elif remaining and hi-lo > 1:
            mid = (hi+lo)//2
            cover(lo, mid, remaining-1)
            cover(mid, hi, remaining-1)
        else:
            missing.append([lo, hi])
    t = monotonic()
    for i in range(samples):
        cover(start+start*i//samples, start+start*(i+1)//samples, depth)
    result = dict(start=start, stop=start*2, leaves=leaves, missing=missing)
    if output:
        output.write_text(json.dumps(result), encoding="ascii")
    print(json.dumps(dict(start=start, passes=len(leaves), misses=len(missing),
          seconds=round(monotonic()-t,2), missed_width=sum(h-l for l,h in missing),
          first_miss=missing[:1])),flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("start", type=int, nargs="+")
    p.add_argument("--samples", type=int, default=64)
    p.add_argument("--depth", type=int, default=0)
    p.add_argument("--limit", type=int, default=450)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    for start in args.start:
        run(start, args.samples, args.depth, args.limit, args.out)
