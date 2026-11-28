"""Enumerate the integer two-root phase holes remaining after ten prime tests."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

import numpy as np

from smooth_witness import smooth_indices
from two_roots import bad_depth


PRIMES = (3, 7, 11, 13, 17, 19, 23, 29, 31, 37)
WHEEL = 3 * 7 * 11 * 13 * 17


def fails_at(n, p):
    return pow((40*n+9) % p, (p-1)//2, p) == p-1


wheel = np.array([all(fails_at(n, p) for p in PRIMES[:5]) for n in range(WHEEL)])
tail = [(p, np.array([fails_at(n, p) for n in range(p)])) for p in PRIMES[5:]]
MORE = (41,43,47,53,59,61,67)
nonzero_tail = [(p, np.array([pow((40*n+9) % p,(p-1)//2,p)!=1 for n in range(p)])) for p in MORE]


def residual(n, more=False):
    selected = n[wheel[n % WHEEL]]
    for p, flags in (tail+nonzero_tail if more else tail):
        selected = selected[flags[selected % p]]
        if not len(selected):
            break
    return selected


def phase_candidates(lo, hi, data, h, required, more=False):
    T, holes, one = data
    scale = 2**h
    T *= scale
    assert T <= 2**30
    O = 625
    P = T*O
    M = P//2
    inv = pow(O, -1, T)
    t = 3*pow(5, -1, T) % T
    shallow = scale*(holes if required == 1 else one)
    if not len(shallow):
        return
    ls, rs = shallow.T
    lower = max(10**10+1, (5*(lo*scale)**2+1)//2)
    upper = 5*(hi*scale)**2//2
    for l, r in holes:
        for start in range(int(l)*scale, int(r)*scale+1, 65536):
            z = np.arange(start, min(start+65536,int(r)*scale+1), dtype=np.int64)
            y = (z + O*(((t-2*(z % T)) % T)*inv % T)) % P
            i = np.searchsorted(ls, y, side='right')-1
            z = z[(i >= 0) & (rs[i] >= y)]
            if not len(z):
                continue
            # G(z) mod M; keeping the two coprime parts separate prevents overflow.
            z2, z5 = z % T, z % O
            n2 = (z2*(5*z2-3)//2) % (T//2)
            n5 = (z5*(5*z5-3)//2) % O
            rem = n5 + O*(((n2-n5)*inv) % (T//2))
            n = lower + (rem-lower) % M
            while len(n):
                n = n[n <= upper]
                if len(n):
                    yield from residual(n,more).tolist()
                n += M


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--low', type=int, default=62500)
    ap.add_argument('--high', type=int, default=125000)
    ap.add_argument('--width', type=int, default=500)
    ap.add_argument('--powers', type=int, nargs='+', default=list(range(6)))
    ap.add_argument('--required', type=int, choices=(1,2), default=2)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--witnesses', type=Path)
    ap.add_argument('--first-failure', action='store_true')
    ap.add_argument('--extra-primes', action='store_true')
    args = ap.parse_args()
    assert 0 < args.low < args.high <= 125000 and args.width > 0 and all(0 <= h <= 11 for h in args.powers)
    seen = set()
    failures = []
    witness_rows = {}
    rows = []
    start = perf_counter()
    for lo in range(args.low, args.high, args.width):
        hi = min(lo+args.width,args.high)
        data = bad_depth(lo,hi,32,13,4,raw=True)
        for h in args.powers:
            candidates = set(phase_candidates(lo,hi,data,h,args.required,args.extra_primes))
            new = candidates-seen
            for n in sorted(new):
                indices = smooth_indices(n,args.required)
                if len(indices)<args.required:
                    failures.append({'n':n,'indices':sorted(indices),'band':[lo,hi],'h':h})
                    print(failures[-1], flush=True)
                else:
                    witness_rows[n] = sorted(indices)
            seen.update(new)
            rows.append([lo,hi,h,len(candidates),len(new)])
        report = {'normalized_limits':[args.low,args.high], 'width':args.width, 'exponents':args.powers,
                  'last_completed_normalized_radius':hi,'required':args.required,
                  'including_nonzero_square_tests':list(MORE) if args.extra_primes else [],
                  'distinct_checked':len(seen),'smooth_failures':failures,'bands':rows,
                  'seconds':round(perf_counter()-start,2)}
        args.out.write_text(json.dumps(report,indent=1)+'\n',encoding='utf8')
        if lo % (10*args.width) < args.width or hi==args.high:
            print(hi,len(seen),len(failures),report['seconds'],flush=True)
        if failures and args.first_failure:
            break
    if args.witnesses:
        data=''.join(','.join(map(str,[n,*witness_rows[n]]))+'\n' for n in sorted(witness_rows)).encode('ascii')
        args.witnesses.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
        report['uncompressed_witness_sha256']=sha256(data).hexdigest()
        args.out.write_text(json.dumps(report,indent=1)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
