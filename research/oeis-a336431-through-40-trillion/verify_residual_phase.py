"""Check the 40-trillion bridge from scratch using Python's standard library."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from gzip import decompress
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from time import perf_counter


ROOT = Path(__file__).resolve().parent
PS = (3,7,11,13,17,19,23,29,31,37)
T0 = 2**19
ODD = 5**4
P0 = T0*ODD
WHEEL = 3*7*11*13*17
FILTER = tuple({n for n in range(p) if (40*n+9) % p not in {x*x % p for x in range(p)}} for p in PS)
FIRST = bytes(all(i % p in a for p,a in zip(PS[:5],FILTER[:5])) for i in range(WHEEL))


def layers(lo, hi):
    """Consolidate all moduli at each center, then sweep the real open intervals."""
    centers = {}
    outer = lo-1
    for e in range(5,19):
        for f in range(5):
            M = 2**e * 5**f
            sigma = (2**(e+1)-1)*((5**(f+1)-1)//4)
            delta = 5*hi**2-2*M*(sigma+1)
            inner = 0 if delta<=0 else isqrt((delta-1)//5)+2
            if inner > outer:
                continue
            for center in range(-(outer//(2*M))*2*M,P0+outer+1,2*M):
                if inner < centers.get(center,outer+1):
                    centers[center] = inner
    events = defaultdict(int)
    events[0] = events[P0] = 0
    for center,inner in centers.items():
        spans = [(center-outer,center+outer)] if not inner else [
            (center-outer,center-inner),(center+inner,center+outer)]
        for a,b in spans:
            a,b = max(0,a), min(P0,b)
            if a<b:
                events[a] += 1
                events[b] -= 1
    result = [[],[]]
    level = previous = 0
    for x,difference in sorted(events.items()):
        if x>previous:
            for limit,arcs in enumerate(result):
                if level<=limit:
                    if arcs and arcs[-1][1]==previous:
                        arcs[-1] = (arcs[-1][0],x)
                    else:
                        arcs.append((previous,x))
        level += difference
        previous = x
    assert level==0
    return result


def enumerate_residues(lo, hi, holes, shallow, h):
    scale = 2**h
    T,P = T0*scale,P0*scale
    M = P//2
    # Opposite parity roots obey z+y=t mod T, z=y mod 625.
    t = 3*pow(5,-1,T) % T
    other = [(scale*l,scale*r) for l,r in shallow]
    lefts = [l for l,r in other]
    rights = [r for l,r in other]
    lower = max(10**10+1, (5*(lo*scale)**2+1)//2)
    upper = (5*(hi*scale)**2)//2
    output = set()
    for l,r in holes:
        l,r = max(0,scale*l),min(P-1,scale*r)
        # Enumerate the diagonals z+y=c, and within them 2z=c mod 625.
        for c in range(t+T*((l-t+T-1)//T),r+P,T):
            position = bisect_left(rights,c-r)
            end = bisect_right(lefts,c-l)
            if position==end:
                continue
            residue = c*((ODD+1)//2) % ODD
            for k in range(position,end):
                a,b = other[k]
                start,stop = max(l,c-b), min(r,c-a)
                for z in range(start+(residue-start)%ODD,stop+1,ODD):
                    v = z*(5*z-3)//2
                    for n in range(lower+(v-lower)%M,upper+1,M):
                        if FIRST[n%WHEEL] and all(n % p in flags for p,flags in zip(PS[5:], FILTER[5:])):
                            output.add(n)
    return output


def witness(n, k):
    v = n-k*(5*k-3)//2
    if v<=0:
        return False
    two = v&-v
    q = v//two
    five = 1
    if two>=4:
        while q%5==0:
            q//=5
            five*=5
    sigma = (2*two-1)*((5*five-1)//4)
    return q <= sigma+1


def main():
    start = perf_counter()
    raw = decompress((ROOT/'phase-witnesses.csv.gz').read_bytes())
    supplied = {}
    for line in raw.splitlines():
        n,k,j = map(int,line.split(b','))
        assert n not in supplied and k!=j and witness(n,k) and witness(n,j)
        supplied[n]=(k,j)
    by_h = Counter()
    seen = set()
    for lo in range(62500,125000,250):
        hi = lo+250
        holes,shallow = layers(lo,hi)
        for h in range(6):
            candidates = enumerate_residues(lo,hi,holes,shallow,h)
            assert candidates <= supplied.keys(), (lo,h,sorted(candidates-supplied.keys())[:3])
            by_h[h] += len(candidates-seen)
            seen.update(candidates)
    assert seen==supplied.keys()
    print(json.dumps({'first':10**10+1,'last':40_000_000_000_000,'covered_normalized_radii':[62500,125000],
                      'exponent_range':[0,5],'band_count':1500,'unique_residuals':len(seen),
                      'count_by_exponent':[by_h[h] for h in range(6)],'verified_witness_pairs':len(supplied),
                      'witnesses_sha256':sha256(raw).hexdigest(),'seconds':round(perf_counter()-start,2)},indent=2))


if __name__=='__main__':
    main()
