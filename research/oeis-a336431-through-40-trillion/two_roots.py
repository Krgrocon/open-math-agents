"""Exact interval-depth test for two correlated heptagonal roots under dyadic dilation."""
import argparse
from math import isqrt
import numpy as np


def bad_depth(lo, hi, base, a, b, raw=False):
    Q = 2**a * 5**b
    u = base
    while u % 2 == 0:
        u //= 2
    b2, b5 = base//u, u
    T = 2 * b2 * 2**a
    period = 2 * base * Q
    bound = lo - 1
    first = (-bound) // (2*base)
    last = (period + bound) // (2*base)
    j = np.arange(first, last+1, dtype=np.int64)
    lower = np.full(len(j), bound+1, dtype=np.int64)
    for e in range(a+1):
        for f in range(b+1):
            m = 2**e * 5**f
            M = base*m
            sigma = (2*(b2*2**e)-1) * ((b5*5**(f+1)-1)//4)
            rem = 5*hi**2 - 2*M*(sigma+1)
            s = 0 if rem <= 0 else isqrt((rem+4)//5-1) + 2
            # The last applicable (e,f) is the componentwise largest in the box.
            lower[(-first)%m::m] = s
    use = lower <= bound
    centers = 2*base*j[use]
    s = lower[use]
    split = s > 0
    L = np.r_[centers-bound, centers[split]+s[split]]
    R = np.r_[np.where(split, centers-s, centers+bound), centers[split]+bound]
    active = (R >= 0) & (L <= period)
    L = np.maximum(L[active], 0)
    R = np.minimum(R[active], period)
    points = np.r_[L, R, 0, period]
    delta = np.r_[np.ones(len(L), dtype=np.int32), -np.ones(len(R), dtype=np.int32), 0, 0]
    order = np.argsort(points)
    pts, start = np.unique(points[order], return_index=True)
    depth = np.cumsum(np.add.reduceat(delta[order], start))[:-1]
    def projected(cut):
        hole = np.r_[False, depth <= cut, False]
        loc = np.flatnonzero(hole[1:] != hole[:-1])
        pairs = pts[loc].reshape(-1,2)
        return pairs if raw else project(pairs, T)
    return T, projected(0), projected(1)


def project(pairs, T):
    parts = []
    for x,y in pairs:
        x,y = int(x),int(y)
        if y-x >= T:
            return [(0,T)]
        left = x % T
        right = left + y-x
        if right < T:
            parts.append((left,right))
        else:
            parts.extend(((left,T),(0,right-T)))
    out = []
    for l,r in sorted(parts):
        if out and l <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1],r))
        else:
            out.append((l,r))
    return out


def fails(T,h0,h1):
    # True if some possible sum of the two phases could lie in simultaneous holes.
    for phase in range(1,5):
        for multiple in [0,T]:
            center = phase*T+5*multiple
            a,b = 0,len(h1)-1
            while a<len(h0) and b>=0:
                left = 5*(h0[a][0]+h1[b][0])
                right = 5*(h0[a][1]+h1[b][1])
                if right < center:
                    a += 1
                elif left > center+3:
                    b -= 1
                else:
                    return True
    return False


def discrete(lo, hi, base, a, b, h=0, required=2):
    """Test both exact opposite roots and n's residue for the specified finite dilation."""
    T,holes,shallow = bad_depth(lo,hi,base,a,b,raw=True)
    if required == 1:
        shallow = holes
    scale = 2**h
    T *= scale
    O = 5**b
    P = T*O
    if P >= 2**31:
        # The CRT multiplication below may be large. The n congruence is evaluated in Python.
        if T > 2**27:
            raise ValueError("use a smaller dyadic component for safe vector products")
    t = 3*pow(5,-1,T) % T
    inv = pow(O,-1,T)
    shallow = scale*shallow
    lefts,rights = shallow.T if len(shallow) else (np.array([],dtype=np.int64),)*2
    lower = (5*(lo*scale)**2+1)//2
    upper = 5*(hi*scale)**2//2
    paired, candidates = 0, set()
    for l,r in holes:
        for start in range(int(l)*scale,int(r)*scale+1,65536):
            z = np.arange(start,min(start+65536,int(r)*scale+1),dtype=np.int64)
            y = (z + O*(((t-2*(z%T))%T)*inv % T)) % P
            ix = np.searchsorted(lefts,y,side="right")-1
            use = (ix>=0) & (rights[ix]>=y) if len(rights) else np.zeros(len(y),dtype=np.bool_)
            paired += int(np.sum(use))
            for u in z[use].tolist():
                residue = (u*(5*u-3)//2) % (P//2)
                n = lower + (residue-lower) % (P//2)
                candidates.update(range(n,upper+1,P//2))
    return paired, sorted(candidates)


def actual_smooth(n, limit=2):
    """Test all signed indices and all practical divisors 2^a·5^b meeting the multiplier bound."""
    R = isqrt(2*n//5)+2
    out = []
    for k in range(-R,R+1):
        v = n-k*(5*k-3)//2
        if v <= 0:
            continue
        two = v & -v
        five = 1
        if two >= 4:
            t = v//two
            while t % 5 == 0:
                t //= 5
                five *= 5
        M = two*five
        sigma = (2*two-1)*((5*five-1)//4)
        if v <= M*(sigma+1):
            out.append((k,M))
            if len(out) >= limit:
                break
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("radii", type=int, nargs="+")
    parser.add_argument("--base", type=int, default=128)
    parser.add_argument("--two", type=int, default=10)
    parser.add_argument("--five", type=int, default=3)
    parser.add_argument("--width", type=int, default=0)
    args = parser.parse_args()
    for r in args.radii:
        T,h0,h1 = bad_depth(r,r+args.width,args.base,args.two,args.five)
        print(r, "unresolved" if fails(T,h0,h1) else "covered",
              "arcs",len(h0),len(h1), "lengths",sum(y-x for x,y in h0),sum(y-x for x,y in h1),flush=True)
