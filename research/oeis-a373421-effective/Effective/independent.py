"""Audit the positive certificates using actual CRT roots; no producer code is imported."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, isqrt, prod
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent
T = 10**10


def require(value, msg):
    if not value:
        raise ValueError(msg)


def covers(intervals, top):
    # Greedy farthest-reach test; closed integer intervals may meet at successive integers.
    point = T
    while point <= top:
        reach = max((h for l,h in intervals if l <= point <= h), default=point-1)
        if reach < point:
            return False
        point = reach+1
    return True


def maxgap(period, points):
    points = sorted(set(points))
    return max(b-a for a,b in zip(points, points[1:] + [points[0]+period]))


def sigma_from_powers(factors):
    return prod(sum(p**j for j in range(e+1)) for p,e in factors)


def actual_pentagonal_gaps():
    checked = 0
    for a,b,q in [(2,1,5),(4,2,5),(2,1,7),(3,1,49),(5,0,1)]:
        dyadic = 2**(a+1)
        s = 2**a * 3**b
        m = s*q
        for n in range(43):
            D = 24*n+1
            if gcd(q,D) != 1:
                continue
            rr = next((r for r in range(q) if (r*r-D)%q==0), None)
            if rr is None:
                continue
            v = next(i for i in range(1,4*dyadic,2) if (i*i-D)%(4*dyadic)==0)
            representatives = [k for k in range(2*m) if (k*(3*k-1)//2-n)%m==0]
            predicted = []
            for x,y in product([-1,1],repeat=2):
                c2 = (3**b*q)*pow(3**(b+1)*q,-1,dyadic)
                cq = 2*s*pow(12*s,-1,q) if q>1 else 0
                predicted.append((c2*((1+x*v)//2)+cq*(1+y*rr))%(2*m))
            require(maxgap(2*m,representatives)==maxgap(2*m,predicted), (a,b,q,n))
            checked += 1
    print(f"Direct ordinary-pentagonal enumeration checked {checked} local root gaps")


def verify_single(p, e, A):
    plan = []
    for a in range(1,A+1):
        d = 2**(a+1)
        for b in range(15):
            s = 2**a * 3**b
            for f in range(e+1):
                q = p**f
                if f and p>s:
                    continue
                m = s*q
                # This independent positive verifier needs only enough choices to cover.
                if m>500000:
                    continue
                upper = m*(1+sigma_from_powers([(2,a),(3,b),(p,f)]))
                if upper<T:
                    continue
                # CRT representatives choose k == 0 mod 3^b in every row.
                # The component at 2^a is from 6k-1 = ±v, cancelling a factor 2.
                coef2 = (3**b*q)*pow(3**(b+1)*q, -1, d)
                coefq = 2*s*pow(12*s, -1, q) if q>1 else 0
                plan.append((2*m,upper,coef2,coefq))
    seen = 0
    for r in range(1,p**e//2+1):
        if r%p == 0:
            continue
        pre = [(period,h,c2,cq*(1+r),cq*(1-r)) for period,h,c2,cq in plan]
        for v in range(1,2**A,2):
            bounds = []
            for period,h,c2,x,y in pre:
                i,j = c2*((1+v)//2), c2*((1-v)//2)
                gap = maxgap(period, [(i+x)%period,(i+y)%period,(j+x)%period,(j+y)%period])
                low = (3*gap**2+1)//2+1
                if low<=h:
                    bounds.append((low,h))
            require(covers(bounds,9*T), (p,e,A,r,v))
            seen += 1
    return seen


def verify_pair(p,q):
    rowgroups = []
    for primes in [(p,), (q,), (p,q)]:
        mod = prod(primes)
        plans = []
        for a in range(1,18):
            for b in range(12):
                s = 2**a*3**b
                if s<primes[0] or (len(primes)==2 and s*primes[0]<primes[1]):
                    continue
                if s*mod>350000:
                    continue
                hi = s*mod*(sigma_from_powers([(2,a),(3,b),*[(w,1) for w in primes]])+1)
                if hi>=T:
                    plans.append((s,hi))
        rowgroups.append((primes,mod,plans))
    for r,t in product(range(1,p//2+1), range(1,q//2+1)):
        root = {p:r, q:t}
        bounds = []
        for primes,mod,plans in rowgroups:
            for s,hi in plans:
                # Direct enumeration of actual roots along k=2*S*i, independently of idempotents.
                points = [i for i in range(mod)
                          if all(((12*s*i-1)**2-root[w]**2) % w == 0 for w in primes)]
                require(len(points)==2**len(primes), (p,q,s,r,t))
                low = 6*s*s*maxgap(mod,points)**2 + 1
                if low<=hi:
                    bounds.append((low,hi))
        require(covers(bounds,4*T), (p,q,r,t))


def main():
    actual_pentagonal_gaps()
    cert = json.loads((ROOT/"certificate.json").read_bytes())
    singles = set()
    finite_blob = (ROOT/"finite-through-ten-billion.json").read_bytes()
    require(sha256(finite_blob).hexdigest() ==
            "f1d16341fa046603a832bd6fb81bebf16bfc29e43d6b463d4d95d2e1ed3ffb7d", "finite source")
    exceptions = json.loads(finite_blob)["exceptions"]
    for item in cert["effective_single_primes"]:
        p = item["prime"]
        singles.add(p)
        done = verify_single(p, item["power"], item["max_a"])
        require(done==item["root_signatures"], (p,done))
        actual = [n for n in exceptions if (24*n+1)%p in {v*v%p for v in range(1,p)}]
        require(actual==item["exact_exceptions"], (p,actual))
        print(f"p={p}: {done} CRT-root signatures passed", flush=True)
    edges = cert["effective_pairs_beyond_singles"]
    for p,q in edges:
        verify_pair(p,q)
        print(f"p={p},q={q}: all discriminant-root pairs passed", flush=True)
    primes = sorted(singles | {p for edge in edges for p in edge})
    def outside(squares):
        return not (squares & singles) and all(not {p,q}<=squares for p,q in edges)
    # Enumerate every Legendre-symbol pattern and count its residue classes.
    weight = 0
    for size in range(len(primes)+1):
        for subset in combinations(primes,size):
            squares = set(subset)
            if outside(squares):
                weight += prod((p-1)//2 if p in squares else (p+1)//2 for p in primes)
    density = Fraction(weight,prod(primes))
    require(str(density)==cert["residue_density_outside_union"], density)
    hit = [n for n in exceptions if not outside(
        {p for p in primes if (24*n+1)%p in {v*v%p for v in range(1,p)}})]
    require(hit==cert["exact_exceptions_on_union"],hit)
    print(f"Complement density {density}; exact exceptions within union {hit}")


if __name__ == "__main__":
    main()
