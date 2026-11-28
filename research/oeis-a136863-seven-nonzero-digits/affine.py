"""Exact bounded affine-collision search for the 27 remaining seven-digit patterns."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from math import gcd, prod
from pathlib import Path
import argparse
import json
import sys
from time import monotonic

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from sparse import restrict

D=(0,1,4,7)
POW=[10**i for i in range(1600)]
ALLOWED=frozenset('0147')


def extrema(row, bounds):
    lo=hi=row[-1]
    for a,(l,u) in zip(row,bounds):
        if a>=0:
            lo+=a*l; hi+=a*u
        else:
            lo+=a*u; hi+=a*l
    return lo,hi


def propagate(div, coords, bounds, cap, gap):
    rows=[]
    for i,(x,y) in enumerate(zip(coords,coords[1:])):
        r=tuple(b-a for a,b in zip(x,y))
        rows.append(r[:-1]+(r[-1]-div*(gap if i==len(coords)-2 else 1),))
    last=coords[-1]
    rows.append(tuple(-v for v in last[:-1])+(cap*div-last[-1],))
    bounds=list(bounds)
    for _ in range(8):
        changed=False
        for r in rows:
            _,maximum=extrema(r,bounds)
            if maximum<0:return None
            for j,c in enumerate(r[:-1]):
                lo,hi=bounds[j]
                if c>0 and (newlo:=hi-maximum//c)>lo:
                    bounds[j]=(newlo,hi); changed=True
                if c<0 and (newhi:=lo+maximum//(-c))<hi:
                    bounds[j]=(lo,newhi); changed=True
        if not changed:break
    return tuple(bounds)


def audit(middle,cap=768):
    return solve((1,7,*middle,7,1),cap,37,D)


def solve(digits,cap,gap,alphabet):
    allowed=frozenset(map(str,alphabet))
    pairs=[(i,j,(1 if i==j else 2)*d*digits[j]) for i,d in enumerate(digits) for j in range(i+1)]
    weight=sum(digits)**2
    counts=Counter(); witnesses=[]; cache=set()
    coords=tuple(tuple(int(i==j+1) for j in range(len(digits)-1))+(0,) for i in range(len(digits)))

    def exact(div,rows,bounds):
        for t in product(*(range(l,u+1) for l,u in bounds)):
            xs=[sum(c*x for c,x in zip(r,t))+r[-1] for r in rows]
            if any(v%div for v in xs):continue
            xs=[v//div for v in xs]
            if xs[-1]>cap or xs[0]!=0 or any(l>=u for l,u in zip(xs,xs[1:])) or xs[-1]-xs[-2]<gap:continue
            counts['concrete']+=1
            n=sum(d*POW[x] for x,d in zip(xs,digits))
            if all(c in allowed for c in str(n*n)):witnesses.append(xs)

    def visit(div,rows,inherited):
        key=(div,rows)
        if key in cache:return
        if len(cache)<60000:cache.add(key)
        counts['nodes']+=1
        if any(r[-1]%reduce(gcd,r[:-1],div) for r in rows):return
        bounds=propagate(div,rows,inherited,cap,gap)
        if bounds is None:return
        if prod(hi-lo+1 for lo,hi in bounds)<=36:
            exact(div,rows,bounds);return
        groups=defaultdict(list)
        for i,j,c in pairs:
            t=tuple(a+b for a,b in zip(rows[i],rows[j]))
            groups[t[:-1]].append((t[-1],c))
        best=None
        for s,terms in groups.items():
            base=min(k for k,_ in terms)
            if any((k-base)%div or (k-base)//div>2*cap for k,_ in terms):return
            v=sum(c*POW[(k-base)//div] for k,c in terms)
            other=weight-sum(c for _,c in terms)
            digits_v=str(v)[::-1]
            for j,ch in enumerate(digits_v):
                if ch in allowed:continue
                if not other:return
                d=int(ch)
                next_d=next(u for u in (*alphabet,10) if u>d)
                correction=(next_d-d)*POW[j] - v%POW[j]
                width=0
                while other*POW[j]>=correction*10**(width+1):width+=1
                # A term from a different slope must begin at b-width,...,b.
                candidates=set()
                b=base+j*div
                for s2,ts in groups.items():
                    if s2==s:continue
                    normal=tuple(x-y for x,y in zip(s2,s));g=reduce(gcd,normal,0)
                    first=next(x for x in normal if x)
                    if first<0:g=-g
                    direction=tuple(x//g for x in normal)
                    l,u=extrema(normal+(0,),bounds)
                    for k,_ in ts:
                        for delta in range(-width,1):
                            rhs=b+delta*div-k
                            if l<=rhs<=u and rhs%g==0:
                                candidates.add(direction+(-rhs//g,))
                if not candidates:return
                if best is None or len(candidates)<len(best):best=candidates
                if len(best)==1:break
            if best is not None and len(best)==1:break
        if best is None:
            exact(div,rows,bounds);return
        for normal in sorted(best):
            i=next(j for j,a in enumerate(normal[:-1]) if a)
            visit(*restrict(div,rows,normal),bounds[:i]+bounds[i+1:])

    visit(1,coords,((1,cap),)*(len(digits)-1))
    return {'digits':digits,'cap':cap,'counts':dict(counts),'solutions':witnesses}


if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('pattern');arg.add_argument('--cap',type=int,default=768)
    args=arg.parse_args();start=monotonic()
    assert len(args.pattern)==3 and all(c in '147' for c in args.pattern)
    print(json.dumps({**audit(tuple(map(int,args.pattern)),args.cap),'seconds':round(monotonic()-start,2)}),flush=True)
