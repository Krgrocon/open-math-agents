"""Exact collision search for sparse roots in the A136863 digit alphabet."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from math import gcd
from pathlib import Path
import argparse
import json

DIGITS=(1,4,7)
ALLOWED=frozenset("0147")


def consistent(inequalities):
    """Fourier–Motzkin elimination with integral rounding on each derived row."""
    rows=set(inequalities)
    while rows:
        clean=set()
        for row in rows:
            g=reduce(gcd,row[:-1],0)
            if not g:
                if row[-1]<0:return False
            else:
                clean.add(tuple(x//g for x in row))
        if not clean:return True
        dim=len(next(iter(clean)))-1
        def cost(i):
            return sum(r[i]>0 for r in clean)*sum(r[i]<0 for r in clean)
        i=min(range(dim),key=cost)
        pos=[r for r in clean if r[i]>0]
        neg=[r for r in clean if r[i]<0]
        rows={r[:i]+r[i+1:] for r in clean if not r[i]}
        for p in pos:
            for n in neg:
                rows.add(tuple(p[i]*n[j]-n[i]*p[j] for j in range(dim+1) if j!=i))
    return True


def restrict(den,forms,normal):
    """Substitute one rational affine equation, keeping integer free coordinates."""
    i=next(i for i,x in enumerate(normal[:-1]) if x)
    p=normal[i]
    rows=tuple(tuple(p*r[j]-r[i]*normal[j] for j in range(len(r)) if j!=i)
               for r in forms)
    divisor=reduce(gcd,(x for r in rows for x in r),abs(den*p))
    divisor*=1 if p>0 else -1
    return den*p//divisor,tuple(tuple(x//divisor for x in r) for r in rows)


def audit(digits):
    s=len(digits)
    forms=tuple(tuple(int(i==j+1) for j in range(s-1))+(0,) for i in range(s))
    counts=Counter()
    unresolved=[]
    seen=set()
    term_list=[(i,j,digits[i]*digits[j]*(1 if i==j else 2))
               for i in range(s) for j in range(i+1)]

    def visit(den,positions):
        if (den,positions) in seen:return
        if len(seen)<16000:
            seen.add((den,positions))
        counts["nodes"]+=1
        inequalities=[]
        for a,b in zip(positions,positions[1:]):
            row=tuple(v-u for u,v in zip(a,b))
            inequalities.append(row[:-1]+(row[-1]-den,))
        # Every exponent is integral. A common divisor of the free coefficients
        # and the denominator must already divide the constant term.
        if any(r[-1]%reduce(gcd,r[:-1],den) for r in positions) or not consistent(inequalities):
            counts["infeasible"]+=1
            return
        groups=defaultdict(list)
        for i,j,c in term_list:
            t=tuple(x+y for x,y in zip(positions[i],positions[j]))
            groups[t[:-1]].append((t[-1],c))
        choices=[]
        total=sum(digits)**2
        for slope,terms in groups.items():
            base=min(k for k,c in terms)
            if any((k-base)%den for k,c in terms):
                counts["infeasible"]+=1
                return
            value=sum(c*10**((k-base)//den) for k,c in terms)
            bad=next((j for j,d in enumerate(reversed(str(value))) if d not in ALLOWED),None)
            if bad is None:continue
            other=total-sum(c for k,c in terms)
            if not other:
                counts["impossible_square"]+=1
                return
            gap=len(str(other))
            normals=set()
            for v,entries in groups.items():
                if v==slope:continue
                for k,c in entries:
                    for delta in range(1-gap,bad+1):
                        normal=tuple(x-y for x,y in zip(v,slope))+(k-base-delta*den,)
                        g=reduce(gcd,normal[:-1],0)
                        if normal[-1]%g:continue
                        if next(x for x in normal[:-1] if x)<0:g=-g
                        normals.add(tuple(x//g for x in normal))
            choices.append(normals)
        if not choices:
            unresolved.append((den,positions))
            return
        best=min(choices,key=len)
        if not best:counts["no_collision"]+=1
        for normal in sorted(best):
            visit(*restrict(den,positions,normal))
    if digits[-1]==7 or (digits[-1]==4 and digits[-2]!=1):
        counts["leading_decimal_exclusion"]+=1
    elif digits[-1]==4:
        a,b=forms[-2:]
        row=tuple(v-u for u,v in zip(a,b))
        visit(*restrict(1,forms,row[:-1]+(row[-1]-1,)))
    else:
        visit(1,forms)
    return dict(counts),unresolved


def run(s,progress=None):
    totals=Counter()
    remaining=[]
    for rest in product(DIGITS,repeat=s-2):
        ds=(1,7)+rest
        c,unresolved=audit(ds)
        totals.update(c)
        remaining.extend((ds,x) for x in unresolved)
        if progress is not None:
            with progress.open("a",encoding="utf8") as log:
                log.write(json.dumps({"digits":ds,"search":c,"remaining":unresolved})+"\n")
    return {"nonzero_digits":s,"patterns":3**(s-2),"search":dict(totals),"remaining":remaining}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("count",type=int,nargs="+")
    parser.add_argument("--progress",type=Path)
    args=parser.parse_args()
    for count in args.count:
        print(json.dumps(run(count,args.progress)),flush=True)
