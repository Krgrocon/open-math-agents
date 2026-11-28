"""Necessary equal-slope collisions among the decimal blocks of a sparse square."""
import itertools
import json
import sys
from math import gcd
from functools import reduce
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sparse import consistent, restrict


def analyze(units):
    n=len(units)
    initial=tuple(tuple(int(i==j+1) for j in range(n-1))+(0,) for i in range(n))
    pairs=[(i,j,units[i]*units[j]*(1 if i==j else 2)) for i in range(n) for j in range(i,n)]
    seen=set(); leaves=set()
    def visit(den,xs):
        state=(den,xs)
        if state in seen:return
        seen.add(state)
        ineq=[]
        for a,b in zip(xs,xs[1:]):
            diff=tuple(y-x for x,y in zip(a,b))
            ineq.append(diff[:-1]+(-den,))
        if not consistent(ineq):return
        vals=[tuple(x+y for x,y in zip(xs[i],xs[j])) for i,j,c in pairs]
        options=[]
        for q,(i,j,c) in enumerate(pairs):
            if c%10 in (0,1,4,7) or vals.count(vals[q])>1:continue
            branches=set()
            for s,(a,b,_) in enumerate(pairs):
                if not ((i<a and b<j) or (a<i and j<b)):continue
                v=tuple(x-y for x,y in zip(vals[q],vals[s]))
                g=reduce(gcd,v,0)
                if not g:continue
                if next(x for x in v if x)<0:g=-g
                branches.add(tuple(x//g for x in v))
            options.append(branches)
        if not options:
            leaves.add(state)
            return
        for row in min(options,key=len):visit(*restrict(den,xs,row))
    visit(1,initial)
    return len(seen),leaves


def main():
    records=[]
    for n in range(2,8):
        total=0;allleaves=set()
        for middle in itertools.product((1,4,7),repeat=n-2):
            units=(1,*middle,1)
            nodes,leaves=analyze(units);total+=nodes
            for den,xs in sorted(leaves):
                allleaves.add((den,xs))
                records.append(dict(units=units,denominator=den,slopes=xs))
        print(n,total,len(allleaves),sum(len(r['units'])==n for r in records))
    Path(__file__).with_name('slopes.json').write_text(json.dumps(records,separators=(',',':'))+'\n')


if __name__=='__main__':main()
