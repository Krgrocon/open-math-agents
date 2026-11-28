"""Enumerate simultaneous first-digit conditions inside equal-slope square columns."""
from collections import defaultdict,Counter
from functools import reduce
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sparse import consistent,restrict


def tests(row):
    units=row['units'];xs=row['slopes'];n=len(units)
    groups=defaultdict(list)
    for i in range(n):
        for j in range(i,n):
            slope=tuple(x+y for x,y in zip(xs[i],xs[j]))
            groups[slope].append((i,j,units[i]*units[j]*(1 if i==j else 2)))
    # Rows with a two-dimensional slope space may acquire new equalities of
    # square exponents on a subspace. This procedure handles fixed slopes.
    G=[g for g in groups.values() if len(g)>1]
    choices=[]
    nvar=n-1
    for g in G:
        exps=[tuple(int(a==i)+int(a==j) for a in range(1,n)) for i,j,c in g]
        branches=[]
        for mask in range(1,1<<len(g)):
            if sum(c for i,(_,_,c) in enumerate(g) if mask>>i&1)%10 not in (0,1,4,7):continue
            anchor=next(i for i in range(len(g)) if mask>>i&1)
            rows=set()
            for i,v in enumerate(exps):
                if i==anchor:continue
                diff=tuple(x-y for x,y in zip(v,exps[anchor]))
                if mask>>i&1:
                    rows.add(diff+(0,));rows.add(tuple(-x for x in diff)+(0,))
                else:rows.add(diff+(-1,))
            branches.append(rows)
        choices.append(branches)
    choices.sort(key=len)
    visited=0
    def go(k,rs):
        nonlocal visited
        visited+=1
        if k==len(choices):return True
        for new in choices[k]:
            both=rs|new
            if consistent(both) and go(k+1,both):return True
        return False
    accepted=go(0,set())
    return 'possible' if accepted else 'excluded',visited


def main():
    d=Path(__file__).resolve().parent
    data=json.loads((d/'slopes.json').read_bytes());stats=Counter();accepted=[]
    full=[]
    for row in data:
        full.append(row)
        xs=tuple(map(tuple,row['slopes']))
        if len(xs[0])<=2:continue
        assert len(xs[0])==3
        vals={tuple(x+y for x,y in zip(xs[i],xs[j])) for i in range(len(xs)) for j in range(i,len(xs))}
        specials=set()
        for v,w in combinations(vals,2):
            diff=tuple(x-y for x,y in zip(v,w))
            den,ys=restrict(row['denominator'],xs,diff)
            diffs=[ys[i+1][0]-ys[i][0] for i in range(len(ys)-1)]
            if all(t>0 for t in diffs) or all(t<0 for t in diffs):
                specials.add((den,ys))
        for den,ys in specials:full.append(dict(units=row['units'],slopes=ys,denominator=den))
    for row in full:
        status,n=tests(row)
        stats[len(row['units']),status]+=1
        if status!='excluded':accepted.append(row)
    print(stats)
    (d/'unit-survivors.json').write_text(json.dumps(accepted,separators=(',',':'))+'\n')

if __name__=='__main__':main()
