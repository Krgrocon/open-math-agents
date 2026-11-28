"""Exact affine configurations from a cyclic two-factor on anchor secants."""
from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path
from random import Random
import argparse
import json

import numpy as np

MOD = 1000003


def cross(a,b):
    x=a[1]*b[2]-a[2]*b[1]
    y=a[2]*b[0]-a[0]*b[2]
    z=a[0]*b[1]-a[1]*b[0]
    g=gcd(gcd(x,y),z)
    assert g
    if next(e for e in (x,y,z) if e) < 0:
        g=-g
    return x//g,y//g,z//g


def next_edge(edge, b):
    i,j=edge
    delta=2 if (j-i) in (1,b-1) else 1
    return tuple(sorted(((i+delta)%b,(j+delta)%b)))


def full_rank(points,b):
    # Nonzero pivots modulo a prime certify nonzero determinant over Q.
    assert all(MOD%d for d in range(2,isqrt(MOD)+1))
    if not all(p[2]%MOD for p in points):
        return False
    affine=[(x*pow(z,-1,MOD)%MOD,y*pow(z,-1,MOD)%MOD) for x,y,z in points]
    pairs=[(u,k-u) for k in range(b) for u in range(k+1)]
    M=np.array([[pow(x,u,MOD)*pow(y,v,MOD)%MOD for u,v in pairs] for x,y in affine],dtype=np.int64)
    assert M.shape==(len(points),len(points))
    for i in range(len(points)):
        nonzero=np.flatnonzero(M[i:,i])
        if not len(nonzero):
            return False
        k=i+int(nonzero[0])
        if k!=i:
            M[[i,k]]=M[[k,i]]
        factors=M[i+1:,i]*pow(int(M[i,i]),-1,MOD)%MOD
        M[i+1:,i:]=(M[i+1:,i:]-factors[:,None]*M[i,i:])%MOD
    return True


def verify(anchors):
    b=len(anchors)
    edges=list(combinations(range(b),2))
    anchor_lines={e:cross(anchors[e[0]],anchors[e[1]]) for e in edges}
    successors=[next_edge(e,b) for e in edges]
    assert set(successors)==set(edges) and all(set(e).isdisjoint(f) for e,f in zip(edges,successors))
    assert all(next_edge(f,b)!=e for e,f in zip(edges,successors))
    extra=[cross(anchor_lines[e],anchor_lines[f]) for e,f in zip(edges,successors)]
    if any(not q[2] for q in extra):
        return
    points=anchors+extra
    if len(set(points))!=comb(b+1,2):
        return
    counts=Counter(cross(x,y) for x,y in combinations(points,2))
    if set(counts.values())-{1,6} or {k for k,v in counts.items() if v==6} != set(anchor_lines.values()):
        return
    hist={k:sum(n==comb(k,2) for n in counts.values()) for k in (2,3,4)}
    assert hist[4]==comb(b,2) and sum(comb(k,2)*v for k,v in hist.items())==comb(len(points),2)
    return dict(anchors=anchors,b=b,points=len(points),lines=hist,unisolvent=full_rank(points,b))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('b',type=int,nargs='+')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    records=[]
    for b in args.b:
        for seed in range(4):
            rng=Random(1024331*b+seed)
            anchors=[(rng.randrange(1,1000000),rng.randrange(1,1000000),1) for _ in range(b)]
            result=verify(anchors)
            if result and result['unisolvent']:
                break
        if result is None or not result['unisolvent']:
            raise ValueError(f'No verified unisolvent incidence example for {b}')
        result['seed']=seed
        print(b,result['points'],result['lines'],result['unisolvent'],flush=True)
        records.append(result)
        args.out.write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    main()
