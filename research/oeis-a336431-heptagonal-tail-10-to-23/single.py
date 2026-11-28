"""Integer-only all-shift annular coverage, lifting the master period fivefold."""
from math import isqrt
import sys


def subtract(holes,q,inner,outer):
    ranges=[(-outer,outer)] if not inner else [(-outer,-inner),(inner,outer)]
    period=2*q
    kept=[]
    for lo,hi in holes:
        parts=[]
        for a,b in ranges:
            first=-((b-lo)//period)
            last=(hi-a)//period
            for j in range(first,last+1):
                center=j*period
                parts.append((max(lo,center+a),min(hi,center+b)))
        start=lo
        for left,right in sorted(parts):
            if start<left:kept.append((start,left))
            start=max(start,right)
        if start<hi:kept.append((start,hi))
    return kept


def bank(lo,hi,max_two,max_five,limit=10000):
    if not (1<lo<=hi and max_two>=2 and max_five>=0):
        raise ValueError("invalid seed")
    period=2**(max_two+1)
    holes=[(0,period)]
    outer=lo-1
    for f in range(max_five+1):
        if f:
            holes=[(l+j*period,r+j*period) for j in range(5) for l,r in holes]
            period*=5
        mods=[]
        for e in range(2,max_two+1):
            q=2**e*5**f
            sigma=(2**(e+1)-1)*((5**(f+1)-1)//4)
            gap=5*hi**2-2*q*(sigma+1)
            inner=0 if gap<=0 else (3+isqrt(9+20*gap))//10
            if 5*inner*inner-3*inner<gap:
                inner+=1
            if inner<=outer:
                mods.append((abs(q-hi),q,inner))
        for _,q,inner in sorted(mods):
            holes=subtract(holes,q,inner,outer)
            if not holes:
                return f
        if len(holes)>limit:
            return None
    return None


if __name__=='__main__':
    import json
    from time import perf_counter
    start=perf_counter()
    lo,hi=map(int,sys.argv[1:3])
    a=int(sys.argv[3]) if len(sys.argv)>3 else lo.bit_length()
    f=int(sys.argv[4]) if len(sys.argv)>4 else (lo.bit_length()*43)//100+3
    print(json.dumps({"lo":lo,"hi":hi,"a":a,"last":bank(lo,hi,a,f),"runtime":perf_counter()-start}))
