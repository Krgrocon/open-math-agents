"""Construct uniform interval certificates for two ordinary hexagonal or decagonal numbers."""
from functools import lru_cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


def polygon(s,k):
    return k*((s-2)*k-(s-4))//2


@lru_cache(None)
def sigma(x):
    return sum(i for i in range(1,x+1) if x%i==0)


@lru_cache(None)
def gap(s,c):
    # For any n mod c and any dyadic scale, choose a small first index j.
    image=[polygon(s,j)%c for j in range(c)]
    fibers=[[i for i in range(c) if image[i]==t] for t in range(c)]
    worst=0
    unit=1%c
    while True:
        gaps=[]
        for fiber in fibers:
            points=sorted(k*unit%c for k in fiber)
            gaps.append(max((y-x for x,y in zip(points,points[1:]+[points[0]+c])),default=c+1) if points else c+1)
        worst=max(worst,max(min(gaps[(n-j)%c] for j in image) for n in range(c)))
        unit=unit*2%c
        if unit==1%c: break
    return worst


def all_rows(s):
    rows=[]
    for c in (1,3,5,7,9,11,13,15,17,19,21,25,27,33,35,39,45,51,55,63,65,75,77,85,91,99,105):
        g=gap(s,c)
        if g>c: continue
        for a in range(1,13):
            u=2**a
            prefix=u
            rest=c
            for p in range(3,c+1,2):
                while rest%p==0 and p<=prefix+1:
                    rest//=p
                    prefix*=p
            if rest!=1: continue
            m=u*c
            low=(s-2)//2*(u*g)**2+polygon(s,c-1)+1
            high=m*((2*u-1)*sigma(c)+1)
            if low<=high:
                rows.append(dict(c=c,a=a,g=g,low=low,high=high))
    return rows


def certificate(s):
    rows=all_rows(s)
    for start in sorted({r['low'] for r in rows}):
        cursor=start
        cover=[]
        while cursor<=4*start:
            choice=max((r for r in rows if r['low']<=cursor<=r['high']),key=lambda r:r['high'],default=None)
            if choice is None: break
            cover.append(choice)
            cursor=choice['high']+1
        if cursor>4*start:
            return start,cover
    raise ValueError('A numerical cover is missing')


def finite(s,limit):
    # 2^e followed by any number of 3 factors is practical for e>=1.
    digits=bytearray((limit+8)//8)
    for e in range(limit.bit_length()):
        u=2**e
        power=1
        while u*power<=limit:
            m=u*power
            sig=(2*u-1)*((3*power-1)//2)
            for j in range(1,min(sig+1,limit//m)+1):
                n=m*j
                digits[n//8] |= 1<<(n%8)
            if e==0:break
            power*=3
    practical=int.from_bytes(digits,'little')
    mask=(1<<(limit+1))-1
    values=[]
    j=0
    while polygon(s,j)<=limit:
        values.append(polygon(s,j))
        j+=1
    once=0
    for value in values:
        once |= (practical<<value)&mask
    twice=0
    for i,value in enumerate(values):
        twice |= (once<<value)&mask
        if twice==mask-1:
            return dict(limit=limit,certified_practical=practical.bit_count(),first_indices=len(values),second_indices=i+1)
    raise ValueError(('Missing finite values',s,(mask-1-twice).bit_count()))


def main():
    records={}
    for s in (6,10):
        start,cert=certificate(s)
        records[str(s)]={'seed':start,'rows':cert,'finite':finite(s,start)}
    payload=(json.dumps(records,indent=2)+'\n').encode()
    here=Path(__file__).resolve().parent/'certificate.json'
    import sys
    if sys.argv[1:]==['--write']: here.write_bytes(payload)
    else: assert here.read_bytes()==payload
    for s,rec in records.items(): print(s,rec)
    print(sha256(payload).hexdigest())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()
