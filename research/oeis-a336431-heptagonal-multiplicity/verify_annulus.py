"""Verify a finite unconditional tail for Sun's first A336431 conjecture."""
from math import isqrt
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exponents(n):
    require(n>0,'nonpositive scale')
    a=b=0
    while n%2==0:
        n//=2
        a+=1
    while n%5==0:
        n//=5
        b+=1
    require(n==1,'scale has another prime factor')
    return a,b


def check_seed(row):
    B,a,b,lo,hi=row
    base2,base5=exponents(B)
    require(base2>=2 and a>=0 and b>=0 and hi>=lo>1,'invalid seed parameters')
    Q=B*2**a*5**b
    # Every successful real shift is symmetric under z->-z, and 2Q-periodic.
    holes=[(0,Q)]
    candidates=[]
    for i in range(a+1):
        for j in range(b+1):
            q=B*2**i*5**j
            sigma=(2**(base2+i+1)-1)*((5**(base5+j+1)-1)//4)
            candidates.append((q,sigma))
    for q,sigma in sorted(candidates,key=lambda r:abs(r[0]-hi)):
        top=lo-1
        gap=5*hi**2-2*q*(sigma+1)
        bottom=0 if gap<=0 else isqrt((gap+4)//5-1)+2
        if bottom>top:
            continue
        uncovered=[]
        for left,right in holes:
            covered=[]
            for center in range(2*q*((left-top)//(2*q)),right+top+1,2*q):
                covered.extend(((center-top,center-bottom),(center+bottom,center+top)))
            for l,r in sorted(covered):
                if r<left:
                    continue
                if l>right:
                    break
                if left<l:
                    uncovered.append((left,l))
                left=max(left,r)
                if left>=right:
                    break
            if left<right:
                uncovered.append((left,right))
        holes=uncovered
        if not holes:
            return lo,hi
    raise ValueError(f'seed {row} leaves real shifts {holes[:4]}')


def join(intervals):
    require(intervals,'empty interval union')
    intervals=sorted(intervals)
    lo,end=intervals[0]
    for a,b in intervals[1:]:
        require(a<=end,'interval gap')
        end=max(end,b)
    return lo,end


def main():
    data=json.loads(Path(__file__).with_name('annulus-cutoff.json').read_text())
    seeds=[check_seed(r) for r in data['seeds']]
    bases=[join([seeds[i] for i in ids]) for ids in data['bases']]
    lifted=[]
    for t,i in data['lifts']:
        exponents(t)
        l,h=bases[i]
        lifted.append((t*l,t*h))
    l,h=join(lifted)
    R=data['radius']
    require(l<=R and 2*R<=h,'no complete octave')
    print(f'checked {len(seeds)} real-shift bands, {len(bases)} unions, {len(lifted)} smooth dilations')
    print(f'radius >= {R}; all integers n >= {(5*R*R+1)//2} have two representations')


if __name__=='__main__':
    main()
