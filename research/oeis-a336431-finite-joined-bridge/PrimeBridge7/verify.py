"""Check seven nonzero-square A336431 classes using translation on whole circles."""
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json

PRIMES=(41,43,47,53,59,61,67)


def require(test, message):
    if not test:raise ValueError(message)


def factor25(value):
    require(value>0,'invalid modulus')
    a=b=0
    while value%2==0:a+=1;value//=2
    while value%5==0:b+=1;value//=5
    require(value==1,'unexpected prime divisor')
    return a,b


def merged(intervals):
    result=[]
    for x,y in sorted(intervals):
        if result and x<=result[-1][1]:result[-1][1]=max(result[-1][1],y)
        else:result.append([x,y])
    return result


def holes(p,B,a,b,lo,hi):
    i0,j0=factor25(B)
    require(i0>=2 and a>=0 and b>=0,'invalid exponents')
    require(p<=(2**(i0+1)-1)*((5**(j0+1)-1)//4)+1,'cannot adjoin prime')
    core=B*2**a*5**b
    Q=core*p
    cells=[(0,Q)]
    candidates=[]
    for i in range(a+1):
        for j in range(b+1):
            m=B*2**i*5**j
            sigma=(2**(i+i0+1)-1)*((5**(j+j0+1)-1)//4)
            candidates.extend(((m,sigma),(p*m,(p+1)*sigma)))
    for m,sigma in sorted(candidates,key=lambda item:abs(hi-item[0])):
        gap=5*hi**2-2*m*(sigma+1)
        lower=0 if gap<=0 else 2+isqrt((gap+4)//5-1)
        upper=lo-1
        if upper<lower:continue
        missing=[]
        for left,right in cells:
            arcs=[]
            for u,v in ((lower,upper),(-upper,-lower)):
                first=-((v-left)//(2*m));last=(right-u)//(2*m)
                arcs.extend((u+2*m*h,v+2*m*h) for h in range(first,last+1))
            start=left
            for u,v in merged(arcs):
                if u>start:missing.append((start,u))
                start=max(start,v)
                if start>=right:break
            if start<right:missing.append((start,right))
        cells=missing
        if not cells:break
    period=2*Q
    return 2*core,merged(cells+[(period-r,period-l) for l,r in cells])


def misses_shift(cells,period,shift):
    # The original points lie in [0,period]. Two translates cover wraparound;
    # shift is strictly between 0 and the period. All endpoint tests are closed.
    shifted=merged([(l+v,r+v) for v in (shift-period,shift) for l,r in cells])
    i=j=0
    while i<len(cells) and j<len(shifted):
        x,y=cells[i];u,v=shifted[j]
        if y<u:i+=1
        elif v<x:j+=1
        else:return False
    return True


def main():
    data=json.loads(Path(__file__).with_name('bands.json').read_bytes())
    require(sorted(map(int,data))==list(PRIMES),'wrong prime list')
    wheel=json.loads(Path(__file__).with_name('wheel.json').read_bytes())
    first=(3,7,11,13,17,19,23,29,31,37)
    require(sorted(map(int,wheel))==sorted(first+PRIMES),'wheel moduli')
    for p in first+PRIMES:
        residues={k*k%p for k in range(0 if p in first else 1,p)}
        require(wheel[str(p)]=={'square_zero_allowed':p in first,
                'covered_n_residues':[n for n in range(p) if (40*n+9)%p in residues]},'wheel residues')
    singleton_list=(1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,170,179,182,
                    185,191,206,296,362,383,425,437,674,1340,1622,2273,2558,3167,5591)
    require([n for n in singleton_list if all(n%p not in wheel[str(p)]['covered_n_residues']
            for p in PRIMES)]==[2558],'seven-prime singleton intersection')
    count=phases=0
    for p in PRIMES:
        require(all(p%d for d in range(2,isqrt(p)+1)),'composite modulus')
        end=62500
        for lo,hi,banks in data[str(p)]:
            require(1<lo<=end<hi,'gap between radial bands')
            want=set(range(1,(p+1)//2))
            for B,a,b in banks:
                coreperiod,bad=holes(p,B,a,b,lo,hi)
                circle=p*coreperiod
                inv=pow(5*coreperiod,-1,p)
                for r in sorted(want):
                    shift=((r*inv)%p)*coreperiod
                    if misses_shift(bad,circle,shift):want.remove(r)
            require(not want,(p,lo,hi,want))
            end=hi;count+=1;phases+=(p-1)//2
        require(end>=125000,'one octave was not covered')
    complement=prod(Fraction(p+1,2*p) for p in PRIMES)
    original=Fraction(1166400,3212440751)
    joint=1-original*complement
    require(joint==Fraction(6455141859349425757,6455162810879409757),'combined density')
    print(f'checked {len(PRIMES)} primes, {count} bands and {phases} root phases')
    print(f'seven-prime density {1-complement}; combined seventeen-prime density {joint} = {float(joint):.12%}')


if __name__=='__main__':main()
