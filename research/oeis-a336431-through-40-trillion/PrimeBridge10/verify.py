"""Replay ten complete infinite residue-family classifications for OEIS A336431."""
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json


def smooth(n):
    a=b=0
    while n%2==0:
        n//=2;a+=1
    while n%5==0:
        n//=5;b+=1
    if n!=1:raise ValueError('invalid smooth modulus')
    return a,b


def check_bank(p,e,B,a,b,lo,hi):
    a0,b0=smooth(B)
    if a0<2 or p>=(2**(a0+1)-1)*((5**(b0+1)-1)//4)+2:
        return False
    Q=B*2**a*5**b*p**e
    holes=[(0,Q)]
    ms=[]
    for i in range(a+1):
        for j in range(b+1):
            for h in range(e+1):
                q=B*2**i*5**j*p**h
                sigma=(2**(a0+i+1)-1)*((5**(b0+j+1)-1)//4)*((p**(h+1)-1)//(p-1))
                ms.append((q,sigma))
    for q,sig in sorted(ms,key=lambda p:abs(p[0]-hi)):
        t=lo-1; gap=5*hi**2-2*q*(sig+1)
        s=0 if gap<=0 else isqrt((gap+4)//5-1)+2
        if s>t:continue
        rest=[]
        for l,r in holes:
            spans=[]
            for c in range(2*q*((l-t)//(2*q)),r+t+1,2*q):
                spans.extend(((c-t,c-s),(c+s,c+t)))
            for x,y in sorted(spans):
                if y<l:continue
                if x>r:break
                if x>l:rest.append((l,x))
                l=max(l,y)
                if l>=r:break
            if l<r:rest.append((l,r))
        holes=rest
        if not holes:return True
    return False


PRIMES = (3,7,11,13,17,19,23,29,31,37)
SINGLETONS = (1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,170,179,182,185,191,206,296,362,383,425,437,674,1340,1622,2273,2558,3167,5591)


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    cert=json.loads(Path(__file__).with_name("bands.json").read_text(encoding="utf-8"))
    require(list(map(int,cert))==list(PRIMES),"unexpected list of primes")
    count=0
    for p in PRIMES:
        require(all(p%d for d in range(2,isqrt(p)+1)),"modulus is not prime")
        end=62500
        for B,a,b,l,h in cert[str(p)]:
            require(B>0 and a>=0 and b>=0 and 1<l<=end<h, "radial interval gap")
            require(check_bank(p,1,B,a,b,l,h), (p,B,a,b,l,h))
            end=h; count+=1
        require(end>=125000, "incomplete radial octave")
    missed=prod(Fraction(p-1,2*p) for p in PRIMES)
    require(missed==Fraction(1166400,3212440751),"density mismatch")
    require(len(SINGLETONS)==39 and len(set(SINGLETONS))==39,"singleton count")
    require(all(any(pow((40*n+9)%p,(p-1)//2,p)!=p-1 for p in PRIMES) for n in SINGLETONS),"missed a listed singleton")
    print(f"{len(PRIMES)} primes; {count} real radial bands; unconditional tail from n=9765625000 on this union")
    print(f"exact complement density {missed}; covered density {1-missed} = {float(1-missed):.12%}")
    print("all 39 published singleton inputs belong to the certified union")


if __name__=='__main__':
    main()
