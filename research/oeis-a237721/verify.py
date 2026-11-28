"""Pure-Python prime and coverage checker; no primality library or oracle is imported."""
from functools import cache
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path
import json
import zlib

HERE=Path(__file__).resolve().parent


def rows(name):
    with (HERE/name).open('rb') as f:raw=zlib.decompress(f.read())
    for line in raw.splitlines():yield tuple(map(int,line.split()))


SMALL=bytearray(b'\1')*65536
SMALL[:2]=bytes(2)
for d in range(2,256):
    if SMALL[d]:SMALL[d*d::d]=bytes(len(SMALL[d*d::d]))

FACS={xs[0]:list(zip(xs[1::2],xs[2::2])) for xs in rows('generic-factors.txt.zlib')}


def prove(p,F,qs):
    # For each prime q|F, exhibit a^(p−1)=1 mod p but gcd(a^((p−1)/q)−1,p)=1.
    # Hence every prime divisor l of p has F|l−1; F²>p forces p prime.
    if not (F>=2 and F*F>p and (p-1)%F==0):raise ValueError((p,F))
    for q in qs:
        for a in range(2,256):
            b=pow(a,(p-1)//q,p)
            if b!=1 and gcd(b-1,p)==1 and pow(b,q,p)==1:break
        else:raise ValueError(('order witness missing',p,F,q))


@cache
def full(p):
    if p<65536:
        if not (2<=p and SMALL[p]):raise ValueError(p)
        return
    fs=FACS[p]
    if any(q>=p or e<=0 for q,e in fs) or prod(q**e for q,e in fs)!=p-1:raise ValueError(p)
    for q,_ in fs:full(q)
    prove(p,p-1,[q for q,_ in fs])


def check(p,F):
    if not F:full(p);return
    v=F;div=[]
    for q in [2,3]:
        if v%q==0:div.append(q)
        while v%q==0:v//=q
    if v!=1:raise ValueError(F)
    prove(p,F,div)


def cubert(n):
    low=0;hi=1<<((n.bit_length()+2)//3)
    while hi-low>1:
        m=(hi+low)//2
        if m**3<=n:low=m
        else:hi=m
    return hi if hi**3<=n else low


def replay():
    for n in range(18):
        a=sum(1 for p in range(2,n+1) if SMALL[p] and isqrt(isqrt(n-p))**2==isqrt(n-p))
        if (a==1)!=(n in (2,9,10,11,12,15,16,17)) or (n>1 and a==0):raise ValueError(n)
    n=18; ns=0
    for p,t,q,s in rows('small-net.txt.zlib'):
        for r in (p,q):
            if any(r%d==0 for d in range(2,isqrt(r)+1)) or r<2:raise ValueError(r)
        a=p+t**4;b=q+s**4
        if p==q or max(a,b)>n or min(a+2*t*t,b+2*s*s)<n:raise ValueError(n)
        n=min(a+2*t*t,b+2*s*s)+1;ns+=1
    if n<33**4:raise ValueError(n)
    u=4*32**3;count=0
    for p,F,q,G in rows('large-net.txt.zlib'):
        check(p,F);check(q,G); b=cubert(u//9)
        if not p<q<=u or min(p,q)+2*b*b<u:raise ValueError((u,p,q))
        u=min(p,q)+2*b*b+1;count+=1
    target=(32768+1)**4-(32768-1)**4-1
    if u<=target:raise ValueError(u)
    ans={'small_rows':ns,'small_last':n-1,'large_rows':count,'large_last':u-1,'required':target,
         'sha256':{name:sha256((HERE/name).read_bytes()).hexdigest() for name in ['small-net.txt.zlib','large-net.txt.zlib','generic-factors.txt.zlib']}}
    print(json.dumps(ans,indent=2)); (HERE/'independent-replay.json').write_text(json.dumps(ans,indent=2)+'\n')


if __name__=='__main__':replay()
