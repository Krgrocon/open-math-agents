"""An independent two-prime interval certificate for the finite quartic-root range."""
from bisect import bisect_right
from collections import Counter
from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import zlib

from flint import fmpz

DIR=Path(__file__).resolve().parent
START=4*32**3
TOP_T=2**15
END=(TOP_T+1)**4-(TOP_T-1)**4-1


def root3(n):
    a=int(n**(1/3))
    while (a+1)**3<=n:a+=1
    while a**3>n:a-=1
    return a


def writez(path, lines):
    raw=''.join(lines).encode('ascii')
    path.write_bytes(zlib.compress(raw,9))
    return sha256(raw).hexdigest()


def small():
    cap=33**4-1
    ok=bytearray(b'\1')*(cap+1);ok[:2]=b'\0\0'
    for p in range(2,isqrt(cap)+1):
        if ok[p]:ok[p*p::p]=bytes((cap-p*p)//p+1)
    ps=[p for p,b in enumerate(ok) if b]
    low=[sum(1 for p in ps[:bisect_right(ps,n)] if isqrt(isqrt(n-p))**2==isqrt(n-p)) for n in range(18)]
    assert [n for n,a in enumerate(low) if a==1]==[2,9,10,11,12,15,16,17]
    assert all(low[n]>=1 for n in range(2,18))
    out=[]; n=18
    while n<=cap:
        choices=[]
        for t in range(isqrt(isqrt(n))+1):
            x=n-t**4; index=bisect_right(ps,x)
            for p in ps[max(0,index-2):index]:
                e=p+t**4+2*t*t
                if e>=n:choices.append((e,p,t))
        choices.sort(reverse=True); a=choices[0]; b=next(c for c in choices if c[1]!=a[1]);
        out.append(f'{a[1]} {a[2]} {b[1]} {b[2]}\n'); n=min(a[0],b[0])+1
    return len(out),writez(DIR/'small-net.txt.zlib',out),low


def smooth_steps(u):
    root=isqrt(u)
    for a in (1,3,9,27,81,243,729,2187):
        if a>root:break
        F=a<<(root//a).bit_length()
        assert F>root
        yield F


def find_two(u,r):
    got={}
    # Prefer prime moduli with a known 2,3-smooth factor of p-1 greater than sqrt(p).
    lo=u-r//8
    for F in smooth_steps(u):
        for p in range(u-(u-1)%F,lo-1,-F):
            if p not in got and fmpz(p).is_prime():
                got[p]=F
                if len(got)==2:return sorted(got.items())
    p=u-1+u%2
    while len(got)<2:
        if p not in got and fmpz(p).is_prime():got[p]=0
        p-=2
    return sorted(got.items())


def big(cap):
    u=START; rows=[];counts=Counter()
    while u<=cap:
        b=root3(u//9);r=2*b*b
        (p,F),(q,G)=find_two(u,r)
        assert p<q<=u and p+r>=u
        rows.append(f'{p} {F} {q} {G}\n')
        for f in (F,G):counts['generic' if f==0 else 'Proth' if f&(f-1)==0 else 'two_three_smooth']+=1
        u=p+r+1
    digest=writez(DIR/'large-net.txt.zlib',rows)
    return {'rows':len(rows),'last':u-1,'start':START,'required_last':cap,'plain_sha256':digest,'primes':dict(counts)}


if __name__=='__main__':
    s=small();print('small',s,flush=True)
    res=big(END);res['small_rows']=s[0];res['small_plain_sha256']=s[1];res['a_up_to_17']=s[2]
    (DIR/'net-summary.json').write_text(json.dumps(res,indent=2)+'\n');print(res,flush=True)
