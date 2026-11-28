"""Independent extension of the frozen 7/13 certificate by a 2-adic signature modulo 32."""
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import FINITE, FINITE_HASH, LIMIT, G, check, cover, crt, endpoint, roots, sha256, small_squares


def rows(v0, r):
    result=[]
    for a in range(1,24):
        v=1<<a
        for b in range(14):
            w=5**b
            if a<2 and b: continue
            B=v*w
            if 17*B>2*isqrt(25*LIMIT): break
            sb=(2*v-1)*((5*w-1)//4)
            if 17>sb+1:continue
            P=17
            while B*P<=2*isqrt(25*LIMIT):
                M=B*P
                odd=r*pow(10*B,-1,17)%17
                mod=min(2*v,32)
                dyadic=v0*pow(5*w*P,-1,mod)%mod
                J=max(2*B*min(odd,17-odd),w*P*min(dyadic,mod-dyadic))
                H=(2*M-J+1)//2
                lo=endpoint(H); hi=M*(sb*((17*P-1)//16)+1)
                if lo<=hi:result.append((lo,hi,a,w,P,H))
                P*=17
    return sorted(result)


def orbit(start):
    ys=set(); x=start
    while x not in ys:
        ys.add(x);v,r=x;v=5*v%32;r=5*r%17;x=(min(v,32-v),min(r,17-r))
    return ys


def admissible_n(n,v,r):
    return (40*n+9-v*v)%64==0 and (40*n+9-r*r)%17==0


def check_actual(v0,r,row):
    lo,hi,a,w,P,H=row;v=1<<a;B=v*w;M=B*P
    nc=next(n for n in range(136) if admissible_n(n,v0,r))
    for mid in (lo,(lo+hi)//2,hi):
        n=mid+(nc-mid)%136
        if n>hi:n-=136
        check(lo<=n<=hi,("short test row",lo,hi))
        ks=set()
        for x in roots(n,2,2*v):
            for z in roots(n,5,w):
                y=crt(x,2*v,z,w)
                for t in roots(n,17,P):
                    k=crt(y,2*B,t,P)
                    k=k if k<=M else k-2*M
                    if abs(k)<=H and n>G(k) and (n-G(k))%M==0:
                        ks.add(k)
        check(len(ks)>=2,("actual CRT roots",v0,r,n,M,H))


def main():
    bysig={}
    for v in range(1,16,2):
        for r in range(1,9):
            cand=rows(v,r); cursor=LIMIT
            for l,u,*_ in cand:
                if l>cursor:break
                cursor=max(cursor,u+1)
            if cursor>25*LIMIT:bysig[(v,r)]=cover(cand,LIMIT,5)
    good={x for x in bysig if orbit(x)<=bysig.keys()}
    check(len(good)==56,"56 signatures")
    nc={n for n in range(136) if any(admissible_n(n,*x) for x in good)}
    excluded={n for n in range(136) if pow((40*n+9)%17,8,17)==1 and n not in nc}
    check(len(nc)==56 and excluded=={18,19,21,30,48,63,68,129},("classes",excluded))
    count=0
    for x in good:
        for row in bysig[x]:
            check_actual(*x,row);count+=3
    data=FINITE.read_bytes();check(sha256(data).hexdigest()==FINITE_HASH,"finite digest")
    fs=json.loads(data)["fewer_than_two"]
    check(all(v==1 for _,v in fs),"finite counts")
    single=[n for n,v in fs if n%136 in nc]
    combined=[n for n,v in fs if n%136 in nc or n%9 in (0,1,4,7) or
              n%7 in (0,4,6) or n%13 in (1,3,5,7) or small_squares(n)]
    z=Fraction(5,9)*Fraction(27,49)*Fraction(116,169)
    for p in range(11,380):
        if p!=13 and all(p%j for j in range(2,isqrt(p)+1)):
            z*=1-Fraction(1,p*p)-(Fraction(56,136) if p==17 else 0)
    print("56 classes; excluded split residues:",sorted(excluded))
    print("Singletons in 56 classes:",single)
    print("All",len(combined),"singletons in expanded union:",combined)
    print("Actual CRT samples:",count,"; extended density",f"{float(1-z):.12%}")
    print("Exact complement fraction:",z)


if __name__=="__main__":
    main()
