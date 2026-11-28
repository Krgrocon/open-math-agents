"""Certify signed-heptagonal representations on split and ramified residue classes."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
LIMIT = 10**10
FINITE = HERE.parents[1] / "A373421/Finite/result-A336431.json"
FINITE_HASH = "eae11498d909d5c8c69f5e6de54bc0a1d305cafb5dec06d93cd793881ef2c605"


def check(b, msg):
    if not b: raise ArithmeticError(msg)


def G(k):
    return k*(5*k-3)//2


def endpoint(H):
    return G(-H)+1


def orbit(r, p, scale):
    rs={r}; s=scale*r%p
    while s!=r:
        rs.add(s); s=s*scale%p
    return rs


@lru_cache(None)
def intervals(p,r,scale,top):
    rows=[]
    for a in range(1, top.bit_length()+1):
        v=1<<a
        if v>2*isqrt(top): break
        w=1
        while v*w<=2*isqrt(top):
            B=v*w
            # The factor 5 is admitted after 2^a, then append p.
            sb=(2*v-1)*((5*w-1)//4)
            if (w==1 or a>=2) and p<=sb+1:
                P=p
                while B*P<=2*isqrt(top):
                    M=B*P
                    dp=2*B
                    if r:
                        u=r*pow(10*B,-1,p)%p
                        dp*=min(u,p-u)
                    dq=w*P if scale==5 else 0
                    gap=2*M-max(dp,dq)
                    H=(gap+1)//2
                    lo=endpoint(H)
                    hi=M*(sb*((p*P-1)//(p-1))+1)
                    if lo<=hi: rows.append((lo,hi,a,w,P,H))
                    P*=p
            w*=5
    return sorted(rows)


def runs(rows):
    out=[]
    for l,u,*_ in rows:
        if out and l<=out[-1][1]+1:
            out[-1]=(out[-1][0],max(u,out[-1][1]))
        else: out.append((l,u))
    return out


def intersect(A,B):
    common=[];i=j=0
    while i<len(A) and j<len(B):
        l=max(A[i][0],B[j][0]);u=min(A[i][1],B[j][1])
        if l<=u:common.append((l,u))
        if A[i][1]<B[j][1]:i+=1
        else:j+=1
    return common


def seed_for(p, rs, factor):
    regions=[(1,factor**2*LIMIT)]
    for r in rs:
        regions=intersect(regions,runs(intervals(p,r,factor,factor**2*LIMIT)))
    return next((l for l,u in regions if l<=LIMIT and factor**2*l<=u),None)


def cover(rows,seed,factor):
    pos=seed; chosen=[]
    while pos<=factor**2*seed:
        best=max((x for x in rows if x[0]<=pos<=x[1]),key=lambda x:x[1],default=None)
        check(best is not None,("gap",pos))
        chosen.append(best);pos=best[1]+1
    return chosen


def components(p):
    ans={}
    for scale in (2,5):
        rest=set(range(1,p))
        while rest:
            r=min(rest); group=orbit(r,p,scale)|orbit(-r%p,p,scale)
            rest-=group
            half=sorted({min(x,p-x) for x in group})
            seed=seed_for(p,half,scale)
            if seed is None:continue
            ans[(scale,tuple(half))]=(seed,{x:cover(intervals(p,x,scale,scale**2*LIMIT),seed,scale) for x in half})
    return ans


def verify_rectangle():
    for v in (2,4,8,16,32):
        for q in (3,7,11,13):
            W=2*v*q
            for odd in range(1,2*v,2):
                e=q*odd
                for j in range(1,q):
                    d=2*v*j
                    S=sorted({0,e,d,(e+d)%W})
                    check(len(S)==4,'four distinct residues')
                    direct=max((S+list(x+W for x in S))[i+2]-z for i,z in enumerate(S))
                    predicted=W-max(min(e,W-e),min(d,W-d))
                    check(direct==predicted,("rectangle",W,e,d))


def F(k,n):
    return 5*k*k-3*k-2*n


def roots(n, prime, power):
    m=1; current=[0]
    while m<power:
        current=[a+m*t for a in current for t in range(prime) if F(a+m*t,n)%(m*prime)==0]
        m*=prime
    check(m==power,"expected prime power")
    return current


def crt(x,m,y,q):
    return x + m*((y-x)*pow(m,-1,q)%q)


def sample_rows(p,r,rows):
    samples=0
    for low,high,a,w,P,H in rows:
        v=2**a; B=v*w; M=B*P
        for cut in (low,(low+high)//2,high):
            n=cut+(((r*r-9)*pow(40,-1,p)-cut)%p)
            if n>high:n-=p
            if n<low:continue
            S=set()
            for x in roots(n,2,2*v):
                for y in roots(n,5,w):
                    z=crt(x,2*v,y,w)
                    for u in roots(n,p,P):
                        k=crt(z,2*B,u,P)
                        S.add(k)
            check(len(S)==4,"four roots")
            # Choose the nearest signed representative of each class.
            ks={k if k<=M else k-2*M for k in S}
            sig=(2*v-1)*((5*w-1)//4)*((p*P-1)//(p-1))
            good=[k for k in ks if abs(k)<=H and n-G(k)>0 and
                  (n-G(k))%M==0 and (n-G(k))//M<=sig+1]
            check(len(good)>=2,("actual witness",p,r,n,M,ks,H))
            samples+=1
    return samples


def ramified_test():
    samples=0
    for q in range(3,380,2):
        if gcd(q,10)!=1:continue
        # One deterministic base covers every q in this range.
        B=160
        check(q<=378+1 and (2*32-1)*(1+5)==378,"sigma(160)")
        T=endpoint(B*q)
        check(T<=LIMIT,("ramified threshold",q,T))
        for scale in (1,4,128):
            m=scale*B*q*q
            n=endpoint(scale*B*q)
            n+=((-9*pow(40,-1,q*q)-n)%(q*q))
            u=32*scale; b5=5
            ys=roots(n,5,b5)
            rr=3*pow(10,-1,q)%q
            ks=[]
            for x in roots(n,2,2*u):
                k=crt(crt(x,2*u,ys[0],b5),2*u*b5,rr,q)
                T0=2*u*b5*q
                k=min((k,k-T0),key=abs); ks.append(k)
                check(abs(k)<=u*b5*q and n-G(k)>0 and (n-G(k))%m==0 and
                      (n-G(k))//m <= (2*u-1)*6*q*q+1,("ramified",q,n,k,m))
            check(len(set(ks))==2,"two signed indices")
            samples+=1
    return samples


def small_squares(n):
    D=40*n+9
    return any(D%(q*q)==0 for q in range(3,380,2))


def main():
    fb=FINITE.read_bytes()
    check(sha256(fb).hexdigest()==FINITE_HASH,"Earlier finite verification changed")
    finite=json.loads(fb)
    check(finite["limit"]==LIMIT and all(v==1 for _,v in finite["fewer_than_two"]),"finite counts")
    single=[n for n,_ in finite["fewer_than_two"]]
    verify_rectangle()
    ramified_singles=[n for n in single if small_squares(n)]
    check(ramified_singles==[1,4,7,18,27,296],"ramified singletons")
    print("Ramified class singletons:",ramified_singles,"actual CRT samples:",ramified_test())
    classes={}; certificate={}
    for p in (7,13):
        ans=components(p)
        good=sorted({r*r%p for scale,rs in ans for r in rs})
        if good:
            klass=[n for n in range(p) if (40*n+9)%p in good]
            classes[p]=klass
            sg=[n for n in single if n%p in klass]
            print(p,good,"n classes",klass,"singletons",sg)
            choices=[(sc,rs,T,cert) for (sc,rs),(T,cert) in ans.items() if sc==(2 if p==7 else 5)]
            task=[]
            for scale,rs,T,cert in choices:
                count=sum(sample_rows(p,r,rows) for r,rows in cert.items())
                task.append(dict(scale=scale,roots=rs,seed=T,rows=cert,crt_samples=count))
                print("scale",scale,"root group",rs,"seed",T,"actual CRT samples",count)
            certificate[str(p)]=task
    check(classes=={7:[0,4,6],13:[1,3,5,7]},"discriminant classes")
    mod=9*7*13
    count=sum(n%9 in (0,1,4,7) or n%7 in classes[7] or n%13 in classes[13] for n in range(mod))
    check(count*91==mod*71,("density",count,mod))
    def accepted(n):
        return n%9 in (0,1,4,7) or n%7 in classes[7] or n%13 in classes[13] or small_squares(n)
    union_singletons=[n for n in single if accepted(n)]
    check(union_singletons==[1,3,4,7,10,11,14,18,27,44,53,68,77,92,125,170,179,182,
                            185,296,1340,5591],"union singleton list")
    primes=[p for p in range(3,380) if p!=5 and all(p%i for i in range(2,isqrt(p)+1))]
    complement=Fraction(1,1)
    for p in primes:
        q=p*p
        occupied={n for n in range(q) if (40*n+9)%q==0 or
                  (p==3 and n%9 in (0,1,4,7)) or (p in classes and n%p in classes[p])}
        complement*=Fraction(q-len(occupied),q)
    print("All four conditions' union:",f"{float(1-complement):.12%}","singletons",union_singletons)
    packed=(json.dumps(certificate,sort_keys=True,indent=2)+"\n").encode()
    import sys
    if sys.argv[1:]==["--write"]: (HERE/"certificate.json").write_bytes(packed)
    else:check((HERE/"certificate.json").read_bytes()==packed,"certificate mismatch")
    print("Established three-prime density:",count,"/",mod,"= 71/91")


if __name__=='__main__':
    main()
