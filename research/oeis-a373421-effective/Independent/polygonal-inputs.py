"""Check the exact exceptions on generalized polygonal inputs against all six finite runs."""
import json
from math import gcd, isqrt
from pathlib import Path


finite = Path(__file__).resolve().parent.parent / 'Finite'


def polygon(s, k):
    return k*((s-2)*k-(s-4))//2


def input_index(s, n):
    d = (s-4)**2+8*(s-2)*n
    r = isqrt(d)
    if r*r != d:
        return None
    for sign in (-1,1):
        num = s-4+sign*r
        if num%(2*(s-2)) == 0:
            k = num//(2*(s-2))
            assert polygon(s,k) == n
            return k
    return None


def witnesses(s, sign, k, p):
    m=1
    while m*m<k:
        m*=2
    low, high = (2*k,3*k) if sign==1 else (4*k,5*k)
    j_low=(low+6*m-1)//(6*m)
    j_high=high//(6*m)
    residue=(k-sign*(s-4)*pow(2*(s-2),-1,p))*pow(m,-1,p)%p
    j0=j_low+(residue-j_low)%p
    for j in range(j0,j_high+1,p):
        t=m*j
        h=k-2*t if sign==1 else 2*t-k
        factor=2*(s-2)*(k-t)-sign*(s-4)
        assert 0<j<=2*m and h>=0 and factor%p==0
        assert 1<=factor//p<=p*t and p<=t+1
        assert polygon(s,sign*k)==polygon(s,h)+p*t*(factor//p)
        yield h


if __name__=='__main__':
    if not __debug__: raise SystemExit('Use standard Python with assertions enabled.')
    for s,seq in [(5,'373421'),(7,'336431'),(9,'373611'),(11,'373615'),(14,'373617'),(15,'373633')]:
        p,target=(7,2) if s==7 else (11,1)
        cutoff=(12*p*target)**2
        assert gcd(p,2*(s-2))==1 and p*p>=4*(s-2)+1
        ref=json.loads((finite/('result-A'+seq+'.json')).read_text())
        assert polygon(s,-cutoff)<ref['limit'] and polygon(s,cutoff)<ref['limit']
        small = ref['exceptions'] if s!=7 else [n for n,c in ref['fewer_than_two'] if c==1]
        exact=[(n,input_index(s,n)) for n in small if input_index(s,n) is not None]
        for k in range(cutoff,cutoff+1024):
            for sign in (-1,1):
                assert len(set(witnesses(s,sign,k,p)))>=target
        print(s, 'cutoff',cutoff,'exceptional (n,index)',exact)
