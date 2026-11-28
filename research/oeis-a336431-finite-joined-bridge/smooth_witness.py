"""Exact witness count (capped by default) using practical moduli 2^a 5^b."""
from math import isqrt


def ceil_div(n,d):
    return -((-n)//d)


def smooth_indices(n, required=2):
    def F(k):
        return k*(5*k-3)-2*n
    dom = isqrt(40*(n-1)+9)
    bound = 5*(isqrt(n)+1)
    two = {1: (0,1)}
    m = 1
    while m*2 <= bound:
        roots = two[m]
        two[2*m] = tuple(k+2*m*((F(k)//(2*m))%2) for k in roots)
        m *= 2
    five = {1: 0}
    m = 1
    while m*5 <= bound:
        z = five[m]
        five[5*m] = z+m*((-3*(F(z)//m))%5)
        m *= 5
    hits = {}
    for t5,r5 in five.items():
        for t2,r2 in two.items():
            M = t5*t2
            if M>bound or (t2<4 and t5>1):
                continue
            sigma = (2*t2-1)*((5*t5-1)//4)
            low = 0 if n<=M*(sigma+1) else isqrt(40*(n-M*(sigma+1))+8)+1
            period = 2*M
            inv = pow(t5,-1,2*t2)
            for root in r2:
                z = r5+t5*((root-r5)*inv % (2*t2))
                for A,B in ((-dom,-low),(low,dom)):
                    lo,hi = ceil_div(A+3,10), (B+3)//10
                    a = z+period*ceil_div(lo-z,period)
                    for k in range(a,hi+1,period):
                        hits[k] = M
                        if len(hits) >= required:
                            return hits
    return hits
