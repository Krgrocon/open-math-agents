"""Check scalable dyadic-root intervals for the signed heptagonal polynomial."""
from math import gcd, isqrt
from functools import lru_cache


@lru_cache(None)
def scales(start, exponent, q, divisor_sum):
    rows = []
    for a in range(2, exponent + 1):
        base = 2**a
        period = base * 2
        b, power = 0, 1
        while base * power * q <= 6 * isqrt(25 * start):
            modulus = base * power * q
            sigma = (period-1)*((5*power-1)//4)
            upper = modulus*(sigma*divisor_sum+1)
            if upper >= start and q <= sigma+1:
                rows.append((a,b,base,power,modulus,upper))
            b, power = b+1, power*5
    return rows


@lru_cache(maxsize=1024)
def intervals(start, exponent, v, q=1, r=0, count=1):
    rows = []
    sigma=sum(x for x in range(1,q+1) if q%x==0)
    roots=[x for x in range(q) if (x*x-r*r)%q==0]
    for a,b,base,power,modulus,upper in scales(start,exponent,q,sigma):
        width = 2*base*q
        # The two dyadic roots differ by v/5. The 5^b root is unique.
        offset = (v * pow(5*power*q, -1, 2*base) % (2*base))*q
        offsets = set()
        for s in roots:
            odd_offset = ((s-r) * pow(10*power*2*base,-1,q) % q)*2*base
            offsets.update((odd_offset, (offset+odd_offset)%width))
        positions = sorted(offsets)
        periodic = positions + [x+width for x in positions]
        gap = max(periodic[i+count]-x for i,x in enumerate(positions))
        # Every interval this long contains at least count distinct roots.
        radius = (power*gap+1)//2
        low = (5*radius**2+3*radius)//2+1
        if low <= upper and low <= 25*start:
            rows.append((low,upper,a,b,r))
    return rows


def certified_discriminants(start, exponent, p, e):
    q=p**e
    units={}
    for r in range(q):
        units.setdefault(r*r%q,r)
    by_d={}
    for d,r in units.items():
        powers = [p**i for i in range(1,e+1)]
        worst = min(reach(sum((intervals(start,exponent,v,m,r%m,2) for m in powers),[]),start)
                    for v in range(1,2**exponent,2))
        if worst>25*start: by_d[d]=worst
    keep=[d for d in by_d if all(x in by_d for x in orbit(d,q))]
    return keep


def orbit(d,q):
    seq=set()
    while d not in seq:
        seq.add(d)
        d=25*d%q
    return seq


def reach(rows, start):
    current=start
    for low, high, *_ in sorted(rows):
        if low>current: break
        current=max(current,high+1)
    return current


if __name__ == '__main__':
    import argparse
    args=argparse.ArgumentParser()
    args.add_argument('--start',type=int,default=10**10)
    args.add_argument('--exponent',type=int,default=10)
    args.add_argument('--prime',type=int,default=1)
    args.add_argument('--count',type=int,default=1,choices=[1,2])
    options=args.parse_args()
    start, exponent, prime=options.start,options.exponent,options.prime
    assert prime==1 or (gcd(10,prime)==1 and all(prime%i for i in range(2, int(prime**0.5)+1)))
    best=None
    for r in range(max(1,(prime+1)//2)):
        cover=0
        for v in range(1,2**exponent,2):
            rows=intervals(start,exponent,v,count=options.count)
            if prime>1:
                rows+=intervals(start,exponent,v,prime,r,count=options.count)
            covered=reach(rows,start)
            best=min(best or (covered,v,r), (covered,v,r))
            cover+=covered>25*start
        print(prime,r,cover,'of',2**(exponent-1), 'worst',best)
