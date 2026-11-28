"""Independent exact verification of the two finite starters for Sun's A294225."""
from itertools import product
from math import gcd, isqrt, prod
import json


def certify(value, message):
    if not value:
        raise ArithmeticError(message)


def is_prime(value):
    return value >= 2 and all(value % k for k in range(2, isqrt(value)+1))


def check(base_factors, phi_starter, factors, distinguished, side, small):
    base=prod(p**e for p,e in base_factors)
    primes=[p for p,e in base_factors]
    certify(all(is_prime(p) for p in primes) and len(primes)==len(set(primes)), "base factorization")
    weights=[]
    for exponents in product(*(range(e+1) for _,e in base_factors)):
        d=prod(p**k for p,k in zip(primes,exponents))
        phi=d
        for p in primes:
            if d%p==0:
                phi=phi//p*(p-1)
        weights.append((phi,d))
    weights.sort()
    total=0
    gaps=[]
    for weight,d in weights:
        gaps.append(weight-total)
        total+=weight
    certify(total==base and max(gaps)<=3,"degree profile")
    # Compute only the small cyclotomic factors by division from all proper
    # divisors. The sets of starter indices are closed under divisors.
    values={}
    for d in sorted(phi_starter):
        ds=[z for z in range(1,d) if d%z==0]
        certify(all(z in values for z in ds),"starter divisor closure")
        denom=prod(values[z] for z in ds)
        q,r=divmod(2**d+1,denom)
        certify(r==0,"cyclotomic factors")
        values[d]=q
    accumulated=2
    for f in factors:
        certify(f<=2*accumulated,"practical multiplier bound")
        accumulated*=f
    certify(accumulated==2*prod(values.values()),"starter product")
    # H > 2^prefixBound for all remaining prefix products, using
    # Phi_(2d)(2)>2^(phi(d)-2). For the known starter H >= 2^prefixBound.
    prefix_bound=accumulated.bit_length()-1
    margins=[]
    for weight,d in weights:
        if d in phi_starter:
            continue
        margins.append(prefix_bound+1-(weight+2))
        prefix_bound+=weight-2
    certify(min(margins)>=0,"remaining cyclotomic multipliers")
    certify(base%2==1 and base>=64 and gcd(base,side*distinguished)==1,"profile exclusions")
    certify(is_prime(distinguished) and is_prime(small) and side%small==0,"seed division")
    growth=[base-6*(distinguished-1),base*distinguished-6*(small-1),
            base*distinguished*small-6*(side//small-1)]
    certify(min(growth)>=0,"three profile additions")
    return dict(base=base,index=base*distinguished*side,divisors=len(weights),
                max_degree_gap=max(gaps),starter_factors=values,min_margin=min(margins),
                growth_slack=growth)


if __name__=="__main__":
    A=check([(3,3)]+[(p,1) for p in (13,19,29,31,43,53,59,67,79)],
            {1,3,9,13,27},[3,3,3,3,19,2731,87211],103,10721230875682254913,397)
    B=check([(p,1) for p in (5,7,11,17,23,37,41,47,61,71,73)],
            {1,5,7,11,17},[3,11,43,683,43691],101,27496484108829275497,163)
    m,n=A["index"],B["index"]
    certify(n==2*m+1 and (m%2,n%2)==(1,1),"initial pair")
    for _ in range(4):
        r,s=2*102*(m//103)+1,102*(n//101)-1
        certify(m%103==0 and n%101==0 and gcd(r,A["base"])==gcd(s,B["base"])==1,"recurrence")
        certify(6*(r-1)<=103*m and 6*(s-1)<=101*n,"recurrence growth")
        m,n=m*103*r,n*101*s
        certify(n==2*m+1 and m%2==1,"updated pair")
    print(json.dumps({"A":A,"B":B,"checked_updates":4},indent=2))
