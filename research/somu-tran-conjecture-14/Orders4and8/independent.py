"""Independent exact audit using full finite practical sieves and actual polynomial roots."""

from array import array
from math import isqrt
from pathlib import Path
import json


def require(ok, row):
    if not ok:
        raise ValueError(row)


def practical_mask(limit):
    # Classify every integer by the prime-prefix Stewart–Sierpiński criterion.
    spf = array("I",range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for n in range(p*p,limit+1,p):
                if spf[n]==n:
                    spf[n]=p
    mask = bytearray(limit//8+1)
    mask[0] = 2
    count = 1
    for n in range(2,limit+1,2):
        sigma = 1
        x = n
        while x>1 and spf[x]<=sigma+1:
            p = spf[x]
            partial = 1
            while x%p==0:
                x //= p
                partial = partial*p+1
            sigma *= partial
        if x==1:
            mask[n//8] |= 1<<(n%8)
            count += 1
    return int.from_bytes(mask,"little"), count


def audit_finite(poly, finite):
    limit = finite["threshold"]
    pr, count = practical_mask(limit)
    cap = (1<<(limit+1))-1
    sums = 0
    k = 0
    while poly(k)<=limit:
        sums |= (pr<<poly(k)) & cap
        k += 1
    bits = sums.to_bytes(limit//8+1,"little")
    def has(n):
        return n>=0 and bool(bits[n//8] & (1<<(n%8)))
    additions = [poly(j) for j in range(finite["second_indices"])]
    for n in range(1,limit+1):
        require(has(n) or any(has(n-j) for j in additions), n)
    return count


def audit_rows(order, poly, item):
    bounds = []
    for row in item["rows"]:
        q = row["q"]
        require(all(q%d for d in range(2,isqrt(q)+1)),q)
        # Compute differences using the original polynomial in k and j.
        images = [[x for x in range(q) if poly(x)%q==t] for t in range(q)]
        options = []
        for n in range(q):
            ds = []
            for j in range(q):
                roots = images[(n-poly(j))%q]
                if len(roots)==2:
                    ds.append(roots[0]-roots[1])
            require(ds,(q,n))
            options.append(ds)
        worst = 0
        for S in range(1,q):
            inverse = pow(S,-1,q)
            for ds in options:
                residues = [(d*inverse)%q for d in ds]
                worst = max(worst,min(max(r,q-r) for r in residues))
        require(worst==row["G"],(q,worst))
        m = row["M"]
        require(m==30*q,m)
        divsum = sum(d for d in range(1,m+1) if m%d==0)
        g = (m//q)*worst
        j = (15 if order==4 else 5)*q-1
        lo = (1 if order==4 else 3)*g*g+poly(j)+1
        hi = m*(divsum+1)
        require((j,g,lo,hi)==(row["maximum_j"],row["maximum_k"],row["lower"],row["upper"]),row)
        bounds.append((lo,hi))
    right = item["finite"]["threshold"]-1
    for l,h in sorted(bounds):
        require(l<=right+1,"interval gap")
        right = max(right,h)
    require(right>=item["finite"]["threshold"]*item["dilation"]**2,"terminal gap")


def main():
    cert = json.loads(Path(__file__).with_name("certificate.json").read_bytes())
    for order in (4,8):
        poly = (lambda x:x*x) if order==4 else (lambda x:x*(3*x-2))
        item = cert[str(order)]
        require(item["dilation"]==(5 if order==4 else 3),"dilation")
        for modulus in [2,3,5]:
            for n in range(modulus):
                choices = [(j,k) for j in range(modulus) for k in range(modulus)
                           if (poly(j)+poly(k)-n)%modulus==0]
                if modulus==5:
                    choices = [(j,k) for j,k in choices if
                               (2*k if order==4 else 6*k-2)%5!=0]
                require(choices,(order,modulus,n))
        audit_rows(order,poly,item)
        count = audit_finite(poly,item["finite"])
        print(f"Order {order}: all {item['finite']['threshold']:,} positive targets and "
              f"{len(item['rows'])} infinite-tail base rows checked. Full sieve contained "
              f"{count:,} practical numbers.")


if __name__=="__main__":
    main()
