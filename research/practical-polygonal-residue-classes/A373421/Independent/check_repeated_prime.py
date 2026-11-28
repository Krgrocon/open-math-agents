"""Audit the two CRT families against the Stewart--Sierpinski criterion on exact samples."""

from hashlib import sha256
from math import gcd, isqrt


def practical(n):
    if n < 1:
        return False
    total = 1
    d = 2
    while d*d <= n:
        if n % d == 0:
            if d > total+1:
                return False
            power = 1
            while n % d == 0:
                n //= d
                power *= d
            total *= (d*power-1)//(d-1)
        d += 1 if d == 2 else 2
    return n == 1 or n <= total+1


def test(n, p, t, degree):
    # F(k)=degree*k^2-(degree-2)*k-2n is twice the error.
    lead, offset = 8*degree, (degree-2)**2
    C = {3:6, 5:4}[degree]
    assert n >= C*t*t*p**4 and (lead*n+offset) % (p*p) == 0
    s = 1
    while C*t*t*p*p*(2*s)**2 <= n:
        s *= 2
    assert p < 2*s
    roots = [r for r in range(2*s) if (r*(degree*r-(degree-2))-2*n) % (2*s) == 0]
    assert len(roots) == 2 and roots[0]%2 != roots[1]%2
    p_root = (degree-2)*pow(2*degree,-1,p)%p
    period = 2*s*p
    low = 0 if degree == 3 else -s*p*t
    hits = []
    for r in roots:
        first = r+(2*s)*((p_root-r)*pow(2*s,-1,p)%p)
        k0 = low + (first-low) % period
        for k in range(k0,low+t*period,period):
            polygonal = k*(degree*k-(degree-2))//2
            rem = n-polygonal
            assert rem > 0 and rem % (s*p*p) == 0 and practical(rem)
            assert degree != 3 or k >= 0
            hits.append((k,rem))
    assert len(set(k for k,_ in hits)) == len(set(r for _,r in hits)) == 2*t
    return sorted(hits)


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    h = sha256()
    cases = witnesses = 0
    for degree in (3,5):
        C = {3:6,5:4}[degree]
        for p in range(3,44):
            if gcd(p,2*degree)>1 or any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            p2 = p*p
            target = -(degree-2)**2*pow(8*degree,-1,p2) % p2
            for t in range(1,max(1,p//5)+1):
                lower = C*t*t*p**4
                boundaries = [lower]
                for a in range(1,9):
                    z = C*t*t*p2*4**a
                    if z >= lower:
                        boundaries.extend((z-p2,z,z+p2))
                for n in sorted({lo+(target-lo)%p2 for lo in boundaries if lo>=lower}):
                    good = test(n,p,t,degree)
                    h.update(f'{degree},{p},{t},{n}:{good}\n'.encode('ascii'))
                    cases += 1
                    witnesses += len(good)
    print(f'{cases} discriminant/threshold cases, {witnesses} verified witnesses, sha256 {h.hexdigest()}')


if __name__ == '__main__':
    main()
