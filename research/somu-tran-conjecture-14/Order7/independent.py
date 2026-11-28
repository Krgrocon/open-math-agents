"""Independently replay the certificate by sliding windows and explicit integer sums."""
from math import isqrt
from pathlib import Path
import json


data = json.loads(Path(__file__).with_name('certificate.json').read_bytes())
N = data['start']
J = data['small_index_max']
assert N == 752708 and J == 64


def H(k):
    return k + 5*(k*(k-1)//2)


def sigma(n):
    total = 0
    for d in range(1,isqrt(n)+1):
        if n % d == 0:
            total += d
            if n//d != d: total += n//d
    return total


def practical(n):
    # Stewart--Sierpinski, adjoining exact prime powers in increasing order.
    running = 1
    d = 2
    while d*d <= n:
        if n % d == 0:
            assert d <= running+1
            pe = 1
            while n % d == 0:
                n //= d
                pe *= d
            running *= (pe*d-1)//(d-1)
        d += 1
    assert n == 1 or n <= running+1


def phase_audit(d,g):
    period = 2*d
    beta = 1
    count = 0
    while True:
        word = [H(beta*i) % d for i in range(period)]
        bins = [0]*d
        for x in word[:g]: bins[x] += 1
        present = sum(1<<x for x in range(d) if bins[x])
        always = present
        for i in range(period):
            gone, added = word[i], word[(i+g) % period]
            bins[gone] -= 1
            if not bins[gone]: present &= ~(1<<gone)
            if not bins[added]: present |= 1<<added
            bins[added] += 1
            always &= present
        good = {x for x in range(d) if (always>>x)&1}
        shifts = [H(j) for j in range(J+1)]
        assert all(any((n-y)%d in good for y in shifts) for n in range(d))
        beta=5*beta % period; count+=1
        if beta==1:return count
        assert count < period


def finite():
    ps=set()
    a=1
    while a<=N:
        ps.update(range(a,min(N,2*a*a)+1,a))
        a *= 2
    ps=sorted(ps)
    for p in ps:practical(p)
    once=bytearray(N+1)
    k=h=0
    while h<=N:
        for p in ps:
            if h+p>N:break
            once[h+p]=1
        h+=5*k+1; k+=1
    missing=[n for n in range(1,N+1) if not once[n]]
    for j in range(1,J+1):
        h=H(j)
        missing=[n for n in missing if n<h or not once[n-h]]
        if not missing:break
    assert not missing
    assert len(ps)==data['finite']['practical_values'] and k==data['finite']['large_index_count']
    assert j==data['finite']['last_small_index']
    return j


def main():
    points=checked=0
    covered=N-1
    for row in data['rows']:
        a,b,c,g = (row[key] for key in ('a','b','c','G'))
        d=2**a*c
        phases=phase_audit(d,g)
        assert phases==row['phases']
        points+=phases*d
        for power in (b,b+1):
            B=5**power; m=B*d
            practical(m)
            # Use the full base and first scaled moduli; no CRT or gap argument here.
            r={H(k)%m for k in range(B*g)}
            all_residues={(x+H(j))%m for x in r for j in range(J+1)}
            assert len(all_residues)==m
            checked+=m
        B=5**b; m=B*d
        lo=(5*(B*g)**2+1)//2+H(J)+1; hi=m*sigma(m)
        assert (lo,hi)==(row['start'],row['end']) and lo<=covered+1<=hi
        covered=hi
        assert (5*m)*sigma(5*m)>=25*hi+24
    assert covered>=25*N+24
    j=finite()
    print('Passed',points,'phase/residue pairs,',checked,'direct full-modulus residues,',N,
          'small integers; final small index',j)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    main()
