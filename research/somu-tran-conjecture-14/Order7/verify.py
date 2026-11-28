"""Verify the ordinary heptagonal case of Somu and Tran's Conjecture 14."""
from functools import cache
from math import gcd, isqrt
import json
from pathlib import Path
import sys


START = 752708
SECOND_MAX = 64
# a, b, odd prime c, certified maximum circular gap G
ROWS = [(3,1,17,109), (2,1,41,123), (4,1,13,151), (2,2,13,41),
        (3,1,37,225), (2,2,17,51), (5,1,13,299), (3,2,13,79), (4,1,41,480)]


def heptagonal(k):
    return k*(5*k-3)//2


def maximum_gap(xs, period):
    return max(y-x for x,y in zip(xs, xs[1:]+[period+xs[0]]))


@cache
def phases(a, c, gap):
    modulus = (1 << a)*c
    period = 2*modulus
    roots = [[] for _ in range(modulus)]
    for k in range(period):
        roots[heptagonal(k) % modulus].append(k)
    shifts = {heptagonal(j) % modulus for j in range(SECOND_MAX+1)}
    unit = 1
    phases_checked = 0
    while True:
        good = []
        for x, group in enumerate(roots):
            if group and maximum_gap(sorted(unit*k % period for k in group), period) <= gap:
                good.append(x)
        covered = {(x+y) % modulus for x in good for y in shifts}
        assert len(covered) == modulus, (a, c, gap, unit)
        unit = 5*unit % period
        phases_checked += 1
        if unit == 1:
            break
        assert phases_checked < period
    return phases_checked


def check_row(a, b, c, gap):
    assert a >= 2 and b >= 1 and c >= 2 and gcd(c,10)==1
    assert all(c % d for d in range(2, isqrt(c)+1))
    A, B = 2**a, 5**b
    sigma_A = 2*A-1
    sigma_AB = sigma_A*((5*B-1)//4)
    assert 5 <= sigma_A+1 and c <= sigma_AB+1
    m = A*B*c
    lo = (5*(B*gap)**2+1)//2 + heptagonal(SECOND_MAX)+1
    hi = m*sigma_AB*(c+1)
    assert lo <= hi and 5*m*sigma_A*(c+1) >= 24
    return dict(a=a, b=b, c=c, G=gap, start=lo, end=hi,
                phases=phases(a, c, gap), small_modulus=A*c)


def finite():
    raw = bytearray(START//8+1)
    for i in range(START.bit_length()):
        u = 1 << i
        for j in range(1, min(2*u, START//u)+1):
            t = u*j
            raw[t//8] |= 1 << (t%8)
    practical = int.from_bytes(raw,'little')
    mask = (1 << (START+1))-1
    one = 0
    k = 0
    while heptagonal(k) <= START:
        one |= (practical << heptagonal(k)) & mask
        k += 1
    total = 0
    for j in range(SECOND_MAX+1):
        total |= (one << heptagonal(j)) & mask
        if total == mask-1: break
    assert total == mask-1
    return dict(positive_integers=START, practical_values=practical.bit_count(),
                large_index_count=k, last_small_index=j, missing_after_one=START-one.bit_count())


def verify():
    rows = [check_row(*row) for row in ROWS]
    cursor = START
    for row in rows:
        assert row['start'] <= cursor <= row['end']
        cursor = row['end']+1
    assert cursor > 25*START+24
    return dict(start=START, base_endpoint=25*START+24, small_index_max=SECOND_MAX,
                small_heptagonal_max=heptagonal(SECOND_MAX), rows=rows, finite=finite())


if __name__ == '__main__':
    if not __debug__: raise SystemExit('Run without -O so the assertions are enabled.')
    data = verify()
    canonical = (json.dumps(data,indent=2)+'\n').encode()
    target = Path(__file__).with_name('certificate.json')
    if sys.argv[1:] == ['--write']:
        target.write_bytes(canonical)
    else:
        assert not sys.argv[1:] and target.read_bytes() == canonical
    print(json.dumps({'rows':len(data['rows']),'row_phases':sum(r['phases'] for r in data['rows']),
                      'covered_phase_residues':sum(r['phases']*r['small_modulus'] for r in data['rows']),
                      'tail_start':START,'base_endpoint':data['base_endpoint'],'max_second_index':SECOND_MAX,
                      'finite':data['finite']}, indent=2))
