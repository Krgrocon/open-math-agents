"""Exact finite starts and four-row interval covers for the square and octagonal cases."""

from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys


CASES = [
    (4, 1, 5, 127637, [13,17,29,53]),
    (8, 3, 3, 1036621, [29,41,53,73]),
]


def check(valid, label):
    if not valid:
        raise RuntimeError(label)


def poly(a, k):
    return a*k*k+(1-a)*k


def practical_and_sum(n):
    ds = [d for d in range(1,n+1) if n%d==0]
    covered = 0
    for d in ds:
        if d>covered+1:
            break
        covered += d
    return covered>=n, sum(ds)


def finite(a, limit):
    raw = bytearray(limit//8+1)
    cores = 0
    for m in range(1,isqrt(limit)+1):
        valid, sigma = practical_and_sum(m)
        if valid:
            cores += 1
            for d in range(1,min(sigma+1,limit//m)+1):
                val = m*d
                raw[val//8] |= 1 << (val%8)
    start = int.from_bytes(raw,"little")
    mask = (1<<(limit+1))-1
    one = 0
    j = 0
    while poly(a,j)<=limit:
        one |= (start << poly(a,j)) & mask
        j += 1
    both = 0
    k = 0
    while both!=mask-1 and poly(a,k)<=limit:
        both |= (one << poly(a,k)) & mask
        k += 1
    check(both==mask-1, "finite case left a positive integer uncovered")
    return {"threshold":limit, "practical_cores":cores, "certified_practical_numbers":start.bit_count(),
            "one_summand_missing":limit-one.bit_count(), "first_indices":j, "second_indices":k,
            "covered_positive":both.bit_count(), "practical_bitmap_sha256":sha256(raw).hexdigest()}


def cyclic_gap(p):
    sq = {x*x%p for x in range(p)}
    return max(min(max(w,p-w) for w in range(1,p) if (t-w*w)%p in sq) for t in range(p))


def tail(a, dilation, limit, primes):
    check(cyclic_gap(5)==4, "unit root at 5")
    rows = []
    next_target = limit
    for q in primes:
        check(5<q<=73 and all(q%d for d in range(2,isqrt(q)+1)), "invalid prime")
        m = 30*q
        jmax = (15 if a==1 else 5)*q-1
        g = cyclic_gap(q)
        kmax = 30*g
        low = a*kmax*kmax+poly(a,jmax)+1
        # sigma(30)=72. At the base the prime q occurs once.
        high = m*(72*(q+1)+1)
        check(low<=next_target<=high, "gap in the interval cover")
        next_target = high+1
        rows.append({"q":q,"M":m,"G":g,"maximum_j":jmax,"maximum_k":kmax,"lower":low,"upper":high})
    check(next_target>dilation**2*limit, "terminal interval ends too early")
    return rows


def generate():
    return {str(order):{"finite":finite(a,t), "dilation":d, "rows":tail(a,d,t,primes)}
            for order,a,d,t,primes in CASES}


if __name__=="__main__":
    result = generate()
    if sys.argv[1:]==["--verify"]:
        saved = json.loads(Path(__file__).with_name("certificate.json").read_bytes())
        check(result==saved, "certificate does not match")
        print("Every recorded value agrees; both complete finite starts and all eight tail rows passed.")
    elif not sys.argv[1:]:
        print(json.dumps(result,indent=2))
    else:
        raise SystemExit("Use no arguments to print the certificate, or --verify to compare it.")
