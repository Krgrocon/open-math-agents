"""Build and independently replay an exact interval certificate for the digit conjecture.

Each row (p,b) certifies every integer in [b(p-1)+1, bp-1] with 2 <= b <= p.
All of these integers have two base-p digits whose sum is at least p.
"""
from bisect import bisect_right
from math import isqrt
from pathlib import Path
import hashlib
import json
import zlib

ROOT = Path(__file__).resolve().parent
LIMIT = 2**32
CUTOFF = 192


def primes_through(n):
    sieve = bytearray([1])*(n+1)
    sieve[:2] = bytes(2)
    for d in range(2,isqrt(n)+1):
        if sieve[d]:
            sieve[d*d::d] = bytes((n-d*d)//d+1)
    return [i for i in range(3,n+1) if sieve[i]]


def trial_prime(p):
    return p >= 3 and p % 2 == 1 and all(p % d for d in range(3,isqrt(p)+1,2))


def small_data():
    primes = [p for p in range(3,CUTOFF+1) if trial_prime(p)]
    missing, strong_missing = [], []
    for k in range(1,CUTOFF+1):
        good = [p for p in primes if k%p + (k//p)%p >= p]
        if not good:
            missing.append(k)
        if not any(p*p > k for p in good):
            strong_missing.append(k)
    return missing,strong_missing


def build():
    primes = primes_through(2*isqrt(LIMIT)+1000)
    cursor = CUTOFF+1
    rows = []
    while cursor < LIMIT:
        start = bisect_right(primes,isqrt(cursor))
        winner = None
        best = cursor-1
        search_end = min(start+24,len(primes))
        for index in range(start,len(primes)):
            p = primes[index]
            b = cursor//p+1
            end = b*p-1
            if 2 <= b <= p and b*(p-1) < cursor <= end and end > best:
                best, winner = end, (p,b)
            if index+1 >= search_end and winner is not None:
                break
        if winner is None:
            raise ValueError(f"No interval witness at {cursor}")
        rows.append(winner)
        cursor = best+1
    return rows


def verify(rows):
    small, strong_small = small_data()
    if max(small)!=78 or max(strong_small)!=192:
        raise ValueError((small,strong_small))
    # Trial division is independent of the sieve used to construct the rows.
    primes = {p for p,_ in rows}
    if not all(trial_prime(p) for p in primes):
        raise ValueError("A certificate modulus is not an odd prime")
    cursor = CUTOFF+1
    for p,b in rows:
        if not (2 <= b <= p and b*(p-1)+1 <= cursor <= b*p-1):
            raise ValueError((cursor,p,b))
        cursor = b*p
    if cursor < LIMIT:
        raise ValueError(f"Uncovered tail begins at {cursor}")
    return {"first": CUTOFF+1, "last": cursor-1, "intervals": len(rows),
            "distinct_primes": len(primes), "largest_prime": max(primes),
            "small_exceptions": small, "small_large_prime_exceptions": strong_small}


def main():
    rows = build()
    payload = "".join(f"{p} {b}\n" for p,b in rows).encode("ascii")
    cert = ROOT/"finite-intervals.txt.zlib"
    cert.write_bytes(zlib.compress(payload,9))
    replay = [tuple(map(int,row.split())) for row in zlib.decompress(cert.read_bytes()).splitlines()]
    output = verify(replay)
    output["compressed_sha256"] = hashlib.sha256(cert.read_bytes()).hexdigest()
    output["plain_sha256"] = hashlib.sha256(payload).hexdigest()
    (ROOT/"finite-verification.json").write_text(json.dumps(output,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(output,ensure_ascii=True),flush=True)


if __name__ == "__main__":
    main()
