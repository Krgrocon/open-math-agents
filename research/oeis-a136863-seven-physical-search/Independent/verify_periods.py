"""Replay exact factorizations and Lucas primality certificates using only Python."""
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    data = json.loads(Path(__file__).with_name("periods.json").read_text("ascii"))
    @lru_cache(maxsize=None)
    def prime(p):
        if p == 2:
            return
        require(isinstance(p,int) and p>2,"invalid prime")
        a, fs = data["prime_certificates"][str(p)]
        factorization(p-1,fs)
        require(1<a<p and pow(a,p-1,p)==1,"Fermat condition failed")
        require(all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,_ in fs),"improper order")
    def factorization(n,fs):
        require(fs and all(isinstance(q,int) and 2<=q<=n and isinstance(e,int)
                            and 1<=e<=n.bit_length() for q,e in fs),"invalid factors")
        require(len({q for q,_ in fs})==len(fs),"duplicate factor")
        require(prod(q**e for q,e in fs)==n,"incorrect product")
        for q,_ in fs:
            prime(q)
    factors = set()
    for w in range(1,51):
        fs = data["factorizations"][str(w)]
        factorization(10**w-1,fs)
        factors.update(q for q,_ in fs)
    exceptions = sorted(p for p in factors if pow(10,p-1,p*p)==1)
    require(exceptions==[3],"unexpected Wieferich prime")
    print(f"All 50 factorizations verified with {len(factors)} distinct prime divisors.")
    print("The only prime p in these rows with 10^(p-1) = 1 modulo p² is 3.")


if __name__ == "__main__":
    main()
