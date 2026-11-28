"""Recheck the finite base of Sun's A214841 and the overlap of its six scales."""
from hashlib import sha256


def practical_table(limit):
    # Divisors come in increasing order. If the prefix represents [0,C],
    # adjoining d<=C+1 extends it to [0,C+d]; a larger d leaves C+1 missing.
    covered = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            if d <= covered[n] + 1:
                covered[n] += d
    return [n > 0 and c >= n for n, c in enumerate(covered)]


def main():
    limit = 9600
    practical = practical_table(limit)
    halves = [q // 2 for q in range(2, limit + 1, 2) if practical[q]]
    digest = sha256()
    for n in range(5, limit + 1):
        k = next((k for k in halves if 2*k < n and practical[n-k]), None)
        if k is None:
            raise ValueError(f"No representation of {n}")
        p, q = n-k, 2*k
        if not (0 < p < n and 0 < q < n and 2*n == 2*p+q):
            raise ValueError(f"Invalid witness at {n}")
        digest.update(f"{n},{p},{q}\n".encode("ascii"))
    print(f"Finite base: {limit-4} witnesses in [5,{limit}], CSV sha256 {digest.hexdigest()}")
    stop = limit
    for p in [80, 88, 100, 112, 128, 140]:
        first, last = (3*p*p+3)//2, 2*p*p
        if p % 3 == 0 or not practical[p] or first > stop+1:
            raise ValueError(f"Invalid scale at {p}")
        print(f"P={p:3d}   [{first},{last}]")
        stop = last
    if stop < 4*(limit+1):
        raise ValueError("First fourfold interval incomplete")
    print(f"All scales cover [{limit+1},{stop}]")


if __name__ == "__main__":
    main()
