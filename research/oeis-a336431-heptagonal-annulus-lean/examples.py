"""Construct the two generalized heptagonal witnesses using exact integer arithmetic."""

from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("A polynomial or practical multiplier check failed")


def representations(a, b, n):
    """Here M=2^a*5^b. Return (index, practical complement, practical divisor)."""
    M = 2**a * 5**b
    require(a >= 10 and b >= 4)
    require(5020020*M*M <= 2000000*n <= 5030045*M*M)
    answer = []
    for parity in (0, 1):
        k, q = parity, 2
        for p in [2]*a + [5]*b:
            v, rem = divmod(2*n-k*(5*k-3), q)
            require(rem == 0)
            k += q*(v % 2) if p == 2 else 2*q*((-v) % 5)
            q *= p
            k %= q
        require(q == 2*M)
        k = (k+M) % (2*M)-M
        q = M
        if abs(10*k) < M:
            k += -M if k >= 0 else M
            q = M//2
        require(k % 2 == parity)
        complement = n-k*(5*k-3)//2
        h, rem = divmod(complement, q)
        a_q = a if q == M else a-1
        sigma = (2**(a_q+1)-1)*((5**(b+1)-1)//4)
        require(rem == 0 and 1 <= h <= sigma+1)
        answer.append((k, complement, q))
    return answer


def main():
    rng = Random(336431)
    count = 0
    branches = [0, 0]
    for a, b in [(10, 4), (11, 6), (24, 15), (63, 46), (150, 102)]:
        M = 2**a*5**b
        lo = (5020020*M*M+1999999)//2000000
        hi = 5030045*M*M//2000000
        # Bounds include both endpoints, testing both branches of the inequalities.
        for n in [lo, hi, (lo+hi)//2, *(rng.randrange(lo, hi+1) for _ in range(32))]:
            reps = representations(a, b, n)
            for _, _, divisor in reps:
                branches[divisor != M] += 1
            if count == 0:
                print(f"n={n}, tuples (signed index, complement, divisor): {reps}")
            count += 1
    require(all(branches))
    print(f"Constructed both parity witnesses in {count} annular examples.")
    print(f"Used divisor M in {branches[0]} witnesses and M/2 in {branches[1]}.")


if __name__ == "__main__":
    main()
