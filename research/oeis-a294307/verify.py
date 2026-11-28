"""Construct and check explicit practical multiplication chains, starting at 1."""
import argparse


def multiply(current, factor):
    if not (current > 0 and 1 <= factor <= 2*current):
        raise ValueError("Invalid practical product step")
    return current * factor


def verify(a, k):
    if not (a >= 0 and 1 <= k <= 2**a):
        raise ValueError("Requires a >= 0 and 1 <= k <= 2**a")
    x = 3
    current = multiply(1, 2)
    for _ in range(a):
        current = multiply(current, x+1)
        x *= x
    m = x
    if current != m-1:
        raise ValueError("Incorrect base product")
    h, e = k, 0
    while h % 2 == 0:
        h //= 2
        e += 1
    x = 3
    current = multiply(current, (3**h-1)//2)
    for _ in range(a):
        q, rem = divmod(x**h+1, x+1)
        if rem:
            raise ValueError("Incorrect odd-power division")
        current = multiply(current, q)
        x *= x
    y = m**h
    for _ in range(e):
        current = multiply(current, y+1)
        y *= y
    if current != m**k-1:
        raise ValueError("Incorrect target product")
    return current.bit_length()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a",type=int,default=6)
    args=parser.parse_args()
    if not 0<=args.a:
        raise ValueError("Negative a")
    for a in range(args.a+1):
        size=max(verify(a,k) for k in range(1,2**a+1))
        print(f"a={a}: verified all {2**a} exponents, maximum target {size} bits")


if __name__=="__main__":
    main()
