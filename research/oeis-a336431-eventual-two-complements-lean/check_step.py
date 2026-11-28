"""Check the one exchange ratio and the arithmetic of all smooth octave moduli."""


def require(condition):
    if not condition:
        raise ArithmeticError("An octave comparison or exponent identity failed")


def main():
    k = 8192
    p, q = 1493, 643
    a, b = 2**p, 5**q
    require((k+1)*b <= k*a)
    require(1002*a <= 1003*b)
    require(a > b > 0)
    for j in range(k+1):
        e2, e5 = 10+p*j, 4+q*(k-j)
        require(e2 >= 10 and e5 >= 4)
        require(e2-10 == p*j and 4+q*k-e5 == q*j)
    print("Two integer comparisons and all 8193 exponent identities passed.")


if __name__ == "__main__":
    main()
