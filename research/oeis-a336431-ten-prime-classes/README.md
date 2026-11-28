# The exact generalized-heptagonal classification on ten prime tests

Let \(D=40n+9\). Suppose \(D\) is congruent to a square, including zero, modulo at least one prime in
\[
                   3,7,11,13,17,19,23,29,31,37.
\]
Every positive integer \(n\) in this union is a positive practical number plus \(G(k)=k(5k-3)/2\) for a signed integer \(k\). Exactly the 39 integers in Sun’s list have a unique representation there. Every one of his 39 listed integers belongs to this union. [Original conjecture and singleton list](https://oeis.org/A336431)

The exact natural density of the union is \(3211274351/3212440751=99.963691159140\ldots\%\). For each prime \(p\) the discriminant is a bijective affine function of \(n\bmod p\), and the complementary test has exactly \((p-1)/2\) residues. By CRT its joint complement has density \(\prod_p (p-1)/(2p)=1166400/3212440751\).

## Arithmetic certificate

Set \(R=\sqrt{2n/5}\). The 125 intervals of length 500 from 62,500 to 125,000 form a closed octave. For each interval \([l,h]\) and each of the ten primes, the certificate gives \(B=2^u5^v\), \(u\ge2\), and two nonnegative integers \(a,b\). The candidate moduli \(q\) are
\[
                  B 2^i5^j p^t,\qquad 0\le i\le a,\quad 0\le j\le b,\quad 0\le t\le1.
\]
Each is practical. Start with its power of 2, append 5 repeatedly, and then append \(p\) if required. The verified bound \(p\le\sigma(B)+1\) permits the last operation. This uses the result that a practical number \(s\) times any positive integer at most \(\sigma(s)+1\) is practical. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

Write \(Q=B2^a5^bp\). For each parity there is a root of \(5z^2-3z-2n\) modulo \(2Q\). The roots 0 and 1 modulo 2 lift uniquely one dyadic digit at a time since the derivative is odd. At 5 the equation is linear with nonzero derivative, and its root lifts through every exponent. At \(p\), the assumed square root of \(D\) gives a root by \((10z-3)^2-D=20(5z^2-3z-2n)\). This includes ramification \(p\mid D\), since the construction uses just \(p^1\). CRT now combines the roots independently.

For any real master shift \(z\bmod2Q\) the verifier finds a modulus \(q\) and an integer \(j\) for which \(s\le |z+2qj|\le l-1\). Here \(s=0\) if \(5h^2\le2q(\sigma(q)+1)\), and otherwise
\[
                   s=1+\lceil\sqrt{h^2-(2/5)q(\sigma(q)+1)}\rceil .
\]
It subtracts the corresponding translated closed annuli from the half-period \([0,Q]\) using integer endpoints. Reflection covers the other half-period. Keeping the closures of the intervals left over gives a conservative certificate, and every final remainder list is empty. At each integral root the resulting \(k=z+2qj\) has the same parity as \(z\), and \(q\mid n-G(k)\). For \(l\le R\le h\), the outer margin ensures \(G(k)<n\), and the inner margin ensures \(n-G(k)\le q(\sigma(q)+1)\) using \(G(k)\ge(5/2)(|k|-1)^2\) for \(|k|\ge1\). This proves practicality of the remainder. Opposite parity gives distinct indices, and \(G\) is injective on signed integers.

Each band scales forever by doubling all moduli and radii. If \(q=2^r d\) with \(d\) odd, then \(\sigma(2q)+1-2(\sigma(q)+1)=\sigma(d)-1\ge0\). A real shift for the enlarged bank can therefore be divided by 2, and the certified annulus doubled; both linear margins improve. Repeating this proves the assertion for \(R\ge62500\), namely all \(n\ge9,765,625,000\) in the specified residue union.

## Replaying the two parts

Run `python verify.py` from any directory. It checks the 1,250 real bands, primality of the ten moduli, the octave, the exact CRT density and membership of every listed singleton. It uses standard Python only.

The finite computation in `finite/` checks all \(1\le n\le10^{10}\), including the overlap with the infinite certificate. `finite/result-A336431.json` is its previously recorded output. Its SHA-256 is `eae11498d909d5c8c69f5e6de54bc0a1d305cafb5dec06d93cd793881ef2c605`. To repeat the finite calculation, run `python finite/heptagonal_replay.py` with Python 3.11 or later and a C11 compiler. It generates a temporary 1.25 GB bitmap of practical numbers using the Stewart–Sierpiński criterion, exhausts the signed heptagonal indices for each remaining candidate, then rechecks the listed singleton witnesses independently by trial factorization. On Windows, set `A373421_LEAN_TOOLCHAIN` to an installed Windows Lean toolchain with Clang if the local compiler requires it. The unconditioned conjecture still requires excluding additional exceptions for the remaining residue classes.
