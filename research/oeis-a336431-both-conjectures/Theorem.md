# Sun's two conjectures on practical numbers and generalized polygonal numbers

Every positive integer is a positive practical number plus a generalized heptagonal number. Exactly 39 positive integers have a unique representation. Every positive integer is also a positive practical number plus a generalized pentagonal number. These are the two conjectures posed by Zhi-Wei Sun in the 2020 entry A336431. The proof of the first combines interval arguments with finite computations in C and Python. The second has a Lean 4.33.1 proof. [Sun's original statement and examples](https://oeis.org/A336431) · [Project statement registration](https://github.com/lefttosolve2/open-math-agents/pull/31567)

Here a positive integer \(p\) is practical if each integer from 1 through \(p\) is the sum of a subset of its distinct positive divisors. The polygonal index ranges over all integers, including 0 and negative indices. Write \(G(k)=k(5k-3)/2\) and \(P(k)=k(3k-1)/2\).

## Heptagonal representations

Let \(K(n)=\#\{k\in\mathbb Z:n-G(k)>0\text{ and practical}\}\). This is finite because \(G(k)\ge k^2\) for integer \(k\), and different indices cannot produce the same polygonal value. Indeed \(2(G(k)-G(j))=(k-j)(5(k+j)-3)\).

The integers with \(K(n)=1\) are

~~~
1, 3, 4, 7, 10, 11, 14, 18, 23, 26, 27, 44, 51,
53, 65, 68, 77, 80, 92, 125, 143, 170, 179, 182, 185, 191,
206, 296, 362, 383, 425, 437, 674, 1340, 1622, 2273, 2558, 3167, 5591.
~~~

For example, the last of these has \(5591=2752+G(34)\). To prove this is the full list, use three overlapping or adjacent ranges.

| Positive integers covered | Conclusion | Evidence |
|---|---|---|
| \(1\le n\le10^{10}\) | \(K(n)=1\) on the displayed list, \(K(n)\ge2\) elsewhere | Exact practical-number sieve, shifted bitmaps, and full enumeration of indices wherever the first pass found fewer than two |
| \(10^{10}<n\le171\,798\,691\,840\,000\,000\,000\,000\) | \(K(n)\ge2\) | 5,500 closed radial bands, congruences at 17 primes, and two explicit practical complements for every residual integer |
| \(10^{23}\le n\) | \(K(n)\ge2\) | 193 closed seed intervals, extended to every larger radius by doubling |

The finite proof uses \(R=\sqrt{2n/5}\). For a practical modulus \(q\), if \(q\mid n-G(k)\) and \(1\le(n-G(k))/q\le\sigma(q)+1\), then this complement is practical. For \(q\) supported on 2 and 5, suitable roots of \(5k^2-3k-2n\) can be lifted one prime digit at a time. The two parity classes give different indices. The finite certificate first detects all locations where these roots could fail to yield two indices, then lifts the roots to further powers of 5 and applies the prime congruences. This leaves 39 residual inputs across the middle range. Each has two direct witnesses. Their values and indices are in the certificate. [Finite argument](Finite.md) · [Practical multiplier lemma, Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

For the unbounded range, every real shift in each seed band \([l,u]\) has a translate by some \(2q\), with \(q=2^e5^f\), in a closed interval ensuring the same practical multiplier test. Exact integer computations cover \([200\,000\,000\,000,400\,000\,000\,000]\) in the radius variable. Doubling the radius and each modulus preserves the inequalities, so all larger radii are covered. The associated integer lower endpoint is \(10^{23}\), strictly below the finite upper endpoint. Consequently the three rows prove the stated classification for every positive integer. [Infinite-range argument](Tail.md)

## Pentagonal representations

Every positive \(n\) has \(n=p+P(k)\) with \(p\) positive practical and \(k\in\mathbb Z\). Explicit pairs cover \(n\le3480\). For larger \(n\), four practical moduli provide overlapping intervals starting at 3481. The divisibility and size bounds survive the change of scale by four, so the intervals cover all larger integers by induction. The Lean proof checks the finite data and the unbounded induction. [Pentagonal argument](Pentagonal.md) · [Lean source](Pentagonal.lean)

## Verification

The [complete archive](a336431-complete.zip) contains all three replay packages and a standard-library consistency checker. The finite package's command for the full replay is <code>python verify_joined.py --initial</code>. The optional <code>--reference</code> flag also reruns its separate Python implementation of the root intersections. The tail package's <code>python verify.py upper200.json</code> independently recomputes the 193 bands. The pentagonal package includes its Lean source, local checker verdict and witnesses. The first conjecture's full computational certificate is available for independent replay. Formalization of that complete certificate in Lean is ongoing.
