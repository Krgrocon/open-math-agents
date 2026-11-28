# A practical number and one generalized pentagonal number

Every positive integer \(n\) can be written as \(t+k(3k-1)/2\) for a positive practical number \(t\) and an integer \(k\). This is Zhi-Wei Sun's Conjecture 2 in [OEIS A336431](https://oeis.org/A336431). Conjecture 1, in the same entry, concerns generalized heptagonal numbers and also asserts a list of uniquely represented integers. The result below establishes Conjecture 2 alone.

Write \(P(k)=k(3k-1)/2\). If \(m\) is practical and \(1\le j\le \sigma(m)+1\), then \(mj\) is practical. Here \(\sigma\) is the sum of the positive divisors. The multiplier lemma is recorded in [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf).

## A scalable interval

Suppose \(m\ge 3\) is practical and, for every \(n\), the polynomial \(3k^2-k-2n\) has a root modulo \(2m\). Choose a representative of such a root with \(-m\le k\le m\). Then \(m\mid n-P(k)\), and \(0\le P(k)\le (3m^2+m)/2\). Consequently the whole integer interval
\[
  L(m)=\lfloor(3m^2+m)/2\rfloor+1
  \ \le n\le\ U(m)=m(\sigma(m)+1)
\]
is represented. Indeed \(j=(n-P(k))/m\) is positive and at most \(\sigma(m)+1\), so its product with \(m\) is practical.

These hypotheses persist on doubling \(m\). Practicality follows from the multiplier lemma. Write \(f(x)=3x^2-x-2n\). If \(f(k)=2mt\), the quotients \(f(k)/(2m)\) and \(f(k+2m)/(2m)\) have opposite parity since their difference is \(6k+6m-1\). One of the two arguments is a root modulo \(4m\). Also \(\sigma(2m)\ge 2\sigma(m)+1\), since 1 and the distinct divisors \(2d\) for \(d\mid m\) occur in the divisor sum. Thus \(U(2m)\ge4U(m)\). The numerator \(3m^2+m\) is even, and a direct calculation gives \(L(2m)\le4L(m)-3\). Every \(t\) in the original interval therefore supplies the four integers \(4t-3,\ldots,4t\) in the doubled interval.

## Four initial intervals

| \(m\) | \(\sigma(m)\) | \(L(m)\) | \(U(m)\) |
|---:|---:|---:|---:|
| 48 | 124 | 3481 | 6000 |
| 54 | 120 | 4402 | 6534 |
| 64 | 127 | 6177 | 8192 |
| 72 | 195 | 7813 | 14112 |

Each \(m\) has the form \(2^a3^b\) with \(a\ge1\) and is practical by repeated application of the multiplier lemma. Exhausting \(k\bmod 2m\) confirms that \(P(k)\) takes every residue modulo \(m\) in all four rows. Together the intervals cover 3481 through \(4\cdot3481\). For any larger \(n\), apply strong induction to \(\lceil n/4\rceil\), then double its interval. This covers all \(n\ge3481\).

For \(1\le n\le3480\) it suffices to use practical summands \(2^e j\) with \(0\le e\le11\) and \(1\le j\le2^{e+1}\), and pentagonal indices \(-50\le k\le50\). The multiplier lemma applies because \(\sigma(2^e)+1=2^{e+1}\). The [verification program](verify_pentagonal.py) finds a witness for each integer and checks it by substitution. Running it without arguments also compares the regenerated rows to the [Lean witness table](Witnesses.lean) and the [interval certificate](pentagonal-certificate.json). The complete theorem is stated in [Conjecture2.lean](Conjecture2.lean).
