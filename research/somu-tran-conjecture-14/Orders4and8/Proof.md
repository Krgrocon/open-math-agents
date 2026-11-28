# A positive practical number plus two squares or two ordinary octagonal numbers

**Theorem.** For each integer \(n\ge1\), there are nonnegative integers \(j,k\) and a positive practical number \(m\) such that \(n=m+j^2+k^2\). There are also nonnegative \(j',k'\) and a positive practical \(m'\) such that
\[
 n=m'+(3j'^2-2j')+(3k'^2-2k').
\]

These are the cases \(s=4\) and \(s=8\) of Somu and Tran's Conjecture 14. Their Theorem 2 establishes eventual representation for every \(s>3\). The corresponding OEIS entries record finite checks through \(10^8\). Our effective bounds below are smaller, and the two included programs independently check them. [Original paper, §5](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) · [A373686](https://oeis.org/A373686) · [A374415](https://oeis.org/A374415)

## Four moduli for each order

Write \(F(x)=Ax^2+Bx\), where \((A,B)=(1,0)\) or \((3,-2)\). Take \(d=5\) in the first case and \(d=3\) in the second case. For any prime \(q\) from the appropriate table below and any integer \(e\ge0\), set
\[
 S=30d^e,\qquad M=qS,\qquad
 J=\begin{cases}15q-1 & A=1,\\5q-1&A=3.\end{cases}
\]
Every \(M\) is practical. The practical number 30 can be built by adjoining 2, 3 and 5 successively starting from 1. Then \(q\le73=\sigma(30)+1\) and each further multiplier \(d\) is at most the current divisor sum plus one. We use the practical multiplier lemma: if \(h\) is practical and \(1\le v\le\sigma(h)+1\), then \(hv\) is practical. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

Let \(G_q\) be the least integer such that every \(t\bmod q\) is of the form
\[
 t=w^2+y^2\pmod q,\qquad 1\le w<q,\quad \max(w,q-w)\le G_q.
\]
The values needed below are obtained simply by running through \(w=1,\ldots,q-1\) and the set of squares. We claim that **every** integer in the interval
\[
 L=A(G_qS)^2+F(J)+1\ \le n\le\ U=M(\sigma(M)+1)
\tag{1}
\]
has the required representation.

First choose \(j\) by residue conditions at the following primes.

* At 5, choose \(j\) so that \(F(k)\equiv n-F(j)\pmod5\) has a root with \(2Ak+B\ne0\bmod5\). Indeed every residue modulo 5 is a sum \(x^2+y^2\) with \(x\ne0\); the square set is \(\{0,1,4\}\). Use \(x=2Ak+B,\ y=2Aj+B\) and \(x^2+y^2=4An+2B^2\). Both \(2A\) and \(4A\) are units modulo 5.
* In the square case choose \(j\bmod3\) admitting \(k^2+j^2=n\bmod3\); this follows from the square set \(\{0,1\}\). In the octagonal case there is no restriction on \(j\) at 3: \(F(k)\equiv k\bmod3\) and \(F'(k)=6k-2\) is a unit there. Parity likewise imposes no restriction on \(j\) in either case since \(F(k)\equiv k\bmod2\).
* At \(q\) let \(w,y\) witness the definition of \(G_q\) for \(t=(4An+2B^2)/(AS)^2\bmod q\). Choose \(2Aj+B=ASy\bmod q\). The two residues \(k_+,k_-\) given by \(2Ak_\pm+B=\pm ASw\bmod q\) both solve \(F(k_\pm)+F(j)=n\bmod q\), and \(k_+-k_-=Sw\bmod q\).

CRT gives \(0\le j\le J\), because the specified moduli have product \(15q\) in the square case and \(5q\) in the octagonal case. Once the integer \(j\) has been chosen, the simple root at 5 lifts to every needed power of 5 in the square case. For octagons the simple root at 3 lifts through every needed power of 3. At each lift from \(\ell^h\) to \(\ell^{h+1}\) one chooses a translate by a multiple of \(\ell^h\) using the nonzero derivative. Combining with the remaining factors of \(S\) gives a solution \(k_0\bmod S\).

Now write \(k=k_0+Si\). The two allowed \(i\bmod q\) differ by \(w\), so the circular gaps between the two \(k\)-classes modulo \(M\) are \(Sw,S(q-w)\). At least one nonnegative representative is at most \(G_q S\). For this \(k\),
\[
 M\mid n-F(j)-F(k),\qquad 0<n-F(j)-F(k)\le M(\sigma(M)+1).
\]
Here \(F\) is increasing on the nonnegative integers, \(F(k)\le Ak^2\), and the strict positivity follows from (1). The multiplier lemma proves the claim.

## From four intervals to all larger integers

Here are the seed rows with \(e=0\). In every row \(M=30q\) and \(\sigma(M)=72(q+1)\).

| Order | \(q\) | \(G_q\) | \(L\) | \(U\) |
|---:|---:|---:|---:|---:|
| 4 | 13 | 10 | 127,637 | 393,510 |
| 4 | 17 | 12 | 194,117 | 661,470 |
| 4 | 29 | 19 | 513,257 | 1,880,070 |
| 4 | 53 | 33 | 1,610,537 | 6,183,510 |
| 8 | 29 | 19 | 1,036,621 | 1,880,070 |
| 8 | 41 | 25 | 1,811,941 | 3,720,750 |
| 8 | 53 | 33 | 3,148,861 | 6,183,510 |
| 8 | 73 | 41 | 4,935,461 | 11,670,510 |

For squares these intervals cover \([T,25T]\) with \(T=127{,}637\). For octagons they cover \([T,9T]\) with \(T=1{,}036{,}621\). Replacing \(S,M\) by \(dS,dM\) holds \(J,G_q\) fixed and gives \(L'\le d^2L-(d^2-1)\). Write \(M=d^h a\) with \(d\nmid a\). Multiplicativity gives \(\sigma(dM)=d\sigma(M)+\sigma(a)\). Since \(a\) contains \(6\) when \(d=5\), or \(10\) when \(d=3\), \(\sigma(a)+1\ge d\). Hence \(U'\ge d^2 U\).

Given \(n>d^2T\), apply strong induction to \(t=\lceil n/d^2\rceil\). A row covering \(t\) scales to a row covering every integer from \(d^2t-(d^2-1)\) through \(d^2t\), including \(n\). This proves the theorem above each finite threshold.

## Finite start and independent verification

For \(1\le m\le\lfloor\sqrt T\rfloor\), list the divisors of \(m\) in ascending order. Starting with reach \(u=0\), a divisor \(b\le u+1\) increases the fully representable interval of subset sums from \([0,u]\) to \([0,u+b]\). A later divisor greater than \(u+1\) leaves a gap there. When the reach is at least \(m\), \(m\) is practical. Set bits for all positive integers \(mt\le T\) with \(t\le\sigma(m)+1\) for each such \(m\).

Shift and union this mask by every \(F(j)\le T\), and shift and union once more by the first few \(F(k)\). The following are the exact counts. In both rows the final mask has every positive bit through \(T\).

| Order | Practical cores | Initial set bits | First indices | Missing after one summand | Second indices |
|---:|---:|---:|---:|---:|---:|
| 4 | 82 | 11,330 | 358 | 23,909 | 10 |
| 8 | 200 | 74,041 | 589 | 700 | 4 |

[check.py](check.py) reproduces every entry of [certificate.json](certificate.json). [independent.py](independent.py) classifies all practical integers up to each finite limit by prime factorization, checks the remaining targets individually after the first summand, and obtains the circular gaps directly by enumerating the roots of the ordinary polygonal polynomials for every residue and every possible invertible \(S\bmod q\). Both programs require only Python 3.10 or later. The [verification log](verification.log) records both successful checks.

~~~sh
python check.py --verify
python independent.py
~~~
