# Ordinary pentagonal sums on 65 square-divisor progressions

Let \(P(k)=k(3k-1)/2\), where \(k\) is a nonnegative integer, and \(D=24n+1\). If \(p^2\mid D\) for any prime \(5\le p\le331\), every positive \(n\) except **15 and 22** is a positive practical number plus \(P(k)\). Adding these progressions to the [previous explicit classes](../Effective/Proof.md) classifies a set of natural density **0.8816697144163762**. Its complete list of exceptions is **10, 15, 22, 27, 103, 114, 244, 494**. The conjectured maximum exception over all inputs in [OEIS A373421](https://oeis.org/A373421) remains open.

## A row for each scale

Take \(B=162\cdot2^j\) for \(j\ge0\). The number \(B\) is practical by starting with a power of two and adjoining 3 four times. We use the practical multiplier lemma that if \(m\) is practical, so is \(mt\) for \(1\le t\le \sigma(m)+1\). Since \(162\mid B\), \(\sigma(B)\ge\sigma(162)=363\). The lemma admits \(p\) twice, so \(M=Bp^2\) is practical. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

We seek \(M\mid n-P(k)\). For the \(p^2\) part impose \(6k\equiv1\pmod p\), using \(24(n-P(k))=D-(6k-1)^2\). For the \(B\) part impose \(F(k)=3k^2-k-2n\equiv0\pmod{2B}\). Modulo 2 both roots are simple, since \(6k-1\) is odd. Modulo 3 there is one simple root. Lifting to the prime powers and using the Chinese remainder theorem supplies two classes modulo \(2Bp\). Each has a nonnegative representative \(k<2Bp\). Thus every \(n\) in the closed interval
\[
 6B^2p^2\ \le n\le U(B)=Bp^2(\sigma(Bp^2)+1)
\]
with \(p^2\mid D\) has a representation. Indeed \(P(k)<6B^2p^2\), the remainder is positive, and its quotient by \(M\) is at most \(\sigma(M)+1\).

For \(j=0\), the two CRT classes agree modulo \(81p\) and have opposite parity. Their separation on the circle of length \(324p\) is an odd multiple of \(81p\), so the larger gap is \(243p\). At least one representative satisfies \(0\le k<243p\). The first row therefore starts as soon as \(2n\ge3(243p)^2\). At \(p=331\) this bound already holds for \(n=10^{10}\).

For every \(j\), coprimality gives \(\sigma(Bp^2)=\sigma(B)(1+p+p^2)\ge31B\). Hence \(U(B)\ge31B^2p^2>6(2B)^2p^2\). Successive rows overlap and their upper endpoints grow without bound. The [verified finite interval](../Finite/README.md) through \(10^{10}\) then completes the argument. Of its thirteen exceptions, precisely 15 and 22 have \(D\) divisible by the square of one of these 65 primes.

## Density and reproducibility

For \(p\ge5\), \(D=24n+1\) is uniform modulo \(p^2\). The event that \(D\) is a nonzero square modulo \(p\) has probability \((p-1)/(2p)\). The disjoint event \(p^2\mid D\) has probability \(1/p^2\). The Chinese remainder theorem gives independence across primes. The [exact rational calculation](effective_square_divisors.py) enumerates the seven split-prime conditions from the previous theorem and includes all 65 square-divisor events. It also checks the two CRT offsets for every \(n\bmod162\) and admissible prime and compares the exceptional sets against the independently checked finite list.
