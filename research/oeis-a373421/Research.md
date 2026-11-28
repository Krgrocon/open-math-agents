# Practical numbers and one ordinary pentagonal number

For \(P(k)=k(3k-1)/2\), \(k\ge0\), the question asks whether 2671 is the
greatest positive integer that cannot be written as \(t+P(k)\) with
\(t\) a positive practical number. The authors reported a check through
\(10^8\). [OEIS A373421](https://oeis.org/A373421) · [Somu and Tran (2024)](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html)

We find exactly the following thirteen exceptions through **10,000,000,000
inclusive**:

\[
10,\ 15,\ 22,\ 27,\ 103,\ 114,\ 186,\ 244,\ 494,\ 619,\ 1154,\ 1854,\ 2671.
\]

The exhaustive scan generated all 582,798,892 positive practical numbers
in range using the ordered-prime-factor criterion, searched the ordinary
pentagonal summands, and exhausted every remaining index for every
reported exception. Two implementations of the summand search agreed.
The SHA-256 of the packed practical-number bitmap is
\( \texttt{572c2a3e99efee51d1d97f272ed140b5d16c1947b26651f3449a6775c29a98b5} \).
The finite replay archive contains the C source, independent audits, bounds
and exact result lists. [Finite verification](practical-polygonal-10b-replay.zip)

Writing \(E(X)\) for the number of exceptions up to \(X\), our analytic
argument gives \(E(X)\ll_\epsilon X^\epsilon\) for every \(\epsilon>0\).
The proof combines a congruence modulo 8, the arithmetic of practical
multipliers, quadratic root counts, Burgess character-sum bounds and
Heath-Brown's quadratic large sieve. Under GRH for real primitive Dirichlet
characters all sufficiently large integers have a representation.
The proposed maximum 2671 remains unproved. [Subpower estimate](Independent/composite-moduli.md) · [Conditional finiteness](Independent/mod-eight.md)

For a fixed splitting prime one also gets a direct elementary construction.
On a set of integers of natural density one the number of possible
pentagonal summands is at least \(\exp(c\log n/\log\log n)\) for an
absolute \(c>0\). [Construction](Density.tex) · [Multiplicity](Multiplicity.md)
