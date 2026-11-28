# Square divisors of the pentagonal discriminant

Let \(P(k)=k(3k-1)/2\) for nonnegative integers \(k\) and let \(D=24n+1\).

**Theorem.** For any prime \(p\ge5\), if \(p^2\mid D\) and \(n\ge6p^4\), then \(n\) is a practical number plus an ordinary pentagonal number. Both the threshold and the construction are uniform in \(p\).

Choose the largest power of two \(S\) such that \(6p^2S^2\le n\). Then
\[
  6p^2S^2\le n<24p^2S^2,\qquad p<2S.
\]
The polynomial \(3X^2-X-2n\) has a simple root modulo \(2\), and this root lifts to a root modulo \(2S\). Combine this choice with \(6k\equiv1\pmod p\) by the Chinese remainder theorem, taking \(0\le k<2pS\). We have \(P(k)\equiv n\pmod S\). The identity \(24(n-P(k))=D-(6k-1)^2\) and \(p\ge5\) give \(p^2\mid n-P(k)\). Moreover \(P(k)<6p^2S^2\le n\), so \(j=(n-P(k))/(Sp^2)\) is a positive integer with \(j<24S\).

The power of two \(S\) is practical, and \(p<2S=\sigma(S)+1\). Adjoin \(p\) twice using the practical multiplier lemma, obtaining the practical integer \(M=Sp^2\). Since \(\sigma(M)=(2S-1)(p^2+p+1)\ge31S\), applying that lemma with \(j\) proves that \(n-P(k)=Mj\) is practical. The multiplier lemma is [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf).

**Square-class consequence.** Fix a positive integer \(d\). All sufficiently large \(n\) with \(24n+1=d h^2\) are representable. Choose one prime \(p\mid36d-1\). Such a prime is at least five, is coprime to \(d\), and \((6d)^2\equiv d\pmod p\). If \(p\nmid h\), the nonzero square case follows from the fixed-prime theorem in the companion manuscript [Density.tex](../Density.tex). If \(p\mid h\), the theorem above applies once \(n\ge6p^4\). In particular, along any sequence of exceptions tending to infinity, the squarefree kernels of the discriminants tend to infinity.

**Boundary.** Squarefree discriminants satisfy none of the square divisibility hypotheses. Given any finite set of primes \(p\ge5\), prescribe a nonzero nonsquare modulo each \(p\) and \(1\) modulo \(24\). The resulting class is coprime to its modulus, so by Dirichlet's theorem it contains infinitely many primes \(D=24n+1\). These \(n\) evade the two criteria and may still have practical representations. The known computational check for the original problem extends through \(10^8\). [OEIS A373421](https://oeis.org/A373421)
