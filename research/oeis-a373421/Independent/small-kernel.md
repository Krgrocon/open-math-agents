# An unconditional family with growing squarefree kernel

There is an absolute constant \(c>0\) such that every sufficiently large \(n\) satisfying
\[
 24n+1=d u^2,\qquad d\ \text{squarefree},\qquad d\le e^{c\sqrt{\log n}}
\]
is the sum of a positive practical number and one ordinary pentagonal number.

This uses the auxiliary prime that makes the root phases double. Existence of the auxiliary prime here is unconditional by [Thorner and Zaman, Theorem 1.1 and (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878).

**Prime in an interval.** For fixed \(c_2>0\) there exists an absolute sufficiently small \(\kappa>0\) such that, for large \(T\), every reduced class modulo \(q\le T^\kappa\) contains a prime in \([T,T+c_2T/\log T]\). More strongly, the sum of the logarithms of such primes exceeds \(T^{4/5}\) for large \(T\). In the cited theorem take \(x=T+h,\ h=c_2T/\log T\). Their (1.7) and the effective \(1-\beta_1\gg q^{-1/2}\) give \(\lambda h/\phi(q)\gg T^{1-3\kappa/2}/\log T\), also in the possible exceptional-zero case. Their hypothesis is satisfied for small enough \(\kappa\) (their maximum value of \(\theta\) is \(32/37\)). Their relative error term is at most \(C\exp[-c_1/(\kappa+o(1))]\); taking \(\kappa\) a sufficiently small fixed constant makes this less than \(1/2\). The case with no exceptional zero is included by putting \(\lambda=1\).

**Splitting and doubling.** Choose a prime \(p\mid36d-1\). Then \(p\ge5,\ p\le36d,\ p\nmid d\), and \(d\) is a nonzero square modulo \(p\). If \(p\mid u\), then \(p^2\mid24n+1\) and \(n\ge6p^4\) for all sufficiently large \(n\), giving a representation by the [ramified-prime lemma](ramified.md). Hence assume \(p\nmid u\).

Take \(J=\lceil\log_2 p\rceil+2\) and \(T=2^t\) to be the greatest power of two at most \(n^{1/(16J)}\). Write \(\eta=\tfrac12\log(33/32)>0\). Set \(q=4dp\). One has
\[
  \log q/\log T \ll \log^2(2d)/\log n.
\]
Since \(d\le e^{c\sqrt{\log n}}\), one can choose \(c\) so small that \(q\le T^\kappa\) and \(J\le\log T\) for all large \(n\). Use the fixed \(c_2=\eta/8\) in the interval theorem. The reduced congruences
\[
 r\equiv1\pmod{4d},\qquad r\equiv T/2\pmod p
\]
combine by CRT. They yield a prime \(r\in[T,T(1+\eta/(8J))]\) with \(r\nmid 24n+1\): discard all primes dividing that integer, whose logarithms sum to at most \(\log(24n+1)=o(T^{4/5})\), since \(\log T\gg\sqrt{\log n}\). As \(d\) is odd (in fact \(d\equiv1\bmod24\)), quadratic reciprocity yields \((d/r)=1\). This also holds trivially if \(d=1\).

The scales \(T^j r^{J-j}\), \(0\le j\le J\), have ratio between largest and smallest at most \(e^{\eta/8}\), and largest \(O(n^{1/16})\). Choose a single \(U=2^a3^b\), \(a,b\ge4\), so that every \(M_j=pUT^jr^{J-j}\) belongs to \((\sqrt{4n/11},\sqrt{3n/8})\). The permitted interval for \(\log U\) has length at least \(7\eta/8\) and tends to infinity. Thus existence follows from the density of the additive semigroup of \(\log2,\log3\) on every interval of fixed positive width sufficiently far out. Moreover \(U\gg n^{7/16}/p>\max(p,r)\) for all large \(n\).

The practical multiplier lemma first adjoins \(T^j\) one prime factor at a time to \(U\), then adjoins each \(r\) and finally \(p\), making each \(M_j\) practical. The divisor-sum ratio exceeds \(11/4\) already from its 2 and 3 parts. Because \(r\) is a nonzero splitting prime of \(24n+1\), the quadratic congruence for \(P(k)=n\) lifts to every power of \(r\). The simple-root lifts at 2 and 3 thus give a solution modulo \(M_j/p\) with step size \(2M_j/p\).

For a fixed nonzero square root \(v\) of \(24n+1\bmod p\), the separation between the two acceptable \(p\)-lifts, measured in these steps, is \(v/(6UT^jr^{J-j})\bmod p\). Read in decreasing \(j\) these phases double, by \(T/r=2\bmod p\). Any nonzero phase reaches \([p/3,2p/3]\) within \(J\) doublings: put \(s=\min(v',p-v')\) for the initial phase and double \(s\) until it first reaches \(p/3\). For that \(j\), one pentagonal root satisfies \(0\le k\le4M_j/3\). We have \(P(k)<n\) and \(1\le(n-P(k))/M_j<11M_j/4<\sigma(M_j)\). The practical multiplier lemma now gives the representation.
