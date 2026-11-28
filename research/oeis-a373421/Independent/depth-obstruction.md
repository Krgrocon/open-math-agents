# A polynomial lower bound for smooth-modulus certificates

Here a certificate means a practical \(M=2^a3^b\), an integer \(k\ge0\), and \(n-P(k)=Mt\) with \(1\le t\le \sigma(M)+1\). There is an absolute \(c>0\) and an unbounded sequence of **representable** \(n\) for which every such certificate, if one exists, has \(3^b>c n^{1/4}\).

Take \(X=2^A\), where \(A\) is a sufficiently large multiple of four. Let \(q=3^B\) be the greatest power of \(81\) at most \(\sqrt X/100\), so \(\sqrt X/8100<q\le\sqrt X/100\). Set
\[
 K=(1+8X-9q)/6,\qquad n=P(K)-3q^2.
\]
The numerator defining \(K\) is even and divisible by three, so \(K\) is an integer. Also \(K/X\to 4/3\), \(n/X^2\to 8/3\), and, for all sufficiently large \(A\),
\[
 n-P(K-1)=3K-2-3q^2> 3X+\sqrt X.
\]
For example \(3K-2-3q^2=4X-(9q+3)/2-3q^2\), and \(q^2\le X/10000\). Thus every possible index is at most \(K-1\). The displayed lower bound excludes all \(M\le\sqrt X\), since \(\sigma(M)<3M\).

The identities
\[
  P(K+q)-n=4Xq,\qquad P(K+2q)-n=8Xq
\]
follow by expanding \(P\). Thus \(K+q,K+2q\) are pentagonal roots modulo \(2Xq\). If \(a\le A+1,\ b\le B\), all indices \(k\) for which \(M\mid n-P(k)\) belong to one of the two classes \(K+q,K+2q\pmod{2M}\). To see this, \(3k^2-k-2n\) has exactly two roots modulo \(2^{a+1}\), one of each parity, and one simple root modulo \(3^b\). The two displayed roots differ by the odd multiple \(q\) of \(3^b\), giving exactly the two possibilities by CRT. The same description holds for \(a=0\), with the two parities modulo two.

For \(M>\sqrt X\) and \(k\le K-1\), this forces \(h=K-k\ge2M-2q\ge1.98M\). Since \(k\ge0\),
\[
  n-P(k)=P(K)-P(k)-3q^2
     \ge (3h^2-h)/2-3q^2 >3M^2+M
\]
for all sufficiently large \(X\). This exceeds \(M(\sigma(M)+1)\). If \(a>A+1\), divisibility by \(M\) would imply divisibility by \(2X\); its two roots modulo \(4X\) are again \(K+q,K+2q\). These both lie in \((K,4X)\) for large \(X\), leaving no index in \([0,K-1]\).

Consequently any successful certificate has \(3^b>q\gg n^{1/4}\). Finally \(24n+1=64X^2-144Xq+9q^2\equiv4\pmod5\), because \(X,q\equiv1\pmod5\). The [fixed split-prime theorem](../Density.tex) guarantees actual representations for all sufficiently large members of this sequence. Their failure of the bounded ternary-depth method therefore coexists with positive solutions of the original problem.
