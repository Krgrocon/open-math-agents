# A lower bound for the first pentagonal index

Let \(P(k)=k(3k-1)/2\), and let \(\ell(n)\) denote the least nonnegative \(k\) for which \(n-P(k)\) is practical, whenever \(n\) has such a representation. There is an absolute constant \(c>0\) and an unbounded sequence of representable \(n\) for which
\[
  \ell(n)> c\,\frac{\log n}{\log\log n}.
\]

Fix \(K\ge2\), let \(L=\lceil\log_2(K+2)\rceil\), and put \(Y=64(K+1)L\). Let \(\mathcal G\) consist of all \(2^a3^b\) in \([Y,3Y)\). There are at most two choices of \(a\) for each \(b\), so \(|\mathcal G|\le2(2+\log_2Y)\). A positive integer whose \(2,3\)-part is at least \(Y\) has a divisor in \(\mathcal G\), by multiplying factors \(2,3\) one at a time until the product first reaches \(Y\).

Take \(B=2^{\lceil\log_2(3Y)\rceil}3^{\lceil\log_3(3Y)\rceil}\). Every member of \(\mathcal G\) divides \(B\). For each \(k\in[0,K]\) and \(m\in\mathcal G\), the proportion of residues \(n\) modulo \(B\) with \(m\mid n-P(k)\) is exactly \(1/m\). The union of these bad sets occupies at most
\[
  (K+1)|\mathcal G|/Y
  \le (4L+16)/(64L)<1,
\]
using \(\log_2Y\le 2L+6\). Fix one remaining class modulo \(B\).

For each prime \(5\le p\le3Y+1\), prescribe a nonzero nonsquare for \(24n+1\bmod p\). Choose a prime \(3Y+1<r\le2(3Y+1)\) by Bertrand's postulate and prescribe \(24n+1\equiv0\pmod{r^2}\). Together with the class modulo \(B\), these conditions specify a class modulo
\[
  Q=B r^2\prod_{5\le p\le3Y+1}p.
\]
Let \(n\) be its first positive member greater than \(\max(P(K)+Y,6r^4)\). The theorem on [square divisors of the discriminant](ramified.md) guarantees an ordinary pentagonal representation for this \(n\).

For \(0\le k\le K\), set \(t=n-P(k)>Y\). Its entire \(2,3\)-part \(A\) is less than \(Y\), so \(t/A>1\). All prime factors of \(t/A\) exceed \(3Y+1\), since \(24P(k)+1=(6k-1)^2\). But \(\sigma(A)<3A<3Y\). Indeed the factors in \(\sigma(A)/A\) are bounded above by \(2\) and \(3/2\), respectively. The smallest prime dividing \(t/A\) therefore exceeds \(1+\sigma(A)\). The integer \(1+\sigma(A)\) cannot be a sum of distinct divisors of \(t\): divisors supported on \(A\) sum to at most \(\sigma(A)\), and all other divisors are larger than \(1+\sigma(A)\). Thus \(\ell(n)>K\).

Finally \(B\le54Y^2\), \(r=O(Y)\), and the elementary primorial bound \(\prod_{p\le z}p\le4^{z}\) gives \(Q\le\exp(O(Y))\). By construction \(n\le Q+1+\max(P(K)+Y,6r^4)=\exp(O(K\log K))\). Inverting this inequality gives the assertion. The selected \(n\) tend to infinity because \(n>6r^4\) and \(r>3Y+1\).
