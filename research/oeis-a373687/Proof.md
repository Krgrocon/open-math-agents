# Every positive integer is practical plus two ordinary pentagonal numbers

Put \(P(k)=k(3k-1)/2\). Every positive integer \(n\) has a representation
\[
 n=t+P(j)+P(k),\qquad t>0\text{ practical},\quad j,k\ge0 .
\]
The all-positive assertion is explicitly conjectured in [Tran's A373687](https://oeis.org/A373687). Somu and Tran's [Theorem 2, JIS 2024](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) proves the sufficiently-large assertion for every polygonal order. Below, the finite check and an explicit tail overlap.

## Local certificate for a numerical interval

Take \(a\ge1,\ b\ge0,\ c\in\{1,7,11\}\). Put \(u=2^a3^b,\ S=uc,\ M=5S,\ z=4S^2\bmod5\in\{1,4\}\). Require \(5\le\sigma(u)+1\) and \(c\le6\sigma(u)+1\); these inequalities hold for every row of the certificate. Then \(M\) is practical: starting with \(2^a\), adjoin 3 repeatedly, then 5, then \(c\) if it is prime, using [Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). Its divisor sum is \(6\sigma(u)\) if \(c=1\) and \(6(c+1)\sigma(u)\) otherwise.

If \(24n+2-z\) is a square modulo 5, including zero, the whole interval
\[
 L=54S^2+1+P(5c-1)\ \le n\le\ M\sigma(M)=U
\]
has the claimed representation, subject only to that modular condition. Choose \(j\bmod5\) with \((6j-1)^2\equiv24n+2-z\). At \(c=7\) or 11, every residue is a sum of two squares: the set of squares and its translate-reflection each have \((c+1)/2\) elements and hence intersect. Write \(24n+2=v^2+w^2\bmod c\) and require \(6j-1\equiv w\bmod c\). There is no extra congruence if \(c=1\). The CRT gives \(0\le j<5c\). For \(n'=n-P(j)\), these choices guarantee \(24n'+1\equiv z\bmod5\), and \(24n'+1\) is a square modulo \(c\) when \(c>1\).

The polynomial \(3k^2-k-2n'\) has simple roots at 2 and 3 (modulo 3 its linear coefficient is nonzero). It therefore has roots modulo \(2^{a+1}\) and \(3^b\); the square discriminant gives a root modulo \(c\) when needed. CRT supplies a class \(k_0\bmod 2S\) with \(P(k_0)\equiv n'\bmod S\). At 5 the two roots differ by a square root of \(24n'+1\) divided by 3. Since that square root can be taken as \(12S\bmod5\), the two classes along \(k_0+2Si\bmod 2M\) have relative separation \(2\) or \(3\bmod5\) in \(i\). The maximum gap is \(6S\); thus one \(0\le k\le6S\) satisfies \(M\mid n'-P(k)\). We have \(P(k)\le54S^2<n'\) and \(n'-P(k)\le n\le M\sigma(M)\). One more application of the multiplier lemma gives the positive practical remainder \(n'-P(k)\).

## Uniform tail and finite start

For every \(n\bmod5\), at least one \(z\in\{1,4\}\) makes \(24n+2-z\) a square mod 5: \(\{1,4\}+\{0,1,4\}=\mathbb F_5\). It suffices to cover the same integers by the numerical intervals for each \(z\).

Let \(N=3{,}500{,}000\). The [exact intervals](certificate.json) cover every integer in \([N,16N+15]\) for each \(z\), in 9 rows for \(z=1\) and 11 rows for \(z=4\). The [verification program](verify.py) recomputes and checks the endpoints. If a row covers an integer \(t\), the row with \(a\) increased by 2 has the same \(z\), since \(S\) is multiplied by 4. Its new lower endpoint is at most \(16L\). Writing \(M=2^a v\) with \(v\) odd gives
\[
 (4M)\sigma(4M)=16M\sigma(M)+12M\sigma(v)\ge16U+15 .
\]
The practical-adjunction conditions are preserved. Thus the scaled row covers \(16t,\ldots,16t+15\). Induction on \(t\) or repeated division by 16 covers all \(n\ge N\) for both values of \(z\).

For \(1\le n\le N\) it suffices to use 3,755 distinct practical numbers \(2^i j\) with \(1\le j\le2^{i+1}=\sigma(2^i)+1\), omitting numbers exceeding \(N\). Start an integer bit mask with exactly these positions set. Shift and OR it by \(P(0),\ldots,P(1527)\), retaining positions at most \(N\). Then shift and OR that mask by \(P(0),\ldots,P(9)\). The result is exactly \(2^{N+1}-2\), with every positive position through \(N\) set. The first mask after one pentagonal summand misses 574,416 positive positions. All these checks use integer arithmetic only. Running "python verify.py" reproduces the finite verdict and full interval certificate.

This proof uses two nonnegative pentagonal indices throughout. It places no conclusion on the largest exception for a single nonnegative index.
