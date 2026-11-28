# Restricted decimal squares and periodic words

Let $D=\{0,1,4,7\}$. The sequence starts with \(a(1)=0\). Its odd-index formula gives \(a(5)=1000\), \(a(7)=10000\), and \(a(9)=100000\), as listed. If the only terms with nonzero units digit are 1 and 1071, inserting zeros at the end gives precisely two families besides 0. Since \(1000<1071<10000\), merging the families gives both of Israel's index formulas with the stated offset. The registered target is the classification of terms with nonzero units digit. [OEIS source](https://oeis.org/A136863) · [Frozen formal statement](https://github.com/lefttosolve2/open-math-agents/blob/43f769931b508409b41595ba9dc82d2a98868d2c/statements/oeis-a136863.lean)

The 2025 source reports exhaustive verification through \(10^{30}\). A project reduction reports an exhaustive search below \(10^{46}\) and proves the classification for roots with at most three nonzero decimal digits. A further reduction splits one case into three congruence classes. [Prior sparse theorem and computation](https://github.com/lefttosolve2/open-math-agents/pull/9950) · [Later reduction](https://github.com/lefttosolve2/open-math-agents/pull/30298)

## Periodic leading strings with an arbitrary fixed preperiod

Suppose decimal expansions of a nonterminating rational \(x\ge0\) and \(x^2\) contain only digits of \(D\). In fact it suffices that all sufficiently late digits of both belong to \(D\). Then the largest prime factor other than 2 and 5 of the reduced denominator of \(x\) is a base-10 Wieferich prime \(P\ge7\), meaning \(10^{P-1}\equiv1\pmod{P^2}\).

Multiplying \(x\) by a sufficiently large power of 10 leaves \(z=a/q\) in lowest terms with \(q>1\) coprime to 10. This shift can move the start of both restricted tails before the decimal point. Put \(d=\operatorname{ord}_q(10)\) and \(g=(10^d-1)/q\). The fractional parts of \(10^{dj}z^2\), \(j\ge0\), form a uniformly spaced set of

$$H=q/\gcd(q,g)$$

points on the unit circle. Indeed, \((1+qg)^j\equiv1+jqg\pmod{q^2}\) and \(\gcd(a,q)=1\). Each first fractional digit belongs to \(D\). The open interval \((0.2,0.4)\) avoids them all. For \(H>5\) its length exceeds the gap \(1/H\), an impossibility. Since \(H\) is coprime to 10, it follows that \(H=1\) or \(3\).

Let \(P\) be the largest prime factor of \(q\), with exponent \(e\). Then \(v_P(d)\le e-1\). For every smaller prime power \(p^f\Vert q\), its Euler totient \(p^{f-1}(p-1)\) is prime to \(P\). The \(P\)-part of the totient of \(P^e\) is \(P^{e-1}\). The order modulo \(q\) divides the least common multiple of these totients. If \(P\ge7\) were non-Wieferich, then \(v_P(10^{\operatorname{ord}_P(10)}-1)=1\). Lifting the exponent at \(P\) gives \(v_P(10^d-1)=1+v_P(d)\le e\). The reverse inequality follows from \(q\mid10^d-1\). Thus \(P\nmid g\) and \(P\mid H\), a contradiction.

If \(P=3\), then \(q=3^e\). For \(e=1\), the tail of \(z\) is all 3s or all 6s. For \(e\ge2\), \(v_3(10^m-1)=2+v_3(m)\) gives \(d=3^{e-2}\), \(3\nmid g\) and \(H=3^e\ge9\). This proves the assertion.

For a purely periodic decimal tail of period \(w\), the denominator \(q\) divides \(10^w-1\). For \(1\le w\le50\) the union of the prime factors of these numbers contains 110 primes, of which only 3 satisfies the Wieferich congruence. The [standalone verifier](verify_periods.py) checks exact factorizations and complete recursive Lucas primality certificates using the [13,424-byte certificate](periods.json). Run the verifier with Python 3; no additional packages are required.

Consequently a family of arbitrarily long valid decimal roots cannot begin with a fixed string followed by increasingly many repetitions of a fixed nonzero word of period at most 50, regardless of subsequent suffixes. After normalizing by the appropriate power of 10, the limiting real rational \(x\) has that nonterminating tail. The limit of the normalized squares is \(x^2\). The set of numbers in \([0,1]\) possessing a decimal expansion with digits in \(D\) is closed, as the continuous image of the compact sequence space \(D^{\mathbb N}\). Terminating limits do not arise for a nonzero repeating \(D\)-word: it is neither all 0s nor all 9s. This conclusion concerns a prescribed periodic prefix; it allows aperiodic digit strings.

## Any single word repeated from end to end

Take any width \(w\), put \(X=10^w\), and let \(0<B<X-1\) be a word (with leading zeros allowed). Define

$$H=\frac{X-1}{\gcd(X-1,B^2)},\qquad k_T=B\frac{X^T-1}{X-1}.$$

If \(T\ge H\), the square \(k_T^2\) has a digit outside \(D\). No bound on \(w\) or number of nonzero digits is required. Write \(y=B^2/(X-1)^2\), \(Y=X^H\) and \(A=y(Y-1)\). Then \(A\) is an integer since \((Y-1)/(X-1)=1+\cdots+X^{H-1}\equiv H\bmod X-1\). Also \(0<A<Y-1\).

When \(T=H\), \(k_T^2=A(Y-1)=(A-1)Y+(Y-1-(A-1))\). The two \(wH\)-digit blocks are 9-complements. This contradicts \(D\cap(9-D)=\varnothing\), even when a block is padded with zeros.

When \(T>H\), put \(S=X^T\). The top \(wH\) digits of \(k_T^2\), after padding to total width \(2wT\), form \(A\), since

$$Yk_T^2/S^2=Yy-Yy(2/S-1/S^2),\qquad Yy=A+y,\qquad 0<Yy(2/S-1/S^2)<y.$$

Here \(S\ge10Y\). Since \(k_T^2(Y-1)=A(S-1)^2\), reduction modulo \(10Y\) gives \(k_T^2(Y-1)\equiv A\bmod 10Y\). In particular \(k_T^2=Yb+(Y-A)\) for an integer \(b\). Substitution back gives \(b\equiv-1-A\bmod10\). The digit at position \(wH\) from the right is therefore the 9-complement of the last digit of the upper block \(A\). At least one is forbidden.

## Three or four separated arbitrary-size coefficient blocks

Consider \(n=\sum_{i=0}^m A_iX^i\), with \(X=10^L\), all \(0<A_i<X\), and each raw coefficient \(C_j=\sum_{u+v=j}A_uA_v<X\). Thus the blocks do not exchange carries, and every \(A_i,C_j\) individually must use \(D\).

For \(m=3\), no such \(n\) exists. Write \(v_i\) for the number of trailing zeros of \(A_i\). The stripped end digits of \(A_0,A_3\) must be 1, by their squares. Those of \(A_1,A_2\) must be 7, by \(2A_0A_1,2A_2A_3\). Looking at the lowest nonzero position in \(A_1^2+2A_0A_2\) gives \(v_0+v_2<2v_1\); otherwise it contains 9 or 3. Similarly \(v_1+v_3<2v_2\). In \(2A_0A_3+2A_1A_2\), an inequality of valuations produces 2 or 8, forcing \(v_0+v_3=v_1+v_2\). This contradicts the sum of the strict inequalities.

For \(m=2\), such a root cannot be the smallest counterexample. Its stripped endpoints \(s,t\) must equal 1 or 1071 since their squares occur as independent blocks. The stripped middle block \(b\) ends in 7 by \(2sb\). The two pieces of \(A_1^2+2A_0A_2\) must have equal trailing-zero counts: otherwise the lower end digit is 9 or 2. After stripping the common zeros, \(2sb,2tb,b^2+2st\) must all use \(D\).

If either endpoint is 1, \(2b\) forces \(b\equiv7\bmod100\). Two unit endpoints give \(b^2+2\equiv51\bmod100\). Mixed endpoints give \(2142b\equiv94\bmod100\). With two 1071 endpoints, \(2142b\) forces \(b\equiv17\) or \(47\bmod100\); the latter gives \(b^2+2(1071)^2\equiv91\bmod100\). In the former case \(2142b\bmod1000\) forces \(b\equiv17\bmod1000\), since the other allowed hundreds digits give 614, 214, or 814. Now \(b^2+2(1071)^2\equiv371\bmod1000\), again impossible.

These obstructions leave the unrestricted set equality and the three project carry cases unresolved.
