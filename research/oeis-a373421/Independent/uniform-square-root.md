# A uniform square-root bound for the number of exceptions

Let \(\mathcal E\) consist of the positive integers which are not the sum of a positive practical number and one ordinary pentagonal number \(P(k)=k(3k-1)/2,\ k\ge0\). There is an absolute constant \(C\) such that for every \(x\ge0,\ H\ge1\),

\[
 \#(\mathcal E\cap[x,x+H])\le C\sqrt H .
\]

In particular \(E(X)\ll\sqrt X\). The proof uses different smooth scales for different square roots of the discriminant at the same prime. It does not show the finiteness of \(\mathcal E\).

## Representations on a fixed interval

Fix \(h=1/64\) and initially assume \(H\le hx\). On the entire interval \([x,x+H]\) the following is sufficient. Let \(p\ge23\) be prime with \(p\le x^{1/4}/2\), and choose \(S=2^a3^b\) with \(a,b\ge4\) so that

\[
 \ell_x=\sqrt{4(1+h)x/11} < pS < u_x=\sqrt{3x/8}.
\]

Then every \(n\) for which \(24n+1\equiv r^2\bmod p\) and the fractional part of \(r(6S)^{-1}/p\) is in \([1/3,2/3]\) is represented. Here and below the argument of the fractional part means the residue modulo \(p\), divided by \(p\). For the proof, the two roots of \(P(k)\equiv n\bmod p\) differ by \(r/3\bmod p\). Fix a solution \(k_0\bmod 2S\) to \(P(k)\equiv n\bmod S\), which exists by the simple-root lifts of \(3k^2-k-2n\) at 2 and 3. Among \(k_0+2Sj\bmod 2pS\) there are two admissible solutions, and their larger circular gap is at most \(4pS/3\). One has a representative with \(0\le k\le 4pS/3\). Thus \(P(k)\le 8(pS)^2/3<x\). The number \(S\) is practical, \(p\le S\), so \(pS\) is practical. Moreover \(\sigma(pS)>(11/4)pS\), by the elementary divisor sum of \(2^a3^bp\). Since \(1\le(n-P(k))/(pS)<(11/4)pS\), the multiplier lemma proves \(n-P(k)\) practical. See [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf).

Write \(\eta=\log(u_x/\ell_x)>0\), an absolute constant. Every sufficiently far interval of a fixed positive width contains some \(a\log 2+b\log3\), with \(a,b\ge4\). This follows from a finite net of multiples of \(\log2\bmod\log3\) and a nonnegative translate by a multiple of \(\log3\). In particular a single \(S\) as above gives at least \(p/7\) represented classes for all \(p\ge23\), by pairing \(j\) with \(-j\) among \(\lceil p/3\rceil\le j\le\lfloor2p/3\rfloor\).

## Capturing nearly all nonzero squares

For large \(p\) put \(R=\sqrt p\). For each even integer \(b\) in \(0\le b\le\log R/\log3\), take \(a=\lfloor\log_2(R/3^b)\rfloor\ge0\). Retain the pairs for which
\[
  R e^{-\eta/3}\le t_i=2^{a_i}3^{b_i}\le R .
\]
There are \(m\gg\log p\) retained pairs uniformly in \(p\), with \(m=O(\log p)\) trivially. Indeed the fractional part of \(\log_2 R-b\log_2 3\) need only belong to a fixed open subinterval of \([0,\eta/(3\log2)]\). Multiples of \(2\log_2 3\) modulo 1 form a dense orbit. A finite initial segment of this orbit has maximal circular gap smaller than the subinterval length. Every translate of that segment meets the subinterval, so each fixed-length block of even \(b\)'s contains a retained pair, independently of the starting phase.

The permissible interval for \(\log T\) such that \(\ell_x<pTt_i<u_x\) simultaneously for all \(i\) has width at least \(2\eta/3\). Its lower endpoint tends to infinity uniformly in \(p\le x^{1/4}/2\), since \(\ell_x/(pR)\gg\sqrt x/p^{3/2}\gg x^{1/8}\). Choose \(T=2^{a_0}3^{b_0}\) with \(a_0,b_0\ge4\) in this interval, using the finite-net fact above. All scales \(S_i=Tt_i\) are available.

Let \(C=2^{\max_i a_i}3^{\max_i b_i}\le R^2\), and put \(f_i=C/t_i\le e^{\eta/3}R\). The integers \(f_i\) have no nontrivial relation \(\sum_i c_if_i\equiv0\bmod p\) with integer coefficients \(|c_i|\le3\). Indeed \(3m\max f_i<p\) for large \(p\), upgrading the congruence to an integer equality. The 3-adic valuations of the \(f_i\) are distinct even integers. For nonzero \(c_i\) its 3-adic valuation is 0 or 1, so the nonzero summands \(c_if_i\) still have pairwise distinct 3-adic valuations. Their sum cannot vanish.

For real \(t\), put \(c=\cos(2\pi t)\) and

\[
 g(t)=1-\tfrac12(-c-\tfrac12)(1-c)^2.
\]

This trigonometric polynomial has degree 3 and constant Fourier coefficient \(7/8\), by integration of \(1,c,c^2,c^3\). It is nonnegative: if \(-c-1/2\) is positive it is at most \(1/2\) and \((1-c)^2\le4\). Moreover \(g(t)\ge1\) when \(t\bmod1\) lies outside \([1/3,2/3]\).

Let \(r\) range over \(\mathbb F_p\). The phases \(r/(6Tt_i)\) in \(\mathbb F_p\) are \(y f_i\), where \(y=r/(6TC)\). This is a bijective change of variable. Fourier expansion and additive-character orthogonality, using the absence of relations just proved, give the exact identity
\[
 \frac1p\sum_{y\bmod p}\prod_{i=1}^m g(yf_i/p)=(7/8)^m.
\]
The fraction of \(r\) missed by every \(S_i\) is therefore at most \((7/8)^m=O(p^{-\delta})\) for an absolute \(\delta>0\). The residue \(r=0\) is missed. Every two nonzero roots \(r,-r\) give the same good or bad outcome, since the interval is symmetric. Thus the union \(\Omega_p\) of represented \(n\bmod p\) contains at least \(p(1-O(p^{-\delta}))/2\) classes, and at most \((p-1)/2\). Its sieve weight satisfies
\[
 1\ge w_p=\frac{|\Omega_p|}{p-|\Omega_p|}\ge 1-O(p^{-\delta}).
\]
Thus \(0\le1-w_p\le d_p\) for an interval-independent sequence with \(\sum_{p\ge23}d_p/p<\infty\). Convergence holds even if extended over all integers, by the integral test. For the bounded set of primes where the multi-scale argument was not used we have the uniform lower bound \(w_p\ge1/6\) from the single scale.

## The sieve denominator

Let \(Y=H^{1/4}/2,\ Q=Y^2\), so \(Q^2=H/16\). Use \(\Omega_p\) for \(23\le p\le Y\) and empty excluded sets otherwise. The [arithmetic large sieve](https://people.math.ethz.ch/~kowalski/dual-large-sieve.pdf) bounds the number of exceptions in the interval by \(O((H+Q^2)/J)\), with \(J=\sum_{q\le Q}\mu^2(q)\prod_{p\mid q}w_p\), setting \(w_p=0\) at primes with empty sets.

Write \(W=\prod_{p<23}p\). The set of squarefree \(q\le Q\) coprime to \(W\) with all prime factors at most \(\sqrt Q\) has cardinality

\[
 c_W(1-\log2+o(1))Q,\qquad c_W=\frac1{\zeta(2)}\prod_{p\mid W}\frac p{p+1}>0.
\]

Indeed the squarefree count with the fixed coprimality condition is \(A(t)=c_W t+O_W(\sqrt t)\) by Möbius inversion. At most one prime \(p>\sqrt Q\) divides \(q\), and all such \(q\) are counted exactly once by \(\sum_{\sqrt Q<p\le Q} A(Q/p)\). Its main term is \(c_WQ(\log2+o(1))\) by the prime harmonic sum. The total error \(O_W(\sqrt Q\sum_{p\le Q}p^{-1/2})=O_W(Q/\log Q)\) follows from elementary prime counting and partial summation.

Set \(c_1=\tfrac12c_W(1-\log2)>0\). Fix a large constant \(z\) so that \(\sum_{p>z}d_p/p<c_1/2\). On the set of \(q\) just counted, the product of the weights for \(p\le z\) is at least \(6^{-\pi(z)}\) by the single-scale bound (retain that scale together with the multi-scale choices if necessary). Since \(\prod(1-e_i)\ge1-\sum e_i\) for \(0\le e_i\le1\), the total loss in the products over \(p>z\) is at most

\[
 \sum_{q\le Q}\sum_{p\mid q,\ p>z}d_p
 \le Q\sum_{p>z}d_p/p < c_1Q/2 .
\]

It follows that \(J\gg Q\), uniformly in the interval. This proves the claimed bound for \(H\le hx\) once \(x,H\) are sufficiently large. All bounded \(H\) are absorbed in the constant. For \(x<H/h\), sum the established estimate over geometric slabs of ratio \(1+h\) up to \(x+H\) to obtain \(E(x+H)\ll\sqrt{x+H}\ll\sqrt H\). A bounded initial range is absorbed in the constant.
