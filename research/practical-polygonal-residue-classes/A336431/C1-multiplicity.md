# Multiplicity for practical–polygonal representations

Let \(R_7(n)\) count signed integer indices \(k\) for which \(n-k(5k-3)/2\) is positive and practical, and \(R_5(n)\) count **nonnegative** integer indices \(k\) for which \(n-k(3k-1)/2\) is positive and practical. Separately for \(i=5,7\), for every \(\epsilon>0\),
\[
 \#\{1\le n\le X:R_i(n)<n^{1/4-\epsilon}\}\ll_\epsilon X^\epsilon.
\]
Under GRH for primitive real Dirichlet characters, \(R_i(n)\gg n^{1/4}/\log n\) for every sufficiently large \(n\). These estimates leave open the exact heptagonal exceptions in [A336431](https://oeis.org/A336431) and the exact single ordinary pentagonal exceptions in [A373421](https://oeis.org/A373421).

## Local construction for the heptagonal polynomial

Cover a dyadic interval by a bounded number of slabs \(x\le n\le (65/64)x\). Put \(D=40n+9=du^2\), with \(d\) squarefree. Then \(d\equiv1\bmod 8\), \((d,10)=1\), and \((d/5)=1\). Take the least power \(B=5^b\ge x^{1/4}\). Put
\[
 V=\frac{\sqrt{(65/64)(10/21)x}}{4B},\qquad W=\frac{\sqrt{x/2}}{4B}.
\]
Their ratio is the fixed number \(\sqrt{672/650}>1\), and \(V,W\asymp x^{1/4}\). If \(V<r<W\), then \(M=4Br\) satisfies \(2M^2<n<(21/10)M^2\); the first inequality is strict even at \(n=x\). Also \(r<B\).

For any \(r\) coprime to 10 admitting a square root of \(d\bmod r\), the discriminant \(D\) is square mod \(r\). Since 10 is a unit, \((10k-3)^2\equiv D\bmod r\) supplies a root of \(F(k)=5k^2-3k-2n\). There is a unique root modulo every \(5^b\), by lifting the linear root mod 5 whose derivative is a unit. Thus we can fix a root modulo \(Br\). Modulo 8, \(F\) has one even and one odd root: both roots modulo 2 are simple, and each lifts uniquely. Among the classes of \(k=k_0+Br j\) with \(j\bmod8\), the two successful classes have opposite parity. Their largest circular gap is at most 7, so there is a signed representative \(|k|\le7Br/2=7M/8\). Since \(8Br\mid F(k)\), \(M\mid n-k(5k-3)/2\).

Writing \(G(k)=k(5k-3)/2\), one has \(0\le G(k)\le245M^2/128+21M/16<2M^2\) for \(M\ge16\). The practical multiplier lemma (Somu–Tran, [Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)) first gives \(4B\) practical, then yields \(M\) practical as \(r<B\). Coprimality gives
\[
 \sigma(M)/M\ge (7/4)(5-1/B)/4>21/10
\]
once \(B\ge25\). Therefore the positive quotient \((n-G(k))/M\le n/M<\sigma(M)\), and another application of the lemma makes \(n-G(k)\) practical. Each good modulus \(r\) supplies a witness. If \(r\) has two distinct roots of \(D\), two distinct CRT classes give two distinct signed witnesses, but the multiplicity argument below needs only a single root per modulus.

For ordinary pentagonal numbers use \(D=24n+1=du^2\), the mod-8 classes \(s=1,3\), and the \(V,W,B=3^b,M=4Br\) from the [nonnegative-index construction](../A373421/Independent/mod-eight.md). A root mod \(r\), together with \(r\equiv s\bmod8\) and \((r,6)=1\), gives an index \(0\le k\le5M/4\) and a positive practical difference divisible by \(r\). For composites this follows identically, since its proof needs coprimality and \(r<B\) alone. In both models a fixed positive remainder is at most \(n\), and is divisible by each charged modulus.

## Power-sized kernels

Fix \(a<1\). For \(d\le n^a\) and every \(\eta>0\), at least \(\gg_{a,\eta} n^{1/4-\eta}\) suitably restricted moduli \(r\) admit a root of \(d\). For the ordinary case this follows from the [Burgess–hyperbola asymptotic](../A373421/Independent/composite-moduli.md) in any required class modulo 24. For the heptagonal case use precisely the same proof with no progression, restricted to \((r,10)=1\). In detail let \(\xi_0\) be principal modulo 10 and \(\chi=\chi_d\). For \(d>1\) the root-count Dirichlet series is \(L(s,\xi_0)L(s,\xi_0\chi)/L(2s,\xi_0)\). As \(\chi(2)=\chi(5)=1\), the main coefficient in the root-count sum is
\[
 \frac{(2/5)^2}{(1-2^{-2})(1-5^{-2})}\frac{L(1,\chi)}{\zeta(2)}
   =\frac{2L(1,\chi)}{9\zeta(2)} .
\]
The two fixed-ratio endpoints \(V,W\asymp n^{1/4}\) exceed \(d^{1/4+\delta(a)}\). On \(n^{1/100}\le d\le n^a\) they are also at most \(d^C\) for an absolute \(C\). The hyperbola proof with [Burgess's theorem](https://doi.org/10.1112/plms/s3-13.1.524) therefore yields main term at either endpoint with error \(O_a(Wd^{-c(a)})\). Subtraction and Siegel's bound \(L(1,\chi)\gg_\nu d^{-\nu}\) give \(\gg_{a,\eta} Wn^{-\eta/3}\) roots in the interval (on taking \(\nu\) sufficiently small).

For \(1<d<n^{1/100}\), the same Euler product with the trivial bound \(O(d)\) for the partial sums of any nonprincipal \(\xi\chi\) gives error \(O(\sqrt{dY}\log^2(2dY))\) at either \(Y=V,W\). Indeed for \(\sum_{ij\le z}\xi(i)(\xi\chi)(j)\), sum over \(j\le\sqrt{dz}\) using the mean of \(\xi\) with bounded error. Partial summation bounds the discarded tail of \(L(1,\xi\chi)\) by \(O(d/\sqrt{dz})\). Summing first over \(i\) for \(j>\sqrt{dz}\) costs at most \(O(\sqrt{dz})\). For \(z<d\) the trivial \(O(z\log(2z))\) suffices instead. Convolve this estimate with the square-supported Möbius series to obtain the stated error. The argument holds for every fixed character mod 24 used in the ordinary case as well. For \(d=1\) all residues coprime to the fixed modulus qualify directly.

Since \(d\) is squarefree and \(r\) odd, its number of roots mod \(r\) is at most \(2^{\omega(r)}\le\tau(r)\). Thus the number of distinct successful moduli is \(\gg_{a,\eta}n^{1/4-2\eta/3}\) by the elementary divisor bound. Any single index \(k\) can occur for at most \(\tau(n-G(k))\) moduli (respectively \(\tau(n-P(k))\)), since the positive remainder is divisible by each \(r\). A second application of the divisor bound gives \(R_i(n)\gg_{a,\eta}n^{1/4-\eta}\). This argument accommodates every ramified divisor; no condition on the prime support of \(r\) is needed.

## Sieve over the large kernels

In each fixed slab let \(\mathcal P\) be the primes in \((V,W)\), with the required class mod 8 imposed only in the ordinary case. Their count \(P\gg X^{1/4}/\log X\) by the fixed-modulus prime number theorem. For an odd squarefree \(d\ll X,\ d\equiv1\bmod4\), the values \(a_p=(d/p)\) in this interval are in \(\{-1,0,1\}\), with at most five zeros for all sufficiently large \(X\), since the product of six primes of size \(\asymp X^{1/4}\) exceeds \(d\). If fewer than \(P/4\) values equal 1, then \(\sum a_p\le-P/2+5\). The sum of products over ordered distinct quadruples differs from \((\sum a_p)^4\) by \(O(P^3)\), since the contribution of each tuple with a repeated entry is at most 1 in absolute value. Consequently the sum of \((m/d)\) over distinct four-prime products \(m\) exceeds \(cP^4\) for a fixed \(c>0\); quadratic reciprocity gives the same sign as the product of the \(a_p\).

Each such \(m\) is odd squarefree and \(m\ll X\). [Heath-Brown's quadratic large sieve, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf), applied to the indicator of these products, gives a total squared sum over \(d\ll X\) of \(O_\gamma(X^{1+\gamma}P^4)\) for any \(\gamma>0\). It follows that only \(O_\gamma(X^{2\gamma})\) kernels can have deficient splitting-prime supply (absorbing logarithms). For every good kernel, at least \(P/4\) prime moduli supply witnesses. Each index accounts for at most five such primes since their product divides its positive remainder if they are distinct. Thus \(R_i(n)\gg X^{1/4}/\log X\) for every applicable \(n\) having this kernel in the slab.

Take \(a=1-\delta\), with \(\delta>0\) much smaller than the desired \(\epsilon\). The power-kernel argument covers all \(d\le n^a\) for sufficiently large \(n\), even after absorbing its implicit constant. Each remaining deficient kernel gives \(O(X^{\delta/2})\) choices of \(u\) since \(du^2\ll X\), hence at most as many \(n\). Choosing \(\gamma,\delta\) sufficiently small and summing over slabs and dyadic ranges proves the claim. Constants in the unconditional estimates may be ineffective.

Under GRH for primitive real characters the prime indicator argument needs no large sieve or restriction on \(d\): splitting primes in any fixed-ratio permissible window have log-weight \(\gg W\) uniformly for \(d\ll X\), by the standard GRH estimate with error \(O(\sqrt W\log^2(8dW))\). For the ordinary mod-8 restriction the twists are all real, and for \(d>1\) they remain nonprincipal since the conductor \(d\) is odd. For \(d=1\) use the usual progression prime number theorem. The same charging bound by five yields the claimed uniform conditional multiplicity.

The unconditional pointwise estimate does not cover arbitrary \(d\asymp n\). At such a kernel the guaranteed composite-root count would have to be effective precisely at a fixed multiple of \(d^{1/4}\), outside the positive-power-saving range of the Burgess argument. [Pollack's bounds for small splitting primes](https://arxiv.org/abs/1508.05035) likewise allow a fixed positive exponent loss and give no such uniform count in this prescribed interval.
