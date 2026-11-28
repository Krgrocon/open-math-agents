# Rare exceptional discriminants and a power saving

Let \(E(X)\) count exceptions to representing \(n\le X\) by one positive practical number plus one ordinary pentagonal number, and write \(24n+1=d u^2\) with \(d\) squarefree. The following are unconditional.

1. For each \(\epsilon>0\), the exceptions \(X\le n\le2X\) have at most \(O_\epsilon(X^\epsilon)\) distinct kernels \(d\). In particular the number of exceptions with squarefree \(24n+1\) is \(O_\epsilon(X^\epsilon)\).
2. There is an absolute \(\nu>0\) such that \(E(X)\ll X^{1/2-\nu}\).

The proofs use [Heath-Brown's quadratic large sieve, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf), [Thorner and Zaman's prime estimates, Theorem 1.1 and (1.7)](https://arxiv.org/pdf/2108.10878), and the [arithmetic large sieve](https://people.math.ethz.ch/~kowalski/dual-large-sieve.pdf).

## A quadratic-character amplifier

Put \(L=\log X\), and let \(\mathcal P\) be a set of at least \(L^{B-D}\) odd primes at most \(L^B\), where \(B>D+3\) and \(B,D\) are fixed. Let \(k=\lfloor(\log X)/(B\log L)\rfloor\) and take the set \(\mathcal M\) of products of \(k\) distinct members of \(\mathcal P\). By unique factorization every product is distinct and at most \(X\), and
\[
 \#\mathcal M=\binom{|\mathcal P|}{k}
 \ \ge (|\mathcal P|/k)^k \ \ge X^{1-(D+1)/B-o(1)} .
\]
If a squarefree \(d\le 49X\), \(d\equiv1\bmod4\), has no \(s\in\mathcal P\) with \((d/s)=1\), then all its nonzero Jacobi symbols \((m/d)\), \(m\in\mathcal M\), have the common sign \((-1)^k\), by reciprocity. The fraction of zero symbols is at most \(k\omega(d)/|\mathcal P|=o(1)\), uniformly in \(d\), since \(\omega(d)=O(L)\). The quadratic large sieve applied to the coefficients \(1_{\mathcal M}\) bounds the total squared character sums over all odd squarefree \(d\le49X\) by
\[
 O_{\xi}(X^{1+2\xi}\#\mathcal M)
\]
for every fixed \(\xi>0\). Consequently the number of such bad \(d\) is at most \(O_\xi(X^{(D+1)/B+2\xi+o(1)})\). The constants and error here are uniform in the choice of prime set once the cardinality and maximum conditions hold.

## Two small splitting primes for almost every kernel

Fix \(\epsilon>0\). Take a sufficiently large constant \(A\) in terms of \(\epsilon\). Use the amplifier with \(\mathcal P=\{5\le s\le L^A\}\) restricted to primes, and \(D=1,B=A\); the prime number theorem supplies the cardinality. Outside \(O_\epsilon(X^{\epsilon/3})\) kernels there is a splitting prime \(p\le L^A\).

Fix \(B\) arbitrarily larger than \(A\) in terms of \(\epsilon\) and the small absolute modulus exponent \(\kappa\) from Thorner–Zaman. Take \(T\) the greatest dyadic integer at most \(L^B/2\). Put \(\eta=\tfrac12\log(33/32)\), \(J=\lceil\log_2p\rceil+2\), and
\[
 \mathcal P_p=\{r\text{ prime}:T<r\le T(1+\eta/(8J)),\quad r\equiv T/2\bmod p\}.
\]
All these primes are at most \(L^B\). Uniformly in \(p\le L^A\), this set has size at least \(L^{B-2A-3}\) once \(B\) is sufficiently large. Here are the details that handle a possible exceptional zero. The length is \(h\gg T/\log T\), the modulus satisfies \(p\ll T^{A/B}\), and the main term \(\lambda h/\phi(p)\gg h/p^{3/2}\) by Thorner–Zaman (1.7) and \(1-\beta\gg p^{-1/2}\). It exceeds \(T^{32/37+\epsilon_0}\) for some absolute \(\epsilon_0>0\) if \(A/B\) is sufficiently small. The relative error in their Theorem 1.1 is \(O(\exp[-c/(A/B+o(1))])\), hence below \(1/2\) for \(B/A\) sufficiently large. Division by \(\log(2T)\) yields the stated count. The same conclusions hold if the interval length is larger than a fixed multiple of \(T/\log T\), as it is here.

The amplifier, now with \(D=2A+3\), shows that at most \(O_\epsilon(X^{\epsilon/3})\) kernels lack any splitting prime in \(\mathcal P_p\), uniformly for each given \(p\), on choosing \(B\) sufficiently large. The union over at most \(L^A\) candidate \(p\) has size \(O_\epsilon(X^\epsilon)\). For every kernel outside that union and the first exceptional set, both splitting primes exist.

If any such \(p\) or \(r\) divides \(u\), its square divides \(24n+1\); since \(p,r\) are bounded by a fixed power of \(\log X\), the [ramified-prime lemma](ramified.md) represents \(n\) for large \(X\). Otherwise both are nonzero splitting primes of \(24n+1\). The scale-switch proof in [small-kernel.md](small-kernel.md) applies unchanged: \(T^J=\exp(O((\log\log X)^2))\), \(T/r\equiv2\bmod p\), and the maximum ratio of the \(J+1\) real scales is less than \(e^{\eta/8}\). This proves assertion 1.

## Removing the square-multiplier loss

The many possible square multipliers \(u\) for one kernel prevent deducing assertion 2 directly from assertion 1. We sieve \(u\) itself for small kernels. Fix a small positive absolute \(a\) to be chosen below. It suffices to consider a fixed short slab \([x,(1+1/64)x]\subseteq[X,3X]\) with \(x\asymp X\); a bounded number cover \([X,2X]\). For fixed \(d\le X^a\), all admissible \(u\) lie in an interval of length \(O(U)\), \(U=\sqrt{X/d}\). Put \(Y=\sqrt U/4\), whence \(Y\le x^{1/4}/2\).

There are \(\gg Y^{9/10}\) primes in \((Y/2,Y]\) congruent to 1 modulo \(4d\), uniformly for \(d\le X^a\). Indeed \(\log(4d)/\log Y\le 4a/(1-a)+o(1)\) and this ratio can be made arbitrarily small by fixing \(a\) sufficiently small. Thorner–Zaman Theorem 1.1 and (1.7), applied at \(h=Y/2\), then give a logarithmically weighted prime count \(\gg Y/(4d)^{3/2}\), with relative error below \(1/2\). Taking \(\log(4d)/\log Y\le 1/50\) as well gives the claimed exponent after dividing by \(\log Y\). This argument also works at \(d=1\).

For any such prime \(p\), \(d\) is a nonzero square modulo \(p\); fix its square root \(v\). The [single-scale argument](large-sieve.md) for the slab gives \(S=2^i3^j\) depending on \(x,p\) alone such that every \(u\) with the residue \(vu/(6S)\bmod p\) in \([p/3,2p/3]\) gives a represented \(n=(du^2-1)/24\), whenever this is an integer in the slab. Multiplication by \(v/(6S)\) is bijective, so at least a quarter of the residue classes of \(u\) are forbidden to the exceptional set for large \(p\). The arithmetic large sieve with cutoff \(Y\), retaining just the prime denominators, gives a per-kernel count
\[
 \ll (U+Y^2)/Y^{9/10}\ll U^{11/20}\ll X^{11/40}.
\]
Summing over these \(d\) gives \(O(X^{a+11/40})\). For \(d>X^a\), assertion 1 bounds the number of exceptional kernels by \(O_\epsilon(X^\epsilon)\), whereas any one kernel has \(O(X^{(1-a)/2})\) multipliers. Choose \(a<1/100\) satisfying all the preceding absolute constraints and \(\epsilon=a/4\). The overall bound is \(O(X^{1/2-a/4})\). Geometric summation proves assertion 2.

No finiteness or explicit last exception follows from these unconditional bounds.
