# A square-root bound for the exceptional set

Let $P(k)=k(3k-1)/2$ for nonnegative $k$. Write $E(X)$ for the number of positive integers $n\le X$ which cannot be written as $P(k)$ plus a positive practical number. Then

\[
 E(X)\ll \sqrt X(\log(2X))^2.
\]

The crucial choice is to fix the scale before choosing residue classes, separately on each short interval of integers. Only a fixed positive proportion of classes at each prime is needed.

## A fixed scale for a whole interval

Fix $h=1/64$ and take $x$ sufficiently large. Put $Y=x^{1/4}/2$. For each prime $23\le p\le Y$, choose $S=2^a3^b$, with $a,b\ge4$, so that $M=pS$ satisfies

\[
 \sqrt{4(1+h)x/11}< M < \sqrt{3x/8}.
\]

Indeed, the permitted interval for $\log S$ has fixed width $\frac12\log(33/(32(1+h)))>0$, and its lower endpoint tends to infinity uniformly in $p\le Y$. The additive set $a\log 2+b\log 3$ with $a,b\ge4$ meets every sufficiently far interval of this fixed width. To see this, choose a finite net of nonnegative multiples of $\log2$ modulo $\log3$, using irrationality of their ratio. Choose the mesh strictly smaller than the interval length and then translate by a nonnegative multiple of $\log3$. One may shift both initial exponents to 4 before applying the argument.

The practical-multiplier lemma shows that $S$ is practical. Since $p^2\le\sqrt x/4 < M$, one has $p<S\le\sigma(S)+1$; hence $M$ is practical. Also

\[
 \sigma(M)/M=(2-2^{-a})(3-3^{-b})(1+1/p)/2 > 11/4.
\]

For the chosen $p,S$, define $\Omega_p\subseteq\mathbb Z/p\mathbb Z$ by

\[
 24n+1=(6Sj)^2\pmod p,\qquad 
 \lceil p/3\rceil\le j\le\lfloor 2p/3\rfloor .
\]

The indices fall into pairs $j,p-j$; different pairs give different squares. Thus $|\Omega_p|\ge (p/3-1)/2\ge p/7$ for $p\ge23$.

Every $x\le n\le(1+h)x$ with $n\bmod p\in\Omega_p$ is represented. In fact, lift a root of $3k^2-k-2n=0$ at 2 and at 3 to get $k_0\bmod 2S$ satisfying $P(k_0)\equiv n\pmod S$. Modulo $p$, the two roots $u,v$ of $P(k)\equiv n\$ have difference $u-v= (2\cdot 6Sj)/6=2Sj\pmod p$. Among $k_0+2Si\$ modulo $2M$, the two solutions are therefore separated in steps of $j$ and $p-j$. Their two gaps are each at most $4M/3$. Some representative satisfies $0\le k\le 4M/3$, and consequently

\[
 P(k)\le 8M^2/3<x\le n, \qquad
 1\le (n-P(k))/M \le n/M < 11M/4<\sigma(M).
\]

One more application of the practical-multiplier lemma proves the claim.

## Counting the exceptions

Use the arithmetic large sieve in its sifted-set form. For integers in an interval of length $N$ avoiding sets of $\omega_p$ residue classes modulo the primes $p\le Q$, the cardinality is at most

\[
 (N+Q^2)\bigg/
 \sum_{\substack{q\le Q\\q\ \mathrm{squarefree}}}
 \prod_{p\mid q}\frac{\omega_p}{p-\omega_p}.
\]

This is the Montgomery–Vaughan arithmetic large sieve. [Statement and proof by E. Kowalski](https://people.math.ethz.ch/~kowalski/dual-large-sieve.pdf).

Take $Q=Y^2$. For $23\le p\le Y$ use the sets above and for the other primes use empty sets. The denominator includes all $q=p_1p_2$ for distinct primes $23\le p_1<p_2\le Y$. Each such summand is at least $1/36$. Chebyshev's bound $\pi(Y)\gg Y/\log Y$ therefore gives a denominator $\gg Y^2/(\log Y)^2$. Here $N\ll x$ and $Q^2\ll x$. The number of exceptions in the slab is $O(\sqrt x (\log x)^2)$. The upper bound remains valid for any subset of this slab. Summing over a geometric progression of slabs of ratio $1+h$ proves the announced bound. The endpoints and the initial bounded range contribute at most a change in the absolute constant.

This is a classical (unformalized) bound on the number of exceptions, with no conclusion that the exceptional set is finite. The original cutoff remains open. The practical-multiplier lemma is Lemma 4 of [Somu and Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf).
