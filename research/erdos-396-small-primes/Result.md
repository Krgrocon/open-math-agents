# Exceptional small primes in shifted products and the central binomial coefficient

Fix an integer \(L\ge1\). Put \(F_L(n)=\prod_{i=0}^{L-1}(n-i)\) for \(n\ge L\), and let \(C(n)=\binom{2n}{n}\). A prime \(p\) is exceptional at \(n\) if \(v_p(F_L(n))>v_p(C(n))\). For every integer \(T\ge2\),

\[
\limsup_{X\to\infty}\frac1X\#\{L\le n\le X : \text{some exceptional }p\le X^{1/T}\}
\ \le\ 4L\sum_{j=T}^{\infty}2^{-j}\log(1+1/j)
\ \le\ \frac{8L}{T\,2^T}.
\]

In particular, if \(Y(X)\ge1\) and \(\log Y(X)=o(\log X)\), then the proportion of endpoints with any exceptional prime up to \(Y(X)\) tends to zero. This deals with a small-prime subproblem of [Erdős problem 396](https://www.erdosproblems.com/396). The large primes in the full divisibility condition remain to be controlled. The method uses the digit approach of [Ford and Konyagin, Proposition 1](https://arxiv.org/abs/1909.03903), where the divisors are powers of the unshifted integer. No claim of priority is made for this shifted version.

### Fixed and square-dividing primes

For a fixed prime \(p\), the valuation \(v_p(F_L(n))\) is bounded in probability. For each \(h\ge1\), if it exceeds \(Lh\), then some \(n-i\) is divisible by \(p^h\). The upper density of such endpoints is at most \(L/p^h\). On the other hand \(v_p(C(n))\) tends to infinity in probability. By Kummer's theorem it counts the carries in the addition \(n+n\) in base \(p\). Each digit at least \(\lceil p/2\rceil\) produces a carry regardless of the incoming carry. For any fixed \(s\), the lowest \(s\) digits have limiting distribution uniform on all \(p^s\) words. In those words the number of such digits has a binomial distribution of mean \(s\lfloor p/2\rfloor/p\). Its probability of being at most \(Lh\) tends to zero as \(s\to\infty\). Now take \(h\to\infty\). Thus any fixed finite set of primes has exceptional endpoints of density zero.

Fix \(A\ge2L\) and discard the endpoints with \(p^2\mid n-i\) for any \(0\le i<L\) and \(A<p\le X^{1/T}\). Dividing by \(X\), their proportion is at most
\[
 L\sum_{p>A}p^{-2}+L X^{1/T-1}.
\]
For the remaining primes \(p>A\), at most one of the \(L\) factors is divisible by \(p\), and it has valuation one if it is divisible. An exceptional prime must therefore divide one factor and produce no carry anywhere in \(n+n\).

### Counting the digit words

For an odd prime \(p>A\) let \(m=(p+1)/2\). All digits of a carry-free sum \(n+n\) belong to \(\{0,\ldots,m-1\}\). Its lowest digit must be one of \(0,\ldots,L-1\), since \(p\) divides a factor. These residues are distinct and all below \(m\). Among residues modulo \(p^j\), the two necessary conditions on the lowest \(j\) digits permit exactly \(L m^{j-1}\) words. The map adjoining a low digit \(d\) to a word \(q\) is \(d+pq\); quotient and remainder recover both coordinates. The accompanying Lean file checks this cardinality and the relation between the words and repeated division. These are the formalized finite steps of this proof.

The formal theorem \(\mathtt{shifted\_simple\_obstruction\_bound}\) also counts the endpoints directly. For \(L\le p\), among \(L\le n<X\) with \(p\mid F_L(n)\) and \(v_p(C(n))=0\), at most \((\lfloor X/p^{j+1}\rfloor+1)Lm^j\) can occur. The proof injects each endpoint into its quotient and residue modulo \(p^{j+1}\), uses Kummer's theorem on the actual central binomial coefficient, and obtains the low-digit condition from the descending factorial.

Group primes by \(j=\lfloor\log X/\log p\rfloor\), so \(X^{1/(j+1)}<p\le X^{1/j}\) and \(j\ge T\). Each residue class contributes at most \(X/p^j+1\le2X/p^j\) endpoints. A prime in shell \(j\) therefore contributes at most
\[
 \frac{2L}{p}\left(\frac{1+1/p}{2}\right)^{j-1}
\]
to the exceptional proportion. For fixed \(j\) the primes in the shell grow uniformly with \(X\), and Mertens' theorem for the sum of reciprocals of primes gives
\[
 \sum_{X^{1/(j+1)}<p\le X^{1/j}}\frac1p\ \longrightarrow\ \log(1+1/j).
\]
The resulting upper bound for this shell is \(4L\,2^{-j}\log(1+1/j)\).

To pass to the infinite sum uniformly, group \(J\le j<2J\) for successive dyadic \(J\) starting at an arbitrary integer \(J_0\ge T\). All such primes lie in \((y,y^2]\) with \(y=X^{1/(2J)}\). The reciprocal prime sum on \((y,y^2]\) is bounded by an absolute constant for every \(y>1\). For \(y\ge2\) this follows by partial summation from Chebyshev's upper bound \(\pi(u)\ll u/\log u\); for smaller \(y\) the interval contains at most the primes 2 and 3. Since \((1+1/p)/2\le3/4\), the whole dyadic block costs \(O(L(3/4)^{J-1})\), uniformly in \(X\) and \(A\). The sum of these tails tends to zero as \(J_0\to\infty\). Send \(A\to\infty\) to remove the discarded square-dividing primes. Finally \(\log(1+1/j)\le1/T\) for \(j\ge T\) and \(\sum_{j\ge T}2^{-j}=2^{1-T}\). For any subpolynomial cutoff use \(Y(X)\le X^{1/T}\) eventually for each fixed \(T\), then let \(T\to\infty\).
