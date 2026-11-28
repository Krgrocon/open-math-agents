# How many different pentagonal summands can be guaranteed?

Write \(R(n)\) for the number of indices \(k\ge0\) such that
\(n-k(3k-1)/2\) is a positive practical integer. For some absolute \(c>0\),
\[
 R(n)\ \ge\ \exp(c\log n/\log\log n)
\]
on a set of natural density one. Under GRH for Dirichlet \(L\)-functions
the inequality holds for every sufficiently large \(n\). Neither assertion
identifies the largest exception to the original representation problem.

**Producing distinct witnesses.** Fix an odd prime \(p\ge5\) such that
\(D=24n+1\) is a nonzero square modulo \(p\). Let \(V\) be a squarefree
product of other primes \(\ell\ge5\), each with \(D\) a nonzero square
modulo \(\ell\). The polynomial \(3k^2-k-2n\) has exactly two roots modulo
each \(\ell\). Fixing a root at each \(\ell\) gives \(2^{\omega(V)}\)
distinct classes of indices modulo \(V\).

In the fixed-prime construction in [Density.tex](Density.tex), replace
\(S=2^a3^b\) by \(S=2^a3^b V\). For each class modulo \(V\), CRT gives
a class modulo \(2S\) after choosing the roots at 2 and 3. The spacing
between its two extensions at \(p\) only depends on \(2S\bmod p\);
it is independent of every root chosen at \(V\). One can therefore
use the same exponents for all \(2^{\omega(V)}\) choices. The fixed
factor \(V\bmod p\) shifts the target residue in the doubling argument
by a nonzero multiplier. The exponents modulo \(p-1\) can still be chosen
to put the spacing in the middle third. Provided \(V\le n^{1/10}\)
and all its prime factors are at most \((\log n)^{10}\), the common
size interval for \(pS\) is accessible for all large \(n\), uniformly
for fixed \(p\). Its logarithmic width is fixed and its lower endpoint
for \(\log(2^a3^b)\) is at least \(0.39\log n\). Require \(a\) first
to exceed \(20\log_2\log n\) in the necessary residue class, then apply
the same finite-net argument from the fixed-prime proof. The starting
power of 2 then absorbs all the other primes by the practical multiplier
lemma. Each CRT class gives a different \(k\) with
\(k\le4pS/3\) and \(n-P(k)\) practical.

**Density one.** Work on \(X\le n\le2X\). Take \(Y=c_0\log X\) for
a fixed \(c_0>0\) small enough that \(\prod_{\ell\le Y}\ell\le X^{1/10}\)
by Chebyshev's estimate for the prime sum. On the full period of this
product the events that \(24n+1\) is a nonzero square at each prime
\(\ell\in[Y/2,Y]\) are independent by CRT, each with probability
\((\ell-1)/(2\ell)>1/3\) for large \(X\). Their number has mean at least
\(m/3\) and variance at most \(m/4\), where \(m\gg\log X/\log\log X\)
is the number of these primes. Chebyshev's inequality gives a proportion
\(O(1/m)\) with fewer than \(m/4\) splitting primes. Passing to
\([X,2X]\) costs \(O(X^{-9/10})\) in the proportion.

Choose an arbitrary fixed finite set \(\mathcal P\) of anchor primes
\(p\ge5\). The proportion that have no anchor splitting is at most
\((3/5)^{|\mathcal P|}+o(1)\) by CRT. Outside these two exceptional
sets take \(V\) to be the product of the splitting primes in \([Y/2,Y]\).
For large \(X\) these avoid the fixed anchors, and all hypotheses above
hold uniformly over the finite set. The resulting lower bound
\(2^{m/4}\) has a constant independent of the anchors. First let \(X\)
and then \(|\mathcal P|\) tend to infinity; summation over dyadic intervals
gives natural density one.

**Uniform conditional bound.** With \(B=\log(4D)\), the GRH estimate in
[Density.tex](Density.tex) gives total log-weight \(\gg B^8\) of primes
\(\ell\le B^8\) that split with \(\ell\nmid 6D\): the main weight is
at least \(B^8/2\), and the error is \(O(B^6)\). Reserve one such
prime \(p\). Choose \(\lfloor\log n/(100\log B)\rfloor\) others to form
\(V\). There are enough since each contributes weight at most \(8\log B\),
and \(V\le n^{0.08}\). Use the GRH construction in the manuscript with
\(S_j=2^a3^b V r^{J-j}T^j\). The chosen prime \(r\asymp B^{24}\) is
distinct from all primes in \(pV\). The common size interval for
\(\log(2^a3^b)\) now has lower endpoint at least
\(0.42\log n-O((\log B)^2)\), and the same fixed positive width.
Thus \(2^a3^b\) can absorb all additional primes. The relative
spacing still doubles as \(j\) decreases; its starting phase is
independent of the root choices modulo \(V\). All \(2^{\omega(V)}\)
index classes consequently give distinct representations, establishing
the asserted lower bound.
