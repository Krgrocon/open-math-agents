# A subpower bound for the A373421 exceptional set

Let \(E(X)\) count the positive integers at most \(X\) which are not the sum of an ordinary pentagonal number and a positive practical number. Then, unconditionally,
\[
                         E(X)\ll_\epsilon X^\epsilon
                         \qquad(\epsilon>0).
\]
More precisely, for every fixed \(0<a<1\), every sufficiently large \(n\) with \(24n+1=d u^2\), \(d\) squarefree and \(d\le n^a\), admits the desired representation. The threshold here can be ineffective.

## Composite moduli in the local criterion

Use the slab \(x\le n\le65x/64\), the 3-power \(B\), bounds \(V,W\asymp x^{1/4}\), and residue \(s\bmod8\) of [mod-eight.md](mod-eight.md). Any integer \(r\in(V,W)\) coprime to 6, congruent to \(s\bmod8\), with \(d\) a square modulo \(r\) suffices. Indeed \(24n+1\) is then a square modulo \(r\), even if the root shares factors with \(r\). Since 6 is invertible, this gives a root of \(P(k)=n\bmod r\). The CRT and mod-8 gap proof are unchanged. As \(r<B\), the practical multiplier lemma applied to \(4B\) allows the **entire integer** \(r\). Coprimality gives \(\sigma(4Br)/(4Br)\ge\sigma(4B)/(4B)>5/2\). The final multiplier argument applies.

## Counting quadratic roots

Suppose \(d>1\) is squarefree and \(d\equiv1\bmod24\), as for the kernels here, and write \(\chi=\chi_d\) for its primitive real quadratic Dirichlet character of conductor \(d\). For odd \(m\) write \(\rho_d(m)=\#\{v\bmod m:v^2\equiv d\bmod m\}\). For every character \(\xi\bmod24\), Euler factors give, in \(\Re s>1\),
\[
 \sum_{(m,6)=1}\frac{\rho_d(m)\xi(m)}{m^s}
       =\frac{L(s,\xi)L(s,\xi\chi)}{L(2s,\xi^2)} .
\]
At a splitting prime \(p\nmid6d\) the root counts are 2 at every positive prime power, by simple-root lifting. At an inert prime they are zero. At \(p\mid d\) they are 1 for exponent 1 and zero for exponents at least 2, since \(d\) is squarefree. These give respectively \((1+z)/(1-z),\,1,\,1+z\), where \(z=\xi(p)p^{-s}\), exactly as in the quotient.

Fix \(\eta>0,\ C>1/4+\eta\). Uniformly for \(d^{1/4+\eta}\le Y\le d^C\), there is a \(\lambda=\lambda(\eta)>0\) such that, for each reduced \(j\bmod24\),
\[
 \sum_{\substack{m\le Y\\m\equiv j\bmod24}}\rho_d(m)
   =\frac{Y L(1,\chi)}{48\zeta(2)}
       + O_{\eta,C}(Yd^{-\lambda}).
 \tag{1}
\]

Here are details of the uniform summation. They also verify the contribution of every character modulo 24.

The Burgess estimate for squarefree conductor gives cancellation
\[
 \Big|\sum_{b\le y}\xi(b)\chi(b)\Big|\ll_\eta y d^{-\tau}
 \quad (y\ge d^{1/4+\eta/8})
 \tag{2}
\]
for some \(\tau(\eta)>0\) and sufficiently large \(d\), uniformly in \(\xi\bmod24\). Split into the finitely many classes modulo 24: on a progression \(24k+j\), \(\chi(24k+j)=\chi(24)\chi(k+j\,24^{-1}\bmod d)\), so only interval sums of the primitive character of squarefree conductor \(d\) are needed. The Burgess bound is \(H^{1-1/t}d^{(t+1)/(4t^2)+o(1)}\) for a fixed sufficiently large integer \(t\); a fixed positive power saving follows immediately. The fixed factor 24 in the length is absorbed by slightly shrinking the gap above \(1/4\). Above a full period use periodicity and the same estimate on a remainder of length at most \(d\). A primary source for the general cubefree-conductor inequality is [Burgess, On character sums and L-series II](https://doi.org/10.1112/plms/s3-13.1.524).

Let \(b_0=\lfloor d^{1/4+\eta/4}\rfloor\), and \(B_\xi(b)=\xi(b)\chi(b)\). Partial summation in (2) gives
\[
 \sum_{b\le b_0} B_\xi(b)/b=L(1,\xi\chi)+O_\eta(d^{-\tau'})
\]
with some \(\tau'>0\). Integrate (2) up to \(d^{C+3}\) and then use the elementary bound \(24d\) on all remaining partial sums, by periodicity and nonprincipality. The product \(\xi\chi\) is nonprincipal for every \(\xi\bmod24\), since its restriction to the group modulo \(d\) is the nonprincipal \(\chi\) and \((d,24)=1\).

For \(d^{1/4+\eta/2}\le z\le d^C\), split
\(\sum_{ab\le z}\xi(a)B_\xi(b)\) into \(b\le b_0\) and \(b>b_0\). On the first part sum over \(a\). Its partial sums are \(A_\xi t+O(24)\), with \(A_\xi=1/3\) for the principal character and \(A_\xi=0\) otherwise. This part equals \(A_\xi z L(1,\xi\chi)+O(z d^{-\tau'}+b_0)\). The second part is bounded, by (2) for both endpoints, by
\[
 \sum_{a\le z/b_0} O_\eta((z/a+b_0)d^{-\tau})
 \ll_{\eta,C} z d^{-\tau}\log(2d).
\]
Thus the two-variable sum is \(A_\xi z L(1,\xi\chi)+O_{\eta,C}(z d^{-\lambda_1})\) for some \(\lambda_1>0\).

Expand the reciprocal \(1/L(2s,\xi^2)\) by its Möbius series, and sum first over the square-divisor variable \(\ell\le d^{\eta/8}\), with \(z=Y/\ell^2\). Here \(z\ge d^{1/4+3\eta/4}\), so the hyperbola estimate applies. For \(\ell>d^{\eta/8}\) bound the other two variables trivially: the error is \(O(Y\log(2Y)d^{-\eta/8})\). Extending the main term in the \(\ell\)-sum to infinity costs \(O(Y d^{-\eta/8}\log(2d))\), using the elementary bound \(L(1,\xi\chi)\ll\log(24d)\). We obtain the twisted main coefficient \(A_\xi L(1,\xi\chi)/L(2,\xi^2)\), and power-saving error for each of the eight characters.

Only \(\xi=\xi_0\) contributes a main term. Since \(d\equiv1\bmod24\), \(\chi(2)=\chi(3)=1\), so \(L(1,\xi_0\chi)=L(1,\chi)/3\); also \(L(2,\xi_0^2)=\zeta(2)(1-2^{-2})(1-3^{-2})=2\zeta(2)/3\). Therefore the sum over all residues coprime to 6 has main coefficient \(L(1,\chi)/(6\zeta(2))\). Orthogonality divides this by \(\phi(24)=8\), giving exactly (1).

## Representability in the power range

Fix \(0<a<1\) and take \(n\) sufficiently large. For \(d\le n^{a_0}\) we may use the independently established [small-power-kernel theorem](mod-eight.md) with an absolute \(a_0>0\), decreasing \(a_0\) below \(a\) if needed. This covers \(d=1\) and avoids any comparison of \(\log n\) with \(\log d\) when \(d\) is tiny. On the remaining range \(n^{a_0}<d\le n^a\), both \(V,W\asymp n^{1/4}\) lie between \(d^{1/4+\eta}\) and \(d^C\) for fixed \(\eta>0,\ C<\infty\) depending only on \(a,a_0\). Choose any reduced \(j\bmod24\) with \(j\equiv s\bmod8\). The interval has \(W/V=\sqrt{40/39}>1\), so subtraction in (1), or use of a strictly interior interval with a fixed endpoint ratio, gives a main term \(\gg W L(1,\chi)\). Siegel's classical lower bound \(L(1,\chi)\gg_\rho d^{-\rho}\) for every fixed \(\rho>0\) makes this larger than the error if \(0<\rho<\lambda\). Constants here may be ineffective. The sum is positive, supplying a usable composite-or-prime \(r\). This proves the claimed power range.

Finally [the four-prime amplifier](mod-eight.md) and Heath-Brown's quadratic large sieve bound the number of distinct exceptional kernels for \(X\le n\le2X\) by \(O_\epsilon(X^\epsilon)\). For any fixed \(\epsilon>0\), the power-range result excludes all \(d\le n^{1-\epsilon/2}\) when \(X\) is large (one may assume \(0<\epsilon<1\)). Every remaining kernel has \(O(X^{\epsilon/4})\) choices of \(u\). Use the kernel-count estimate with exponent \(\epsilon/4\) and sum over dyadic intervals to obtain \(E(X)\ll_\epsilon X^\epsilon\).

The argument for (1) uses lengths strictly beyond the Burgess exponent \(1/4\). When \(d\) is comparable to \(n\), the admissible moduli have size a constant times \(d^{1/4}\), and the displayed proof yields no positive power saving. It gives no unconditional finiteness or largest exception.

## Smooth kernels even when \(d\) is comparable to \(n\)

For each fixed \(0<\beta<1/9\), all sufficiently large \(n\) with \(P^+(d)\le d^\beta\) are represented, where \(P^+\) denotes the largest prime factor. In particular this applies to squarefree \(24n+1\) that meet that smoothness bound. This uses the short-character-sum version of Graham–Ringrose stated and used by [Bennett and Siksek, Theorem 6](https://annals.math.princeton.edu/wp-content/uploads/annals-v191-n2-p02-s.pdf).

Choose small constants \(\gamma>0\) and \(\theta<1/4\) with \(\frac94(\beta+\gamma)<\theta\). Greedily group the prime factors of the squarefree \(d\) into blocks of product at least \(d^\gamma\), closing a block on first reaching that threshold. Every block has product at most \(d^{\beta+\gamma}\); a possible final smaller block is retained as well. There are at most \(1+1/\gamma\) nontrivial blocks \(q_1,\ldots,q_l\), all pairwise coprime; choose \(q_1\) to be a complete block, so \(q_1\ge d^\gamma\). The primitive quadratic \(\chi_d\) is the product of primitive quadratic characters on these odd squarefree blocks, by its Jacobi-symbol description. The interval threshold in Bennett–Siksek's theorem is
\[
 \max(q_2,\ldots,q_l,q_1^{1/4})q_1^{5/4}
    \le d^{(9/4)(\beta+\gamma)}.
\]
Above this threshold their bound is \(4R(\tau(q_1)^{l^2}/q_1)^{2^{-l}}\) for a sum over an interval of length \(R\), with arbitrary starting point. As \(l\) is bounded and \(\tau(q_1)=q_1^{o(1)}\), this saves a fixed positive power of \(d\). The progression argument from (2) therefore gives \(\sum_{b\le y}\xi(b)\chi_d(b)\ll_\beta y d^{-c_\beta}\) whenever \(y\ge d^\theta\). The fixed factor 24 in each interval length is absorbed by the strict inequality in the choice of \(\theta\).

In the hyperbola proof, replace the lower exponent \(1/4+\eta/8\) for character cancellation by \(\theta\), take the \(b_0\) cutoff at any strictly intermediate exponent between \(\theta\) and \(1/4\), and take the square-divisor cutoff \(d^\lambda\) with \(2\lambda\) smaller than the remaining exponent gap. This yields the same main term (1) with a power-saving error at \(Y=V,W\gg d^{1/4}\). The fixed comparison \(d\le 24n+1\) is enough for this lower bound, and \(d\le n^{a_0}\) can again be handled separately to ensure \(Y\le d^C\). Siegel's lower bound completes the proof as before.
