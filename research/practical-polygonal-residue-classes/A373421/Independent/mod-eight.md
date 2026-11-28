# One splitting prime suffices

Let \(P(k)=k(3k-1)/2\), and write \(\mathcal E\) for the positive integers that cannot be written as a positive practical number plus \(P(k)\) for some \(k\ge0\). An absolute constant \(a>0\) has the following properties.

* Every sufficiently large \(n\) with \(24n+1=d u^2\), \(d\) squarefree and \(d\le n^a\), is represented.
* For each \(\epsilon>0\), the elements of \(\mathcal E\cap[X,2X]\) have \(O_\epsilon(X^\epsilon)\) distinct kernels \(d\). In particular \(\#(\mathcal E\cap[1,X])\ll X^{1/2-a/4}\), after decreasing \(a\) if needed.
* The Riemann hypothesis for real primitive Dirichlet characters implies that \(\mathcal E\) is finite.

The latter statement supplies no explicit largest exception.

## The representation

Take \(x\le n\le65x/64\) and let \(B=3^b\) be the least power of 3 at least \(x^{1/4}\). Thus \(x^{1/4}\le B<3x^{1/4}\). Set
\[
 V=\frac{\sqrt{13x/32}}{4B},\qquad W=\frac{\sqrt{5x/12}}{4B}.
\]
These endpoints satisfy \(W/V=\sqrt{40/39}>1\) and \(V\asymp W\asymp x^{1/4}\) with absolute constants. Fix the residue class \(s\bmod8\) by requiring \(Bs\equiv1\bmod8\) for even \(n\) and \(Bs\equiv3\bmod8\) for odd \(n\). Since \(B\bmod8\in\{1,3\}\), only the classes 1 and 3 are needed.

Suppose that \(r\in(V,W)\) is a prime in the required class and \((d/r)\ge0\). For sufficiently large \(x\) we have \(r>3,\ B\ge9,\ r<B\). Since \(24n+1=du^2\), the discriminant is a square modulo \(r\), including the possibility of the zero square. Only one root modulo \(r\) is required. In particular primes dividing \(d\) or \(u\) qualify as well.

Put \(M=4Br\). The pairs of roots of \(P(k)\equiv n\bmod4\) in \(\mathbb Z/8\mathbb Z\), ordered by \(n\bmod4=0,1,2,3\), are
\[
 \{0,3\},\quad \{1,2\},\quad \{4,7\},\quad \{5,6\}.
\]
Their differences can be chosen as 3 if \(n\) is even and 1 if \(n\) is odd. There is a root \(k_0\bmod Br\) of \(P(k)\equiv n\bmod Br\). The polynomial \(3k^2-k-2n\) has a simple root modulo 3 and hence a lift modulo \(B\); the square-root criterion \(24P(k)+1=(6k-1)^2\) gives one modulo \(r\). Both moduli are odd, so \(Br\) is a period for the congruence and CRT combines the roots.

Among \(k_0+Br j\) modulo \(8Br\), the two successful classes of \(j\bmod8\) have difference 3 or 5: it equals \(3/(Br)=3\bmod8\) in the even case or \(1/(Br)=3\bmod8\) in the odd case, up to sign. The maximum gap is \(5Br\), so there is a representative \(0\le k\le5Br=5M/4\). Hence
\[
 P(k)\le(75/32)M^2 <(12/5)M^2<x\le n .
\]
Here the strict third inequality uses \(r<W\). From \(r>V\) we also obtain \(n\le65x/64<5M^2/2\). The number \(4B\) is practical by adjoining 3 one factor at a time to 4; adjoining \(r<B\) makes \(M\) practical. Furthermore
\[
 \frac{\sigma(M)}M=\frac74\cdot\frac{3-B^{-1}}2\cdot(1+r^{-1})>\frac52
\]
for \(B\ge9\). Thus the positive integer \((n-P(k))/M\) is smaller than \(\sigma(M)\); the multiplier lemma proves \(n-P(k)\) practical. The multiplier lemma is [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf).

In particular, if a kernel \(d\) has at least one splitting prime in \((V,W)\) in each of classes 1 and 3 modulo 8, every \(n\) in the slab with that kernel is represented.

## A power range for the squarefree kernel

Since \(24n+1\equiv1\bmod24\), both \(d,u\) are coprime to 6 and \(d\equiv1\bmod24\). The reduced congruences \(r\equiv1\bmod d,\ r\equiv s\bmod8\) determine one class modulo \(q=8d\). Its primes split for \(d\), by quadratic reciprocity (trivially when \(d=1\)). The short-interval progression theorem [Thorner and Zaman, Theorem 1.1 and (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878) puts a prime in \((V,W)\) in this class whenever \(q\le W^\kappa\), for some absolute \(\kappa>0\) and all sufficiently large \(W\). For precision, one can use a closed subinterval of \((V,W)\) whose length \(h\) is a fixed positive fraction of its upper endpoint \(y\). Their main term is \(\lambda h/\phi(q)\gg y/q^{3/2}\), including the possible exceptional zero via \(1-\beta\gg q^{-1/2}\) and (1.7). It exceeds \(y^{32/37+\epsilon_0}\) for, say, \(\epsilon_0=1/100\) and small \(\kappa\). The relative error from their Theorem 1.1 is \(O(\exp[-c_1/(\kappa+o(1))])\), which is smaller than \(1/2\) on fixing \(\kappa\) sufficiently small. As \(W\asymp n^{1/4}\), every \(d\le n^a\) qualifies for any fixed \(0<a<\kappa/4\) eventually. This proves the first assertion unconditionally.

## Number of exceptional kernels

Use a bounded number of such slabs with \(x\asymp X,\ X\le x\le 2X\) to cover \([X,2X]\). Fix a slab and a residue \(s\in\{1,3\}\). Let \(\mathcal P\) consist of the primes \(r\in(V,W)\) congruent to \(s\bmod8\). The prime number theorem for the fixed modulus 8 gives \(\#\mathcal P\gg X^{1/4}/\log X\) because \(W/V\) is a fixed constant \(>1\). Every product of four distinct primes from \(\mathcal P\) is an odd squarefree integer \(\le X\): indeed \(W<x^{1/4}/4\) and \(x\le2X\). There are \(\gg X/(\log X)^4\) such distinct products by unique factorization. Call their set \(\mathcal M\).

If \(d\le49X\) is an odd squarefree kernel congruent to \(1\bmod4\) and has no prime in \(\mathcal P\) at which \(d\) is a square (including zero), all symbols \((d/r)\) for \(r\in\mathcal P\) equal \(-1\). Every Jacobi symbol \((m/d)\) for \(m\in\mathcal M\) therefore equals \(+1\), by reciprocity and the even number of prime factors. Apply [Heath-Brown's quadratic large sieve, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf) with coefficients \(1_{\mathcal M}\). For any \(\xi>0\) it bounds the total squared character sums over all odd squarefree \(d\le49X\) by \(O_\xi(X^{1+2\xi}\#\mathcal M)\). Each bad kernel contributes \(\gg(\#\mathcal M)^2\). Thus there are \(O_\xi(X^{2\xi}(\log X)^4)\) such kernels, uniformly in the slab and \(s\). Union over the bounded number of choices and take \(\xi<\epsilon/3\) to obtain \(O_\epsilon(X^\epsilon)\) exceptional kernels.

For an exceptional \(n\in[X,2X]\) the first assertion gives \(d>X^a\) for large \(X\), so an individual kernel supports at most \(O(\sqrt{X/d})=O(X^{(1-a)/2})\) integers \(u\). The exceptional count is \(O_\epsilon(X^{(1-a)/2+\epsilon})\); take \(\epsilon=a/4\) and sum over dyadic intervals.

## Conditional finiteness

Assume GRH for real primitive Dirichlet characters. In the prime sum on \((V,W)\) in the fixed class \(s\bmod8\), count usable primes using the weight \((1+(d/r))/2\); its support also includes primes dividing \(d\), which qualify by the zero-root case. When \(d>1\), the nonprincipal primitive quadratic character \(\chi_d\) has odd conductor \(d\), so its four twists by characters modulo 8 are all nonprincipal real characters of conductor dividing \(8d\). Standard GRH Chebyshev estimates give an error \(O(\sqrt W\log^2(8dW))\) for each twist, including removal of prime powers and imprimitive Euler factors. The untwisted progression modulo 8 contributes \(\asymp W\) log-weight by the ordinary fixed-modulus prime number theorem. Since \(W\asymp n^{1/4}\) and \(d\le24n+1\), that main term dominates the error for all large \(n\). If \(d=1\), the ordinary prime number theorem in the progression suffices. There is therefore a splitting prime of the required class throughout the tail.
