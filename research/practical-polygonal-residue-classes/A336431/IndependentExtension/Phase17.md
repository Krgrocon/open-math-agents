# A336431 Conjecture 1 on 56 additional classes modulo 136

Write \(D=40n+9\), \(G(k)=k(5k-3)/2\) for \(k\in\mathbb Z\), and \(T=10^{10}\). Suppose \(D\) is a nonzero square modulo 17, and
\[
 n\bmod136\notin \{18,19,21,30,48,63,68,129\}.
\]
These are 56 residue classes. Every positive integer in them has a positive practical remainder \(n-G(k)\). The only inputs in these classes with exactly one representation are **1, 4, 10, 14, 27, 44, 51, 53, 65, 80, 170, 182, 191, 206, 425, 437, 1340, 2273**. Every other input has at least two. [Sun's conjecture](https://oeis.org/A336431) · [Frozen four-point CRT argument](Proof.md)

## Retaining the dyadic root separation

Use \(v=2^a,\ w=5^b,\ P=17^e,\ B=vw,\ M=BP\) with \(a,e\ge1,\ b\ge0\). The admissible rows use precisely the same practicality criterion and upper endpoint \(U=M(\sigma(M)+1)\) as in the [four-point argument](Proof.md). All comparisons below concern the shorter circular displacement, where \(\|x\|_m=\min(x\bmod m,-x\bmod m)\).

Choose odd \(s\bmod32\) up to sign with \(s^2\equiv D\bmod64\), and \(r\bmod17\) up to sign with \(r^2\equiv D\bmod17\). The dyadic phase \(s\) exists because \(D\equiv1\bmod8\), or directly by checking the eight odd classes up to sign modulo 32. Its class up to sign is unique, since exactly one of the sum and the difference of two odd representatives has 2-adic valuation one unless one of them is zero, in which case the conclusion follows directly.

At a root \(x\) of \(F(x)=5x^2-3x-2n\) modulo \(2v\), put \(\nu=10x-3\). Then \(\nu^2-D=20F(x)\) is divisible by \(8v\). Write \(m=\min(2v,32)\). Thus \(\nu^2\equiv s^2\bmod 2m\), which by factoring the difference of squares gives \(\nu\equiv\pm s\bmod m\). The other dyadic root is \(3/5-x\bmod2v\). The difference between these two roots is \(\nu/5\bmod2v\). Preserving the odd CRT coordinates means that a displacement is a multiple of \(wP\). Its minimum absolute value is therefore at least
\[
 J_2=wP\,\big\|s(5wP)^{-1}\big\|_m .
\]
Switching the two \(P\)-roots while preserving both other coordinates similarly costs at least \(J_{17}=2B\|r(10B)^{-1}\|_{17}\), as in the previous proof. The four-point rectangle has maximum two-step circular gap at most \(2M-\max(J_2,J_{17})\). Taking
\[
 H=\left\lceil\frac{2M-\max(J_2,J_{17})}{2}\right\rceil,\qquad L=G(-H)+1
\]
therefore gives two distinct admissible indices \(|k|\le H\) for each \(L\le n\le U\) with this phase pair. Positivity and practicality of the two remainders follow from the multiplier lemma.

When \(M\) is multiplied by 5, transform \((s,r)\) into \((5s,5r)\), reducing up to sign. Both \(J_2\) and \(J_{17}\) increase by exactly a factor of 5, and \(H'\le5H\). The next row covers \(25t,\ldots,25t+24\) for every integer \(t\) in the old one by the same endpoint inequalities as before.

The [standalone extension checker](phase17.py) enumerates all eight possible \(s\)'s and eight possible \(r\)'s. For each pair it calculates the rows and checks their union against every integer in \([T,25T]\) by exact comparisons of consecutive interval endpoints. It keeps precisely the pairs whose entire fivefold multiplication orbit passed. There are 56 retained pairs. Strong induction on the integer to be covered proves coverage for all \(n\ge T\) at each retained phase pair. This argument first establishes abstract interval coverage at each phase pair, so it does not require the smaller integer in the induction to have that phase. Direct translation by \(s^2\equiv40n+9\bmod64\), \(r^2\equiv40n+9\bmod17\) gives the 56 stated residues. The verifier additionally solves the original polynomial congruences for 801 actual integers and checks two signed witnesses at the resulting endpoints and midpoints. The previously exhaustive search through \(T\) supplies the exact singleton list, including its endpoint. [Finite data and construction](../../A373421/Finite/README.md)

## Expanded exact classification

Combine these 56 classes with the previously proved \(0,1,4,7\bmod9\), \(0,4,6\bmod7\), \(1,3,5,7\bmod13\), and the class where \(q^2\mid40n+9\) for some \(3\le q\le379\). The union has density **87.968254666227%**. Its exact complement density is
\[
 \frac{5}{9}\frac{27}{49}\frac{116}{169}\frac{169}{289}
 \prod_{\substack{11\le p\le379\\p\ {\rm prime},\ p\notin\{13,17\}}}(1-p^{-2}).
\]
The modulus-17 contribution excludes \(56/136\) from the new classes and \(1/289\) from the disjoint square-divisor class \(289\mid D\), leaving \(169/289\). The dependence of the new condition on \(n\bmod8\) causes no further interaction: every other prime-square factor has odd modulus coprime to \(8\cdot17\). The [earlier proof](Proof.md) gives the other factors. CRT multiplies these remaining proportions.

Every positive integer in this combined union has at least two representations except for the following **30 singletons**:
**1, 3, 4, 7, 10, 11, 14, 18, 27, 44, 51, 53, 65, 68, 77, 80, 92, 125, 170, 179, 182, 185, 191, 206, 296, 425, 437, 1340, 2273, 5591**. The full conjecture remains open outside this explicit union.

Run `python phase17.py` alongside the frozen `verify.py` and its finite report in the earlier directory layout. All arithmetic uses Python's standard library.
