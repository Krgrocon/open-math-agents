# Signed heptagonal representations on new residue classes

Put \(G(k)=k(5k-3)/2\) for \(k\in\mathbb Z\) and \(D=40n+9\). A representation is an integer \(k\) such that \(n-G(k)\) is positive and practical. The following infinite classes satisfy both assertions of Sun's first conjecture, including its precise singleton exceptions. [OEIS A336431](https://oeis.org/A336431)

| Condition on \(n>0\) | Integers in this class with exactly one representation |
|---|---|
| \(n\bmod7\in\{0,4,6\}\) | 4, 7, 11, 14, 18, 27, 53, 77, 125, 179, 182 |
| \(n\bmod13\in\{1,3,5,7\}\) | 1, 3, 7, 14, 18, 27, 44, 53, 68, 92, 170, 185, 1340, 5591 |
| \(q^2\mid D\) for some integer \(3\le q\le379\) | 1, 4, 7, 18, 27, 296 |

Every other integer in each row has at least two representations. These sets overlap. The first two, together with the previously proved classes \(0,1,4,7\bmod9\), comprise 639 of the 819 residue classes modulo \(7\cdot9\cdot13\), or density \(71/91\). The third condition gives additional inputs. The finite portion of the assertions uses the earlier exact search through \(10^{10}\), where there were no missing representations and exactly Sun's 39 singletons. [Modulo 9 result](../heptagonal-thirds.md) · [Finite verification](../../A373421/Finite/README.md)

Including all the square-divisor classes in the third row, the exact density is
\[
1-\frac59\,\frac{27}{49}\,\frac{116}{169}
  \prod_{\substack{11\le p\le379\\p\ {\rm prime},\ p\ne13}}(1-p^{-2})
=0.79496197301026\ldots.
\]
Indeed the square-divisor condition is the union of \(p^2\mid D\) for odd primes \(p\le379,\ p\ne5\). The condition for \(p=3\) is already contained in \(n=0\bmod9\). Among 49 residues, the 21 with a nonzero square discriminant mod 7 are disjoint from the one with \(49\mid D\). Among 169 residues, the 52 covered by the second row are disjoint from the one with \(169\mid D\). The remaining 70 prime squares have one selected class apiece. CRT multiplies the uncovered proportions. Within this union there are exactly **22** singleton inputs: **1, 3, 4, 7, 10, 11, 14, 18, 27, 44, 53, 68, 77, 92, 125, 170, 179, 182, 185, 296, 1340, 5591**. Every other input in the union has at least two representations.

## The second gap between four CRT classes

Fix a prime \(p=7\) or 13 with \(D\) a nonzero square modulo \(p\). Choose \(r^2\equiv D\pmod p\). Set \(v=2^a\), \(w=5^b\), \(P=p^e\), \(B=vw\), \(M=BP\), and \(W=2M\), with \(a,e\ge1\), \(b\ge0\). We use the rows where \(b=0\) or \(a\ge2\), and \(p\le\sigma(B)+1\). They make \(B\) and \(M\) practical by adjoining factors successively using the practical multiplier lemma. Write \(F(k)=5k^2-3k-2n\). Its unique root modulo \(w\) lifts from its simple root modulo 5. The two opposite-parity roots modulo \(2v\) lift from 0 and 1 modulo 2, since \(10k-3\) is odd. Since \((10k-3)^2-D=20F(k)\), the nonzero roots \(r,-r\bmod p\) uniquely lift and give two roots of \(F\bmod P\). [Practical multiplier lemma, Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

By CRT these four allowable classes modulo \(W\) have the form \(z+\{0,d,h,d+h\}\). Here \(d\) flips the \(P\)-root and preserves the other coordinates, while \(h\) flips the dyadic root. We may translate the configuration and reverse the sign of either generator so that \(0<d,h\le W/2\). The four points are distinct. In the order \(0,\min(d,h),\max(d,h),d+h\), the circular distances from each point to the point two steps ahead are either \(\max(d,h)\) or \(W-\max(d,h)\). Their maximum is therefore \(W-\max(d,h)\).

The shorter representative \(d\) is \(2B\) times the smaller absolute residue modulo \(P\) of \(\pm R/(10B)\), where \(R\) is either lift of \(r\). Consequently \(d\ge 2B\min(t,p-t)\), where \(t=r(10B)^{-1}\bmod p\). This bound remains valid when \(e>1\), since reducing a representative modulo \(p\) cannot increase its minimum absolute value. The nonzero \(h\) is a multiple of \(wP\), so \(h\ge wP\).

For rows that scale by 5 put \(J=\max(2B\min(t,p-t),wP)\). For rows that scale by 2 put \(J=2B\min(t,p-t)\). Let
\[
 H=\left\lceil(W-J)/2\right\rceil,\qquad
 L=G(-H)+1,\qquad U=M(\sigma(M)+1).
\]
Every closed interval of length \(W-J\) contains at least two permissible classes with their integer translates. In particular there are two distinct admissible integers \(|k|\le H\). Each has \(M\mid n-G(k)\). For \(L\le n\le U\), each remainder is positive, and its quotient by \(M\) is at most \(\sigma(M)+1\), hence these remainders are practical. The equality \(G(k)=G(j)\) for distinct integer indices would require \(5(k+j)=3\), so the representations are distinct.

### Scaling and finite rows

Multiplying \(M\) by \(\ell=2\) or 5, use signature \(\ell r\bmod p\) in the new row. This preserves \(t\) up to sign because \(B\) has also been multiplied by \(\ell\). The new \(J\) is \(\ell J\) under the corresponding rule above, so \(H'\le\ell H\) and \(L'\le\ell^2 L\). Write \(M=\ell^hK\) with \((K,\ell)=1\). Then \(\sigma(\ell M)=\ell\sigma(M)+\sigma(K)\), so \(U'-\ell^2U=\ell M(\sigma(K)+1-\ell)\ge\ell^2-1\), since \(p\mid K\) and \(p\ge7\). Multiplication by \(\ell\) preserves practicality by the multiplier lemma. A row containing \(t_0\) consequently supplies all integers from \(\ell^2 t_0\) through \(\ell^2 t_0+\ell^2-1\) at the transformed signature.

The following finite covers include *every integer* in \([T,\ell^2 T]\) for each listed square-root signature up to sign. Each listed group is closed under multiplication by \(\ell\) up to sign. Strong induction on \(\lfloor n/\ell^2\rfloor\), with the signature treated as a separate variable, yields a row for every integer \(n\ge T\) and each signature in the group.

| Prime | Scale | Root signatures up to sign | \(T\) | Maximum rows per signature |
|---:|---:|---|---:|---:|
| 7 | 2 | 1, 2, 3 | 3,686,457,601 | 3 |
| 13 | 5 | 1, 5 | 3,062,552,501 | 4 |
| 13 | 5 | 4, 6 | 765,651,251 | 4 |

Since \(D=40n+9\), the signatures in the table give exactly the stated residue classes of \(n\). All three thresholds lie below \(10^{10}\). The [certificate](certificate.json) lists the endpoints, dyadic exponent, \(w,P,H\) for each row. The [verification script](verify.py) reconstructs them and verifies the cyclic order formula independently on 16, 32 and other small dyadic moduli. For each selected row, it also solves the actual polynomial congruences and checks two signed indices near each endpoint and midpoint, for 72 witness tests in total.

## A square divisor of the discriminant

If \(q^2\mid D\), \(q\ge3\), then \(q\) is coprime to 10. Every \(k\equiv3/10\bmod q\) satisfies \(q^2\mid F(k)\), by the same square-completion identity. This does not require \(q\) prime. Let \(B=2^a5^b\) be practical as above, with \(q\le\sigma(B)+1\), and take \(M=Bq^2\). Multiplying first by \(q\) and then by \(q\) makes \(M\) practical. Indeed \(\sigma(Bq)\ge\sigma(B)\) since \(B\mid Bq\). In each of the two dyadic branches the congruences produce one class modulo \(2Bq\). Each class separately has a representative with \(|k|\le Bq\). Thus all integers in \([G(-Bq)+1,M(\sigma(M)+1)]\) with \(q^2\mid D\) have two representations.

The intervals for \(B,2B,4B,\ldots\) overlap. In fact \(\sigma(M)\ge q^2\sigma(B)\), and \(\sigma(B)\ge3B/2\), since \(B\) and \(B/2\) divide \(B\). The upper endpoint is at least \((3/2)B^2q^4\). The next lower endpoint minus 1 is \(10B^2q^2+3Bq\le(21/2)B^2q^2\), using \(Bq\ge6\). For every \(q\ge3\) the first bound exceeds the second. Hence all \(n\ge G(-Bq)+1\) in the progression have at least two representations. For any fixed \(q\) one may always use a dyadic \(B\) with \(2B\ge q\).

The single choice \(B=160=32\cdot5\) works for every \(q\le379\) since \(\sigma(160)=63\cdot6=378\). Its worst threshold, at \(q=379\), is 9,193,114,961. Intersecting the earlier finite singleton list with this divisibility condition therefore proves the third row for all positive \(n\). The verifier checks the finite report digest and also tests 453 actual CRT constructions using the 151 coprime integers \(3\le q\le379\) at three scales.

## Multiplicity for all nonsquarefree discriminants

Write \(D=du^2\) with \(d\) squarefree and \(u>1\). There are at least two representations for all sufficiently large such inputs. More precisely, for every \(\epsilon>0\) the number of signed representations is
\[
 R(n)\gg_\epsilon \min\{u,n^{1/4-\epsilon}\}.
\]

For \(n\ge u^6\) choose dyadic \(B\) with \(\sqrt n/u^2\le B<2\sqrt n/u^2\). Then \(B\ge u\), \(M=Bu^2\) is practical, and \(M(\sigma(M)+1)\ge B^2u^4\ge n\). Each of the two constructed residue classes modulo \(2Bu\) supplies at least \(\lfloor u/4\rfloor\) indices in the interval \([-\sqrt n/2,\sqrt n/2]\), since its length is \(\sqrt n\) and \(2Bu<4\sqrt n/u\). At every such index \(G(k)\le5n/8+3\sqrt n/4<n\). For \(u=3\) the fixed-\(q\) argument ensures two representations once \(n\ge100\); thus this case causes no loss in the lower bound.

For \(n<u^6\), \(d\le (40n+9)/u^2<41n^{2/3}\) for \(n\ge9\). The previously established pointwise Burgess argument applies with any fixed exponent in \((2/3,1)\), for example \(3/4\). It gives \(R(n)\gg_\epsilon n^{1/4-\epsilon}\) for sufficiently large \(n\) in this case. Its finite cutoff can be ineffective. Only the bounded-square-divisor and split-prime progressions above have the stated exact singleton classifications for every input. [Pointwise estimate for power-sized kernels](../C1-multiplicity.md)

For an additional qualitative restriction, fix any prime \(p\ne2,5\). If \(D\) has a square root modulo \(p\), even when it is zero, CRT with that root and the *two* dyadic roots supplies two representatives of size at most \(M=2^a5^bp\). As \(a,b\) tend to infinity the ratio \(\sigma(M)/M\) tends to \((5/2)(1+1/p)>5/2\). Choose constants \(5/2<c_1<c_2<(5/2)(1+1/p)\). All sufficiently large \(n\) allow a choice with \(c_1 M^2<n<c_2 M^2\): finitely many sufficiently large \(a\)'s yield an arbitrarily fine mesh of fractional parts of \(a\log_5 2\), by irrationality, and then \(b\) is chosen as the integer part of the required logarithm and tends to infinity. The \(a\)'s in this mesh can start arbitrarily far out, so the limiting abundancy exceeds \(c_2\) uniformly. Both remainders are therefore practical. In particular, along any unbounded sequence of hypothetical inputs with fewer than two representations, \(D\) must eventually be a quadratic *nonresidue* modulo each fixed \(p\ne2,5\).
