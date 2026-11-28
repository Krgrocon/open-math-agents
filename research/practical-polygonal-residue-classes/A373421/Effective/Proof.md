# Effective residue classes for practical numbers plus one pentagonal number

Put \(P(k)=k(3k-1)/2\) for \(k\ge0\), \(D=24n+1\), and \(T=10^{10}\).
Write \(Q_p\) for the condition that \(D\) is a nonzero square modulo \(p\).
Call \(n>0\) exceptional if it cannot be written as a positive practical integer plus \(P(k)\).

**Theorem.** Among all \(n\equiv0,2\pmod5\), the exceptional integers are precisely \(10,15,22,27\).
Among all \(n\equiv0,1,5\pmod7\), they are precisely \(15,22,103\).
More generally, let \(\mathcal U\) consist of the integers satisfying \(Q_5\), \(Q_7\), or at least one of the following six conjunctions.

| First prime | Second prime |
|---|---|
| 11 | 13, 17, 19, or 23 |
| 13 | 17 or 19 |

The complete exceptional set in \(\mathcal U\) is
\(\{10,15,22,27,103,114,244,494\}\).
The complement of \(\mathcal U\) consists of exactly \(5{,}092{,}056\) classes modulo \(37{,}182{,}145\), a density of approximately \(13.6949\%\).
Every possible additional exception to [Somu and Tran's conjecture](https://oeis.org/A373421) lies in that complement above \(T\).
The classification of that remaining set is open. The arithmetic certificate uses the [checked finite range](../Finite/README.md).

## From a circular gap to a practical remainder

Let \(M\) be practical and suppose the solutions to \(P(k)\equiv n\pmod M\) include a set of residues modulo \(2M\) with largest circular gap \(G\). Translating all residues preserves \(G\). A nonnegative solution \(k\le G\) exists by considering the interval starting at zero. Consequently every integer with the prescribed congruences in the closed interval
\[
 L(G)=1+\lceil3G^2/2\rceil\ \le n\le\ U(M)=M(\sigma(M)+1)
\]
is represented. Indeed \(n-P(k)=Mt\) with \(1\le t\le\sigma(M)+1\); the practical multiplier lemma makes this a positive practical number. [Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

All moduli below begin with \(S=2^a3^b\), \(a\ge1,\ b\ge0\). Powers of two are practical by binary expansion. Repeated adjunction of 3 is permitted by the multiplier lemma, starting with \(\sigma(2^a)+1\ge4\). Each further prime is adjoined when at most the current practical product; this also permits any additional powers of that prime.

## Two dyadic roots and dilation by three

Fix \(p\) and \(e\), with \(Q_p\) holding. Choose \(A\ge1\). One can choose roots
\[
 v^2\equiv D\pmod{2^{A+3}},\qquad r^2\equiv D\pmod{p^e}.
\]
The first exists because \(D\equiv1\pmod8\). From a root modulo \(2^h\), \(h\ge3\), testing the root and its translate by \(2^{h-1}\) gives a root modulo \(2^{h+1}\). The second lifts successively from \(p\) since its derivative \(2r\) is a unit.

For \(1\le a\le A\), \(0\le f\le e\), set \(q=p^f\), \(M=Sq\), admitting \(f>0\) when \(p\le S\). Put \(F(k)=3k^2-k-2n\), so that \(2M\mid F(k)\) gives \(M\mid P(k)-n\). The possible components of \(k\) are as follows.

* Modulo \(2^{a+1}\) use \(k_\pm=3^{-1}(1\pm v)/2\), with division by 2 taken in the integers first. These solve \(F(k)=0\): \(6k-1\equiv\pm v\bmod 2^{a+2}\) implies \((6k-1)^2\equiv v^2\bmod 2^{a+3}\), and \(12F(k)=(6k-1)^2-D\). Their difference is \(v/3\bmod 2^{a+1}\).
* Modulo \(3^b\) there is a common root. Modulo 3 the equation is linear and \(F'(k)=6k-1\) is a unit, giving a lift at every power.
* For \(q>1\), \(k_\pm=6^{-1}(1\pm r)\bmod q\) are roots by the same quadratic identity. Their difference is \(r/3\bmod q\). For \(q=1\) this component is empty.

By CRT the resulting residues modulo \(2M\) are a common translate of \(\{0,B,C,B+C\}\), reduced modulo \(2M\). Here \(B\) is \(v/3\bmod 2^{a+1}\) and zero on the odd factor, while \(C\) is \(r/3\bmod q\) and zero on \(2S\); put \(C=0\) when \(q=1\). The largest gap therefore depends only on the signed classes \(v\bmod 2^{A+1}\), \(r\bmod p^e\), with signs independently irrelevant.

The following finite checks cover every integer of \([T,9T]\) for every indicated pair of signed classes. The class counts are \(2^{A-1}\varphi(p^e)/2\).

| \(p\) | \(e\) | \(A\) | Signed root pairs |
|---:|---:|---:|---:|
| 5 | 1 | 9 | 512 |
| 7 | 2 | 12 | 43,008 |

To extend the interval coverage, replace \(S\) by \(3S\) and both roots by three times their former values. Then \(2M,B,C\) are all multiplied by 3: multiplication gives exactly the required dyadic and \(q\)-component differences, with zero on the enlarged \(3\)-part. Thus \(G'=3G\) and \(L(G')\le9L(G)-8\). The ceiling in \(L\) gives this inequality for both parities of \(G\). Writing \(M=3^b h\) gives
\[
 \sigma(3M)=3\sigma(M)+\sigma(h),\quad h=2^a q,\quad \sigma(h)\ge3.
\]
Hence \(U(3M)\ge9U(M)\). The enlarged product is practical.

Strong induction on the numerical target now gives the same coverage for every integer \(n\ge T\) and **every** abstract root signature. If \(n>9T\), apply induction to \(t=\lceil n/9\rceil\) with the desired signatures divided by 3 in their respective residue rings. The scaled interval contains \(9t-8,\ldots,9t\), hence contains \(n\). This step concerns intervals indexed by arbitrary signatures and requires no discriminant condition on \(t\). For the final integer \(n\) take its genuine two roots and apply the practical remainder argument.

## Pairs of odd primes and dilation by two

Suppose \(Q_p,Q_q\) both hold and fix unit square roots at both primes. Use any \(d=p,q,pq\), taking \(M=Sd\). Adjoin its distinct prime factors in increasing order, each at most the current product. Fix one root modulo \(2S\) as above and consider \(k=k_0+2Si\). At every prime \(\ell\mid d\) the two possibilities for \(i\) differ by \(r_\ell/(6S)\bmod\ell\). On \(\mathbb Z/d\mathbb Z\), form the CRT element \(H_\ell\) with precisely that component and zeros on the other primes. The subsets of the \(H_\ell\) give all possible offsets in \(i\), up to translation. If their largest circular gap is \(g\), then \(G=2Sg\) is the gap in \(k\). Thus the lower endpoint is \(6S^2g^2+1\).

For each of the six displayed pairs, every possible pair of signed unit roots has a cover of \([T,4T]\). Replacing \(S,r_p,r_q\) by \(2S,2r_p,2r_q\) leaves the gaps in \(i\) fixed and gives \(L'=4L-3\). Also \(\sigma(2M)=2\sigma(M)+\sigma(M/2^a)\ge2\sigma(M)+1\), so \(U'\ge4U\). Division by four and inversion of 2 in the two root rings now give coverage of every integer \(n\ge T\), by the same interval induction as above.

For comparison, searching only the original one-root-at-2, one-extra-prime row \(M=pS\), \(S\ge p\), is insufficient at this cutoff. Among all 44 primes \(5\le p\le199\), only \(p=5\), \(r=\pm2\) covers \([T,4T]\); its doubling orbit also needs \(r=\pm1\), whose first uncovered integer is \(12{,}078{,}182{,}401\). This is a gap in that row construction. The scan is exhaustive for its hypotheses since \(g\ge(p+1)/2\) bounds \(S\) from \(6S^2g^2+1\le4T\).

## Finite verification and density

[effective.py](effective.py) generates [certificate.json](certificate.json) using integer arithmetic. It constructs the first family's root offsets by changing one CRT component at a time. [independent.py](independent.py) reconstructs actual CRT representatives instead, computes the circular gaps directly, and checks each closed interval union by extending the furthest covered endpoint. For the prime pairs it enumerates actual roots modulo each odd product. It also compares sample gaps with direct enumeration of \(P(k)\bmod M\).

Because \(24\) is a unit modulo every prime in the certificate, \(Q_p\) holds on \((p-1)/2\) of the \(p\) classes and fails on the remaining \((p+1)/2\), including zero discriminant. CRT makes these counts independent at different primes. Enumerating the patterns that omit \(Q_5,Q_7\) and every listed conjunction gives the exact complement count. This is the density of the remaining candidate residue classes. The exact finite exceptions in the theorem come from filtering the independently reproduced [ten-billion result](../Finite/result-A373421.json).

Run the following from this directory with Python 3.10 or later. Both scripts check the SHA-256 of the bundled [finite input](finite-through-ten-billion.json). The comparison checks the newly calculated JSON against the saved certificate.

~~~sh
python effective.py > regenerated.json
python -c "import json; a=json.load(open('regenerated.json')); b=json.load(open('certificate.json')); raise SystemExit(a != b)"
python independent.py
~~~
