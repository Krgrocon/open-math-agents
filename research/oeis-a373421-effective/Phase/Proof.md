# An obstruction to annular covers using only powers of 2 and 3

Put \(P(x)=x(3x-1)/2\). An annular certificate for \(n\) consists of \(k\ge0\) and \(M=2^a3^b\) such that
\[
 M\mid n-P(k),\qquad 0<n-P(k)\le M(\sigma(M)+1).
\]
The ordinary index \(k\) is integral. Practicality of \(M\) gives the desired practical remainder by the multiplier lemma. The numerical obstruction below even allows the nonpractical odd powers of 3 as possible moduli.

## A gap in the single common phase at every scale

For any real \(t>0\) write \(u=(1+\sqrt{1+24t})/6\), so \(P(u)=t\). For every \(M=2^a3^b\) one has \(\sigma(M)<3M\), and therefore \(\sigma(M)+1\le3M\). Consider any real phase \(h=u+\epsilon\) with \(0\le\epsilon\le1/3\). No nonnegative member \(k\) of \(h+2M\mathbb Z\) can lie in the admissible annulus \(0<t-P(k)\le M(\sigma(M)+1)\).

Indeed, \(k\ge u\) gives \(P(k)\ge t\). Otherwise the distance \(d=u-k=2jM-\epsilon\) for an integer \(j\ge1\) satisfies \(d\ge5M/3\). Since \(k\ge0\) and \(u+k=d+2k\ge d\),
\[
 t-P(k)=d(3(u+k)-1)/2\ge d(3d-1)/2\ge10M^2/3>3M^2.
\]
This excludes the complete annular window, including targets with \(t>M(\sigma(M)+1)\). The forbidden phase interval is common to every row. In particular the right endpoint \(h=u\) is a genuine simultaneous modular root whenever \(t=P(K)\) with integral \(K\).

## Both genuine roots can fail at an actual target

Take \(K=84{,}101\) and \(n=P(K)=10{,}609{,}425{,}251\), inside the proposed seed slab \([10^{10},4\cdot10^{10}]\). For every \(k=0,\ldots,K-1\), let \(R=n-P(k)\) and take its greatest \(\{2,3\}\)-smooth divisor \(m=2^{v_2(R)}3^{v_3(R)}\). Every smooth modulus dividing \(R\) divides \(m\), so both its size and its divisor sum are at most the corresponding quantities for \(m\).

The exact minimum is
\[
 \min_{0\le k<K}\frac{R}{m(\sigma(m)+1)}=\frac{4843}{3851}>1 .
\]
It is attained at \(k=64{,}418\), where \(R=4{,}384{,}939{,}374\), \(m=39{,}366=2\cdot3^9\), and \(\sigma(m)=88{,}572\). Indices \(k\ge K\) have nonpositive remainder. Thus every one of the proposed smooth-modulus certificates fails, even when each modular root and shift is available.

A second computation checks only 198 exponent pairs. Write \(H=6K-1\) and \(d=K-k\). Then
\[
 2R=d(H-3d).
\]
Since \(H\equiv-1\pmod3\), \(3^b\mid R\) forces \(3^b\mid d\). If \(d\) is even, the other factor is odd, so \(2^{a+1}\mid d\) is necessary. This is the previously excluded common phase \(k\equiv K\bmod 2M\). If \(d\) is odd, \(2^{a+1}\mid H-3d\) is necessary and sufficient for the dyadic part. Write \(q=3^b\); the smallest possible positive \(d\) on this branch is
\[
 d_0=q\bigl(H(3q)^{-1}\bmod 2^{a+1}\bigr).
\]
The represented residue in parentheses is odd. When \(d_0>K\) the row has no index. Otherwise \(d_0\) minimizes the remainder on the branch, since \(P(k)\) is increasing at nonnegative integral indices. Furthermore \(q\le K\) and \(2^{a+1}\le H\), as \(0<H-3d<H\). Thus \(0\le b\le10,\ 0\le a\le17\). Of these 198 rows, 89 have an admissible index; checking them gives the same minimum. The algebraic bound in the even branch gives a ratio greater than the recorded minimum here: if \(d\ge2M\), then \(R\ge M(6M-1)\), and \((6M-1)/(3M)\ge5/3>4843/3851\).

## An ordinary representation

The target itself has the representation \(n=P(2)+10{,}609{,}425{,}246\). The latter number factors as \(2\cdot3\cdot7\cdot17^2\cdot97\cdot9011\). In ascending prime order the next prime is at most the preceding divisor sum plus one, whose successive values are \(2,4,13,97,29{,}473,2{,}888{,}257\). The Stewart–Sierpiński criterion gives practicality. Even the single extra prime 5 repairs this instance in the original multiplier framework:
\[
 n=P(25{,}126)+(5\cdot2^{15})\cdot58{,}975,\qquad
 58{,}975\le 6(2^{16}-1)+1 .
\]
The multiplier lemma and the criterion are recorded in [Somu and Tran, JIS 27 (2024)](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The unclassified cases of [A373421](https://oeis.org/A373421) remain open.

Running \(\texttt{python check.py}\) with Python 3.8 or later reproduces the [exact audit](result.json), including both independent computations and the positive witnesses.
