# Unconditional pointwise growth of Sun’s generalized heptagonal representations

Let \(G(k)=k(5k-3)/2\), and let \(K(n)\) count signed integers \(k\) for which \(n-G(k)\) is a positive practical number. For every sufficiently large positive integer,
\[
                       K(n)\gg\log n.
\]
In particular, the zero or unique representations in [Sun’s original Conjecture 1](https://oeis.org/A336431) are confined to a finite set unconditionally. Identifying every member of this set additionally requires a finite bridge to the independently checked range \(n\le10^{10}\). The argument below uses neither a quadratic character estimate nor a splitting condition on \(40n+9\).

## A pair of moduli

Put \(R=\sqrt{2n/5}\). Choose \(M=2^a5^b\), with \(a\ge10,b\ge4\), in the interval
\[
          1.002M\le R\le1.003M.                                      \tag{1}
\]
Then \(\sigma(M)/M=(2-2^{-a})(5-5^{-b})/4>2.495\), and also \(\sigma(M/2)/(M/2)>2.495\). Both moduli are practical: start with their power of two, then adjoin the factors of 5 with the [practical-number multiplier lemma, Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). It states that for practical \(s\) and \(1\le h\le\sigma(s)+1\), the product \(sh\) is practical.

The polynomial \(F(k)=5k^2-3k-2n\) has one root of each parity modulo \(2^{a+1}\): the two roots modulo 2 have odd derivative and lift one digit at a time. Its unique root modulo \(5^b\) lifts similarly from the linear equation modulo 5. By CRT each parity therefore provides a representative \(-M\le k\le M\) with \(2M\mid F(k)\), hence \(M\mid n-G(k)\).

If \(|k|\ge M/10\) keep this index and use modulus \(q=M\). Since \(M\ge640000\),
\[
 G(k)\le(5M^2+3M)/2 < (5/2)(1.002M)^2\le n,
\qquad n-G(k)\le (5/2)(1.003M)^2-M^2/40+3M/2 <2.495M^2.
\]
If \(|k|<M/10\), choose \(k'=k-M\) for \(k\ge0\), or \(k'=k+M\) for \(k<0\). Thus \(0.9M<|k'|\le M\). Modulo \(M\), \(F(k')\equiv F(k)\), so \(q=M/2\) divides \(n-G(k')\). As before \(G(k')<n\), and
\[
 n-G(k')\le (5/2)(1.003M)^2-(5/2)(0.9M)^2+3M/2
                 <2.495(M/2)^2.
\]
In either case the multiplier lemma proves practicality. The shift is even, so opposite parity branches yield distinct indices. Since \(G(i)=G(j)\) for distinct integers would require \(5(i+j)=3\), the polygonal summands are distinct as well.

## How many scales are available

There are \(\gg\log n\) distinct choices in (1), uniformly for all sufficiently large \(n\). In fact, consider \(4\le b\le(\log R)/(2\log5)\) and put \(y_b=\log_2(R/1.002)-b\log_2 5\). Take \(a=\lfloor y_b\rfloor\) when \(\{y_b\}\le\log_2(1.003/1.002)\). Then (1) holds and \(a\ge10\) eventually. The irrationality of \(\log_2 5\) follows from unique factorization. For any fixed positive-length arc on the unit circle, some finite initial segment of its irrational rotation is dense enough to meet every translate of that arc. Thus every block of a fixed number of consecutive \(b\) contains an admissible choice, independently of \(R\). This proves the count without a quantitative equidistribution theorem.

## Distinct indices from one frequently represented remainder

For each of those scales select one of the indices constructed above. Each choice gives a practical divisor \(q\in\{M,M/2\}\) of \(N=n-G(k)>0\). Group the scales by the index \(k\) and the type \(q/M=1\) or \(1/2\). In each group the distinct \(q\)’s lie in one interval of ratio \(1.003/1.002<1.001\). In particular, at most one has any given exponent at 2, and at most one has any given exponent at 5. Also \(z=|k|/R\le1\).

There is a fixed finite set of rational numbers of the form \(2^u5^v\), \(u,v\in\mathbb Z\), from which one can choose a common \(c_0\) satisfying
\[
                  0.93\le 2c_0q/R-z\le0.98                     \tag{2}
\]
for every \(q\) in this collection. To see this, take any one \(q_0\). The target \(t=(z+0.955)R/(2q_0)\) stays between \(0.47\) and \(2\). The group \(\{2^u5^v\}\) is dense in the positive reals by the same irrational rotation. By compactness, a fixed finite selection approximates every such \(t\) within relative error \(1/200\). The additional relative change from \(q_0\) to any \(q\) is less than \(1/1000\). The resulting absolute error in \(2c_0q/R\) is less than \(0.013\), proving (2).

Discard a bounded number of \(q\)’s so that \(s=c_0q\) is divisible by 4 and divides \(N\). Indeed the exponents of \(q\mid N\) at 2 and 5 must only stay a bounded distance away from 0 and from the corresponding exponents of \(N\). Each forbidden exponent removes at most one \(q\). The bound is independent of \(n\) because the set of choices for \(c_0\) is finite. The resulting \(s\)’s are all practical, being of form \(2^i5^j\) with \(i\ge2\).

If \(k\ge0\), form \(h=k-2s\), otherwise \(h=k+2s\). The indices \(h\) are all distinct. The integer \(G(h)-G(k)\) is divisible by \(s\) since \(h\equiv k\bmod 2s\). Thus \(s\mid n-G(h)\). By (2), \(0.93R\le|h|\le0.98R\) and \(s\ge0.465R\). For sufficiently large \(R\), this gives
\[
     0<n-G(h)\le(5/2)(1-0.93^2)R^2+3R/2
                  < (7/4)(0.465R)^2 \le s\sigma(s).
\]
Here \(\sigma(s)/s\ge7/4\) follows from \(4\mid s\), using the divisors \(s,s/2,s/4\). Every \(h\) is therefore a representation by the multiplier lemma.

There are at most \(2K(n)\) groups. In all, at least \(c\log n-O(K(n))\) original scales have produced pairs of different representing indices \(k,h\). The valuation of their difference is
\[
                 v_2(|h-k|)=1+v_2(c_0)+v_2(q/M)+v_2(M).
\]
Each such valuation comes from only a bounded number of original scales: the middle two terms have only finitely many choices, and among all scales in (1) at most one has any particular \(v_2(M)\). An integer set with \(K\ge1\) elements exhibits at most \(K-1\) different 2-adic valuations of nonzero pairwise differences. Indeed, each observed valuation \(i\) strictly increases the number of occupied residue classes on passing from modulus \(2^i\) to \(2^{i+1}\). The counts begin at 1 and never exceed \(K\). Thus \(c\log n-O(K(n))\ll K(n)-1\), as claimed.
