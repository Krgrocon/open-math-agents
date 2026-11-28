# Exact exceptions on generalized polygonal inputs

Write \(P_s(k)=k((s-2)k-(s-4))/2\). Restrict the inputs to positive generalized \(s\)-gonal numbers, \(n=P_s(i)\) for any integer \(i\). In the five ordinary problems the summand \(P_s(j)\) must have \(j\ge0\) and the other summand must be positive and practical. The exact exceptional inputs in this infinite family are as follows.

| Order \(s\) | Sequence | Inputs without an ordinary-index representation |
|---:|---|---|
| 5 | [A373421](https://oeis.org/A373421) | 15, 22 |
| 9 | [A373611](https://oeis.org/A373611) | 46 |
| 11 | [A373615](https://oeis.org/A373615) | 11 |
| 14 | [A373617](https://oeis.org/A373617) | 11, 14, 39, 76, 125, 175, 186, 1275 |
| 15 | [A373633](https://oeis.org/A373633) | 15 |

At order 7, every positive generalized heptagonal input has a representation in Sun's signed-index problem. Exactly **1, 4, 7, 18, 27** have just one. All others have at least two. [A336431, Conjecture 1](https://oeis.org/A336431)

## An explicit factorization

Fix an order \(s\) from the table or \(s=7\), and put \(d=s-2\), \(e=s-4\). Use \(p=11,\ h=1\) for the ordinary rows, and \(p=7,\ h=2\) at \(s=7\). In each case \((p,2d)=1\) and \(p^2\ge4d+1\). Write \(n=P_s(\eta K)\) with \(K>0\) and \(\eta\in\{1,-1\}\). Suppose \(K\ge(12ph)^2\). Let \(m\) be the least power of 2 whose square is at least \(K\), so \(\sqrt K\le m<2\sqrt K\).

For \(\eta=1\) take \(K/3\le t\le K/2\) and \(j=K-2t\). For \(\eta=-1\) take \(2K/3\le t\le5K/6\) and \(j=2t-K\). In both cases \(j\ge0\) and

\[
 P_s(\eta K)-P_s(j)=t\bigl(2d(K-t)-\eta e\bigr).
\]

Restrict \(t\) to multiples of \(m\) with \(t\equiv K-\eta e/(2d)\pmod p\), a single class modulo \(pm\). Each interval has length \(K/6\ge hpm\), and contains at least \(h\) distinct such integers. Each \(t\) is practical because \(1\le t/m\le m\le\sigma(m)+1\). Also \(pt\) is practical since \(p\le t+1\). The other factor in parentheses is positive, divisible by \(p\), and at most \(p^2t\): use \(K\le3t\), \(p^2\ge4d+1\), and \(e\le t\). Thus \((2d(K-t)-\eta e)/p\) is a positive integer at most \(pt\le\sigma(pt)\). Multiplying it by \(pt\) gives a positive practical remainder. Each step uses the practical multiplier lemma. Distinct \(t\)'s give distinct \(j\)'s in the same sign case, producing the required multiplicity. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

The cutoff for \(K\) is 17,424 in the ordinary rows and 28,224 at order 7. All smaller inputs in these six problems lie within the independently enumerated interval through \(10^{10}\). The [verifier](polygonal-inputs.py) checks each cutoff and intersects the [finite exception lists](../Finite/README.md) with the exact integer quadratic criterion. It also evaluates the construction on the first 1,024 indices of every tail for each sign. This completes the classification for these inputs.
