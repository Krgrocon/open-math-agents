# Sums involving two ordinary hexagonal or two ordinary decagonal numbers

For \(s=6\) and \(s=10\), every positive integer is a positive practical number plus two ordinary \(s\)-gonal numbers (indices in \(\mathbb N_0\)). These are the hexagonal and decagonal cases of Somu and Tran's Conjecture 14. [Original paper](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) · [A373688](https://oeis.org/A373688) · [A375582](https://oeis.org/A375582)

Set \(A=(s-2)/2\), so \(A=2\) or \(4\), and put \(F(k)=Ak^2-(A-1)k\). For a positive odd \(c\), compute an integer \(g\) with the following property. For every \(n\bmod c\) and every \(u\) in the group of powers of 2 modulo \(c\), some \(0\le j<c\) makes the set

\[
   \{u z\bmod c:F(z)\equiv n-F(j)\pmod c\}
\]

nonempty, with maximum cyclic gap at most \(g\). The one-point set has gap \(c\). All these are finite computations, using just the values of \(F\) at \(0,\dots,c-1\).

Fix \(a\ge1\), \(v=2^a\) and \(M=vc\). For any \(n\) choose \(j\) by the property with \(u=v^{-1}\bmod c\). The map \(F\) permutes the residues modulo \(v\): the difference is
\((x-y)(A(x+y)-(A-1))\), whose second factor is odd. Thus there exists \(0\le k_0<v\) with \(F(k_0)\equiv n-F(j)\pmod v\). In \(k=k_0+v i\), the permitted \(i\bmod c\) are a translate of the displayed set. Each gap has length at most \(g\), so some \(0\le i<g\) works. We obtain \(0\le k<vg\) and \(M\mid n-F(j)-F(k)\).

Suppose \(M\) is practical. Every integer in the interval
\[
   L=A(vg)^2+F(c-1)+1\le n\le U=M(\sigma(M)+1)
\]
has the desired representation. Both polynomial values are nonnegative, and \(F(k)\le Ak^2\), so the remainder is positive. The quotient by \(M\) lies between 1 and \(\sigma(M)+1\). Multiplication by an integer in this range preserves practicality. [Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

Doubling \(M\) preserves its practicality and the row's uniform gap bound. It gives \(L'\le4L-3\) and \(U'\ge4U\), using \(\sigma(2M)=2\sigma(M)+\sigma(c)\). A row covering \(t\) therefore gives a row covering \(4t-3,\ldots,4t\). The following rows cover \([T,4T]\) with \(T=4615\) or \(103809\) respectively. All base moduli are practical by adjoining the prime factors of \(c\) to \(2^a\) in increasing order, each at most one more than the product accumulated so far. Strong induction on \(\lceil n/4\rceil\) covers every \(n\ge T\).

| \(s\) | \(a\) | \(c\) | \(g\) | \(L\) | \(U\) |
|---:|---:|---:|---:|---:|---:|
| 6 | 4 | 3 | 3 | 4,615 | 6,000 |
| 6 | 2 | 15 | 12 | 4,987 | 10,140 |
| 6 | 2 | 25 | 14 | 7,401 | 21,800 |
| 10 | 2 | 65 | 37 | 103,809 | 153,140 |
| 10 | 2 | 75 | 42 | 134,579 | 260,700 |
| 10 | 4 | 25 | 14 | 202,937 | 384,800 |
| 10 | 3 | 65 | 37 | 366,657 | 655,720 |

For the finite starts, form the bitset of numbers \(mj\le T\) with \(m=2^e3^b\) practical and \(1\le j\le\sigma(m)+1\), using \(b=0\) if \(e=0\). Shift the bitset by all \(F(i)\le T\) and take its union, then repeat with the first few \(F(j)\). There are 362 certified practical numbers, 49 first shifts and two second shifts for \(s=6\). For \(s=10\) the counts are 2,440, 162 and six. Every bit from 1 to \(T\) is set in each case. The [integer verifier](verify.py) reconstructs the gaps, endpoints and finite masks, then checks them against the [certificate](certificate.json).
