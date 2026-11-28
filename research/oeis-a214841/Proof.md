# Every integer greater than four is a practical number plus half a smaller practical number

For every integer $n>4$, there are positive practical numbers $p,q<n$ with $2n=2p+q$. A practical number is a positive integer $m$ for which every integer in $[0,m]$ is a sum of distinct divisors of $m$. This proves Zhi-Wei Sun's assertion in Remark 4.26(a), printed page 21 of version 26 of his preprint. The numbers of representations form OEIS A214841. [Original remark](https://arxiv.org/pdf/1211.1588v26#page=21) · [OEIS A214841](https://oeis.org/A214841)

## Products of practical numbers

The Stewart–Sierpiński criterion says that $m=\prod_i p_i^{a_i}$, with the primes in increasing order, is practical exactly when each $p_i$ is at most one plus the sum of the divisors of the product of the preceding prime powers. The empty product is 1. In particular every power of 2 is practical, and $2^b r^a$ is practical whenever $r$ is prime and $r\le 2^{b+1}$.

If $m$ is practical, then every $m j$ with $1\le j\le 2m$ is practical. Indeed $m-1$ is represented by proper divisors of $m$, so $\sigma(m)+1\ge2m$. For a prime factor $r$ of $mj$, if some prime factor of $m$ is at least $r$, compare $r$ to the least such prime using the criterion for $m$. The prime powers preceding that prime in $m$ divide the product of the prime powers preceding $r$ in $mj$. Otherwise $m$ itself divides the product preceding $r$, and $r\mid j$, so $r\le j\le\sigma(m)+1$. This proves the criterion at each $r$. The Lean proof derives the product rule directly from the divisor-subset definition.

## Choosing the scale

For every $n\ge9601$ there is a practical number $P\ge2$ coprime to 3 for which

$$3P^2+2\le 2n,\qquad n\le 2P^2.$$

The following initial scales cover all integers from 9601 through 38404.

| $P$ | Least $n$ | Greatest $n$ |
|---:|---:|---:|
| 80 | 9601 | 12800 |
| 88 | 11617 | 15488 |
| 100 | 15001 | 20000 |
| 112 | 18817 | 25088 |
| 128 | 24577 | 32768 |
| 140 | 29401 | 39200 |

The first five practical numbers in the table follow from the prime-power case above. For 140 use $20\cdot7$. For $n>38404$, choose a scale $P$ for $m=\lceil n/4\rceil$ by strong induction. Then $2P$ is practical and coprime to 3. Since $4m-3\le n\le4m$, multiplying the inequalities for $m$ by 4 gives the required bounds for $n$ and $2P$. In particular $2n\ge8m-6\ge4(3P^2+2)-6=3(2P)^2+2$.

## The two summands

Let $R$ be the least power of 3 for which $P\le4R$. Then $4R<3P$. This is immediate if $R=1$, since $P\ge2$, and otherwise follows from $4R/3<P$. Consequently $2RP<n$, using $3P^2+2\le2n$.

The Chinese remainder theorem gives a $v$ with $1\le v\le RP$, $R\mid v$, and $v\equiv n\pmod P$. Take $v=RP$ if its least nonnegative representative is zero. Write $v=Rs$ and $n-v=Pt$. Then

$$1\le s\le P\le4R,\qquad 1\le t\le 2P.$$

Here $n-v>0$ follows from $2v<n$, and $t\le2P$ follows from $n\le2P^2$. Both $P$ and $2R$ are practical. The product rule shows that $p=Pt=n-v$ and $q=2Rs=2v$ are practical. Both are strictly smaller than $n$, and $2p+q=2n$.

For $5\le n\le9600$, the enclosed Lean certificate proves the same assertion by finite calculation. The independent Python verifier reconstructs the complete practical-number table from increasing divisors and finds a witness pair at each of the 9,596 integers. Run the included verifier with Python 3 to repeat the calculation.

