# Infinitely many practical triples of the form $q,q+2,q^2+2$

Krgrocon · 28 November 2026

For infinitely many powers of two $q$, both $q+2$ and $q^2+2$ are practical. This proves the infinitude asked in [OEIS A294225](https://oeis.org/A294225). The argument uses one published practical-number lemma, standard cyclotomic identities, and two finite lists of small integer inequalities. The accompanying `check_seeds.py` verifies these inequalities using standard Python. The largest power of two computed by the checker is $2^{27}$.

## Practical products and cyclotomic factors

A positive integer is practical if each positive integer up to it is a sum of distinct positive divisors. We use the practical-number multiplication lemma. If $M$ is practical and $1\le v\le2M$, then $Mv$ is practical. This is Lemma 2.1 in [Wang and Sun](https://arxiv.org/pdf/1809.01532), attributed there to Melfi. It permits repeated prime factors.

For an odd positive integer $N$, write $Q_N=2(2^N+1)$. The identity

$$
 2^N+1=\prod_{d\mid N}\Phi_{2d}(2)
$$

follows by dividing the cyclotomic factorizations of $2^{2N}-1$ and $2^N-1$. For every $h\ge1$ we have

$$
 2^{\varphi(h)-2}<\Phi_h(2)<2^{\varphi(h)+2}.                 \tag{1}
$$

Indeed, the quotient of $\Phi_h(2)$ by $2^{\varphi(h)}$ is the product of $(1-2^{-j})^{\mu(h/j)}$ over $j\mid h$. Its numerator and denominator, when written as products of distinct terms $1-2^{-j}$, are each between $147/512$ and $1$. The first three factors of the infinite product multiply to $21/64$. The product of the remaining factors is at least $1-\sum_{j\ge4}2^{-j}=7/8$.

Say that an odd positive integer $N$ has a **divisor ordering of deficit at most three** if one can list its divisors so that each $w=\varphi(d)$ satisfies $w\le 3+S$, where $S$ is the sum of the preceding weights. The sum of all the weights is $N$.

**Extension lemma.** Suppose $N\ge64$ has such an ordering and $Q_N$ is practical. Let $r$ be an odd prime not dividing $N$ with $6(r-1)\le N$. For every $a\ge1$, $N r^a$ has a divisor ordering of deficit at most three and $Q_{Nr^a}$ is practical.

Retain the original ordering and append, for each $j=1,\ldots,a$, the list of $d r^j$ over the old divisors $d$ in the same order. In the new block the weights equal $cw$, where $c=(r-1)r^{j-1}$. All previous blocks together have total weight $Nr^{j-1}$. Thus the deficit for the new term is at most $3c-Nr^{j-1}\le0$.

For practicality, at the start of the $j$-th block the product is $Q_{Nr^{j-1}}>2^{Nr^{j-1}+1}$. Each factor already adjoined in this block has the form $\Phi_{2dr^j}(2)>2^{c\varphi(d)-2}$ by (1), since $N$ is odd. If $i$ factors in this block have been adjoined, twice the current product exceeds $2^{Nr^{j-1}+2+cS-2i}$. The next factor is less than $2^{cw+2}$. It fits by the multiplication lemma, since

$$
 c(w-S)+2i\le 3c+2\tau(N)
 \le \tfrac12 Nr^{j-1}+\tfrac12 N
 \le Nr^{j-1}.
$$

Here $\tau(N)\le2\sqrt N$ by pairing divisors, and $4\sqrt N\le N/2$ for $N\ge64$. The cyclotomic product identity gives exactly $Q_{Nr^j}$ at the end of the block. Induction over the blocks proves the lemma.

## Two fixed bases

Use the coprime odd numbers

$$
\begin{aligned}
 A&=3^3\cdot13\cdot19\cdot29\cdot31\cdot43\cdot53\cdot59\cdot67\cdot79
   =4266960671228463,\\
 B&=5\cdot7\cdot11\cdot17\cdot23\cdot37\cdot41\cdot47\cdot61\cdot71\cdot73
   =3393375887119295.
\end{aligned}
$$

Both have 2,048 divisors. Sorting by $(\varphi(d),d)$, the maximum of $w-S$ equals three for each base. To reproduce this, start with the pair $(1,1)$ and, for each prime power $p^e$ in its displayed factorization, replace each pair $(d,w)$ by $(dp^i,w\varphi(p^i))$ for $0\le i\le e$. Sort this list and accumulate the second component. This enumerates all divisors with their exact weights.

To check $Q_A$ and $Q_B$, begin with $2$ and successively multiply the factors on the right below. Their product is exactly the product of the $\Phi_{2d}(2)$ over the indicated starter divisors $d$.

| Base | Starter divisors | Multipliers in order |
| --- | --- | --- |
| $A$ | $1,3,9,13,27$ | $3,3,3,3,19,2731,87211$ |
| $B$ | $1,5,7,11,17$ | $3,11,43,683,43691$ |

Each factor is at most twice the preceding product including the initial $2$. For the remaining divisors in the same sorted order, initialize $L=\lfloor\log_2 M\rfloor$ with this starter product $M$. For each remaining weight $w$, test $w+2\le L+1$, then increase $L$ by $w-2$. By (1), inductively the current product is at least $2^L$, and the multiplication lemma applies at every stage. The minimum margins $L+1-(w+2)$ are 20 for $A$ and 13 for $B$. The accompanying program checks the prime factorizations of the base indices, the starter identities, all divisor weights, and all of these inequalities exactly.

## Growing compatible indices

For $C=A$ or $B$, call $N$ admissible over $C$ if it can be written

$$
 N=C\prod_{i=1}^k p_i^{e_i},\qquad
 6(p_i-1)\le C\prod_{j<i}p_j^{e_j},
$$

where the $p_i$ are distinct odd primes not dividing $C$ and the $e_i$ are positive. The empty product is permitted. The extension lemma gives practicality of $Q_N$ for every such $N$.

Two closure facts follow from the definition. First, increasing the exponent of any $p_i$ preserves admissibility, since every later upper bound increases. Second, if $T$ is odd and coprime to $C$, and $6(T-1)\le N$, then $NT$ is admissible whenever $N$ is. To see this, increase the exponents of the old primes from $T$ and append its previously absent primes in any order. Each new prime $p\mid T$ satisfies $6(p-1)\le N$.

Set $u=102, P=u+1=103, R=u-1=101$. Start with

$$
\begin{aligned}
 m&=A\cdot103\cdot10721230875682254913=4711948260850737087319607727600438057,\\
 n&=B\cdot101\cdot27496484108829275497=9423896521701474174639215455200876115.
\end{aligned}
$$

Here $n=2m+1$. The first residual factor is coprime to $A$ and divisible by 397. The second is coprime to $B$ and divisible by 163. Apply the second closure fact on the $A$ side successively with $103$, $397$, and the residual factor divided by $397$. On the $B$ side use $101$, $163$, and the second residual factor divided by $163$. All six absorption inequalities are checked by `check_seeds.py`. Thus $m$ is admissible over $A$ and $n$ over $B$.

Given such $m,n$ with $P\mid m, R\mid n$ and $n=2m+1$, put

$$
 m'=m(1+un),\qquad n'=n(1+2um).
$$

Then $n'=2m'+1$, $P\mid m'$ and $R\mid n'$. The two multipliers are odd. Modulo $A$, the first equals $1+u=P$, since $A\mid m$. Modulo $B$, the second equals $1-u=-R$, since $2m=n-1$. Thus they are coprime to the respective bases.

First increase the exponent of the old prime $P$ in $m$ and of the old prime $R$ in $n$. The remaining multipliers are the positive integers

$$
 T_m=\frac{1+un}{P}=\frac{2um}{P}+1,\qquad
 T_n=\frac{1+2um}{R}=\frac{un}{R}-1 .
$$

We have $6(T_m-1)\le mP$ because $P^2\ge12u$. Likewise $6(T_n-1)\le nR$ because $R^2\ge6u$. The second closure fact applied to the new indices $mP,nR$ now shows that $m',n'$ are admissible over the same bases. This proves by induction that the construction continues indefinitely. The positive integers $m$ strictly increase.

Finally put $q=2^{m+1}$. Powers of two are practical by binary expansion. The other two required numbers are $q+2=Q_m$ and $q^2+2=Q_{2m+1}=Q_n$, both practical by admissibility. Distinct $m$ give distinct $q$, proving infinitude.
