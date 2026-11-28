# Repeated prime factors of the pentagonal and heptagonal discriminants

Let $R_5(n)$ count the **ordinary** pentagonal indices $k\geq0$ for which $n-P(k)$ is positive and practical, where $P(k)=k(3k-1)/2$. Let $R_7(n)$ count the **signed** indices $k\in\mathbb Z$ with the same property for $G(k)=k(5k-3)/2$. Set $D_5=24n+1$ and $D_7=40n+9$. [A373421, source entry](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A373/A373421.seq) · [Sun's Conjecture 1 in A336431](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A336/A336431.seq)

**Conclusion.** For each of the two sequences, every sufficiently large $n$ with a nonsquarefree discriminant has at least **two** distinct representations. More precisely, let $Q$ be the largest prime for which $Q^2\mid D_i$. For each fixed $0<\epsilon<1/4$,

$$R_i(n)\gg_\epsilon \min\{Q,n^{1/4-\epsilon}\}.$$

Thus all sufficiently large exceptions and all sufficiently large heptagonal singletons have squarefree discriminant. The cutoff in this inference may be ineffective. The status of squarefree discriminants still matters for the conjectured exact exceptional lists.

## Two roots, with an explicit local range

Take a prime $p$ with $p^2\mid D_i$. In the pentagonal case $p\geq5$. In the heptagonal case $p\geq3$ and $p\neq5$. Choose an integer $T\geq1$ with $5T\leq p$, also allowing $p=3$, $T=1$ in the heptagonal case. Put $C_5=6,\ C_7=4$. If $n\geq C_i T^2 p^4$, we construct at least $2T$ witnesses. For $T=1$ this retains the constant of the earlier ordinary pentagonal argument and supplies both index classes. [Previous one-index proof](ramified.md)

Choose the largest power of two $S$ with $C_i T^2p^2 S^2\leq n$. Then $p<2S$, $S\geq2$, and $n<4C_i T^2p^2 S^2$. The two polynomials $3k^2-k-2n$ and $5k^2-3k-2n$ both vanish at 0 and 1 modulo 2 and have odd derivative everywhere. Each therefore has two distinct roots modulo $2S$, one of each parity. For each root use CRT to impose $6k\equiv1\pmod p$ for $i=5$, or $10k\equiv3\pmod p$ for $i=7$. The resulting two classes modulo $2Sp$ make $S$ divide the corresponding remainder. Also $p^2$ divides the remainder because

$$24(n-P(k))=D_5-(6k-1)^2,\qquad 40(n-G(k))=D_7-(10k-3)^2,$$

and $p$ is coprime to the respective multiplier. Hence $M=Sp^2$ divides the remainder. This argument uses a root condition modulo $p$ to obtain divisibility modulo $p^2$.

Each class has exactly $T$ representatives in the half-open interval $[0,2SpT)$ for $P$, or $[-SpT,SpT)$ for $G$. In the first interval $P(k)<6(SpT)^2\leq n$. In the second, $G(k)\leq(5(SpT)^2+3SpT)/2<4(SpT)^2\leq n$. Values at distinct indices are different in either model, since equality would force $3(k+\ell)=1$ or $5(k+\ell)=3$. Thus the $2T$ remainders are distinct, positive multiples of $M$.

The power of two $S$ is practical and $p<2S=\sigma(S)+1$. Adjoining $p$ twice by the practical-multiplier theorem gives practical $M$. We have $\sigma(M)=(2S-1)(p^2+p+1)$. If $5T\leq p$, then $\sigma(M)\geq25T^2S$, whereas the quotient of any of the remainders by $M$ is at most $n/M<4C_iT^2 S\leq24T^2 S$. At $p=3,T=1,i=7$ use $\sigma(M)=13(2S-1)\geq16S$. In each case a final application of the same theorem proves practicality. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

## Uniformity of the analytic alternative

Write $D_i=du^2$ with $d$ squarefree. The previously derived multiplicity bound says that for any fixed $a<1$ and $\epsilon>0$, $R_i(n)\gg_{a,\epsilon}n^{1/4-\epsilon}$ whenever $d\leq n^a$ and $n$ is sufficiently large. Its quantifiers are uniform in $d$ and $u$. [Power-range multiplicity calculation](../../A336431/C1-multiplicity.md) · [Detailed composite-modulus count](composite-moduli.md)

To check this uniformity at $a=3/4$, the admissible interval for the auxiliary modulus has endpoints $Y\asymp n^{1/4}$ and fixed endpoint ratio greater than 1 in both constructions. For $n^{1/100}\leq d\leq n^{3/4}$ and all sufficiently large $n$, uniformly $d^{1/4+1/24}\leq Y\leq d^{26}$. The first inequality has slack since $1/3>1/4+1/24$. Burgess applied to the primitive quadratic character of squarefree conductor $d$, optionally in a fixed class modulo 10 or 24, supplies a fixed power saving for the root-count sum. The hyperbola estimate and square-divisor convolution in the cited calculation give error $O(Yd^{-\lambda})$ for some fixed $\lambda>0$. The difference of the main terms is a positive constant times $YL(1,\chi_d)$. Siegel's bound with any fixed $0<\nu<\lambda$ dominates the error. For $1<d<n^{1/100}$ the periodic character bound gives $O(\sqrt{dY}\log^2(2dY))$, again smaller than the main term for a sufficiently small fixed $\nu$. For $d=1$ every permitted modulus has a root. The number of roots per modulus and the number of moduli charged to a fixed index each cost at most $n^{o(1)}$ by the divisor bound. This establishes the required pointwise uniformity and explains the possible ineffectivity. [Burgess](https://doi.org/10.1112/plms/s3-13.1.524) · [Siegel](https://doi.org/10.4064/aa-1-1-83-86)

Apply the local result with $p=Q$ and $T=\max(1,\lfloor Q/5\rfloor)$ if $n\geq6Q^6$. Then $R_i(n)\geq2T\gg Q$. Otherwise $u\geq Q$ and $Q^2>(n/6)^{1/3}$, giving

$$d\leq\frac{40n+9}{Q^2}\leq49\sqrt[3]{6}\,n^{2/3}\leq n^{3/4}$$

for all sufficiently large $n$, with the last threshold independent of $Q$. The analytic estimate with the single fixed exponent $a=3/4$ applies. For instance $\epsilon=1/8$ gives at least two representations eventually in this branch. These alternatives prove both claims.

## Reproducible numerical check

Run the accompanying standard-library checker with assertions enabled.

    python check_repeated_prime.py

It constructs both CRT classes around dyadic threshold transitions, evaluates each polygonal number at its actual signed or nonnegative integer index, and independently tests each remainder by the ordered-prime-factor criterion for practicality. For primes through 43 it checks 1,213 sampled conditions and 7,558 witnesses. Their canonical SHA-256 is 0aa4b75879394b5bf0a2a9024cbb556f1e4ea6c3fc7e94339c222738d927a61f. The analytic estimates are mathematical inputs to the proof. The sampled computations audit the elementary construction.
