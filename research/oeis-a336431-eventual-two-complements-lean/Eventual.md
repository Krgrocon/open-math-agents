# A finite octave gives two representations for every sufficiently large integer

Let $G(x)=x(5x-3)/2$ for integers $x$. The earlier six-module proof gives two distinct practical remainders $n-G(x)$ whenever $1.002M\le\sqrt{2n/5}\le1.003M$ for a modulus $M=2^A5^B$ with $A\ge10$ and $B\ge4$. A geometric progression of such moduli supplies this interval for every sufficiently large real radius. [Signed six-module proof](https://github.com/Krgrocon/open-math-agents/tree/7e122e1c35e594fae725494890d1758bc674e034/research/oeis-a336431-heptagonal-annulus-lean)

Define $g=2^{1493}/5^{643}$. Exact integer comparisons give

$$
8193\cdot5^{643}\le8192\cdot2^{1493},\qquad
1002\cdot2^{1493}\le1003\cdot5^{643}.
$$

Thus $1+1/8192\le g\le1003/1002$. Bernoulli's inequality gives $g^{8192}\ge2$. Start at $C=2^{10}5^{4+643\cdot8192}$. For any nonnegative integer $t$, all $8193$ moduli

$$
M_{t,j}=C\,2^tg^j=2^{10+t+1493j}5^{4+643(8192-j)},\qquad 0\le j\le8192,
$$

have the required exponents. Consecutive radius intervals overlap since $1002 M_{t,j+1}\le1003 M_{t,j}$. The final modulus is at least $2^{t+1}C$, the first modulus for the next value of $t$. Therefore every real radius $R\ge1.002 C$ has a suitable modulus. Both integer comparisons take fewer than 1510 bits on each side and require no list of the $8193$ moduli. [Exact arithmetic replay](check_step.py)

For a uniform explicit bound, take $n\ge\tfrac52(1.002 C)^2$. Then $R=\sqrt{2n/5}\ge1.002C$. The annulus proof supplies different indices $x,y$ and different positive practical numbers $u,v$ such that $n=u+G(x)=v+G(y)$. The earlier independent interval certificate yields the much smaller sufficient bound $32327190965547157608185630556160000000000000$. The exact exception list in Sun’s conjecture still requires a finite bridge above $10^{10}$. [Effective interval certificate](https://github.com/Krgrocon/open-math-agents/blob/a854134d999ea49c26c78c5f42876e9da6d3dfbe/research/oeis-a336431-heptagonal-multiplicity/EffectiveCutoff.md) · [Original conjecture](https://oeis.org/A336431)
