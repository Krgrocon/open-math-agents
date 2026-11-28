# Sun’s practical-plus-heptagonal conjecture through 40 trillion

Every integer \(10^{10}<n\le40{,}000{,}000{,}000{,}000\) has at least two distinct signed integers \(k\) for which \(n-G(k)\) is positive and practical, where \(G(k)=k(5k-3)/2\). Together with the earlier finite enumeration, every positive integer through this endpoint has a representation, and the 39 integers on Sun’s list are exactly those with one representation. The assertion for all positive integers is still open. [Sun’s original conjecture](https://oeis.org/A336431) · [Earlier signed ten-prime result and initial enumeration](https://github.com/Krgrocon/open-math-agents/blob/d3ca56a93cb57f2161e1137446ab4c28d4bce9a7/research/oeis-a336431-ten-prime-classes/README.md)

## Two roots give a complete list of candidates

The ten-prime result provides two distinct indices whenever \(40n+9\) is a square, including zero, modulo any of \(3,7,11,13,17,19,23,29,31,37\). Consider the remaining integers. Write \(R=\sqrt{2n/5}\). The 250 closed radial bands \([l,l+250]\) with \(l=62500,62750,\ldots,124750\) cover \([62500,125000]\). Their dilations by \(s=2^h\) for \(0\le h\le5\) cover \([62500,4000000]\) without a gap. In \(n\) this is \([9{,}765{,}625{,}000,40{,}000{,}000{,}000{,}000]\), overlapping the initial enumeration.

Use the practical moduli \(m=2^e5^f\) with \(5\le e\le18\), \(0\le f\le4\). They all divide \(M_0=2^{18}5^4\). Set \(M=sM_0\), \(T=s2^{19}\), and \(P=2M=625T\). Each of the roots 0 and 1 of \(F(X)=5X^2-3X-2n\) modulo 2 lifts uniquely modulo \(T\), since \(F'\) is odd. The root modulo 5 also lifts uniquely through \(5^4\) since \(F'\equiv-3\pmod 5\). The Chinese remainder theorem gives two roots \(z,y\) modulo \(P\), of opposite parity. They satisfy

\[
 z\equiv y\pmod {625},\qquad z+y\equiv3/5\pmod T,\qquad n\equiv G(z)\pmod M.
\]

Indeed, from \(F(y)-F(z)=(y-z)(5(y+z)-3)\), the first factor is odd. For each root \(z\), every \(k=z-2smj\), \(j\in\mathbb Z\), satisfies \(sm\mid n-G(k)\).

In a normalized band \([l,u]\), put \(B=l-1\). Set \(A_m=0\) if \(5u^2\le2m(\sigma(m)+1)\), and otherwise put \(A_m=1+\lceil\sqrt{u^2-2m(\sigma(m)+1)/5}\rceil\). If \(sA_m\le|k|\le sB\), then \(0<n-G(k)\le sm(\sigma(sm)+1)\). The upper bound on \(|k|\) ensures positivity by \(G(k)\le(5/2)(|k|+1)^2\), with strict inequality. For the other inequality use \(G(k)\ge(5/2)(|k|-1)^2\) for \(|k|\ge1\), and \(\sigma(sm)+1\ge s(\sigma(m)+1)\). The latter follows by doubling since \(\sigma(2m)+1-2(\sigma(m)+1)=\sigma(5^f)-1\ge0\). When \(A_m=0\), \(n\le s^2m(\sigma(m)+1)\) works directly. Since \(sm\) is practical, the positive complement is practical by the practical multiplier theorem. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

For each center \(2mj\) in the normalized coordinates \(z/s\), record the smallest applicable \(A_m\). Different centers give distinct indices \(k\), including when multiple moduli certify one center. Count their intervals \(A_m\le|z/s-2mj|\le B\) by sorting endpoints. Let \(H_0,H_1\) be closures of the unions of open intervals on which this count is at most zero or one, respectively. Closing the intervals conservatively retains any boundary point that might require examination. A point with count at most one cannot be isolated from both adjacent low-count intervals because all intervals being counted are closed. The endpoints 0 and \(P/s\) are included in the sweep.

If the two roots together provide fewer than two indices, one root must give zero and its partner at most one. Thus, after allowing both possible orders, \(z/s\in H_0\), \(y/s\in H_1\). Indices coming from the two roots have opposite parity. This proves **two** representations for every integer skipped by the ensuing enumeration.

The standard-library verifier intersects the pairs of closed phase intervals with each line \(z+y=c\), where \(c\equiv3/5\pmod T\). It then enumerates precisely the integers \(z\) on the intersection satisfying \(2z\equiv c\pmod{625}\). Each produces \(n\equiv G(z)\pmod M\), restricted to the inclusive integer bounds \(\lceil5(sl)^2/2\rceil\) and \(\lfloor5(su)^2/2\rfloor\). Removing the ten already proved prime classes leaves 12, 75, 136, 1,246, 2,075 and 19,530 distinct integers by octave. For all 23,074 candidates the data contain two distinct signed indices. For each index the verifier directly computes \(v=n-G(k)>0\) and checks that its maximal practical divisor of the form \(2^a5^b\) has \(v/(2^a5^b)\le\sigma(2^a5^b)+1\). Equality \(G(i)=G(j)\) implies \((i-j)(5(i+j)-3)=0\), so distinct signed indices give distinct representations.

## Reproducing the bounds

Run `python verify_residual_phase.py` with Python 3.11 or later to reproduce the 1,500 radial sweeps and check the witness table. This verifier uses only the standard library and integer arithmetic. `phase-independent.json` records its result. A second implementation merges the two root congruences in the opposite order and constructs the witnesses from scratch with NumPy.

```sh
python residual_phase.py --width 250 --out repeat.json --witnesses repeat.csv.gz
```

The earlier ten-prime proof, its verifier and the full initial enumeration are included in `PrimeBridge10/`. To replay the ten-prime step run `python PrimeBridge10/verify.py`. Its README gives the C11 instructions for the initial enumeration through \(10^{10}\). The optional C11 checks in `FiniteBridge/` independently handle 269,438,400 complement inputs through 752,073,813,481.
