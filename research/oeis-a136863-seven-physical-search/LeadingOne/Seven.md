# The seven-nonzero-digit case of A136863

Let \(D=\{0,1,4,7\}\). If a positive integer \(N\) and its square both use only digits in \(D\), and \(N\) has at most seven nonzero digits, then

\[
N=10^j\quad\text{or}\quad N=1071\cdot10^j \qquad(j\ge0).
\]

Both families occur, since \(1071^2=1147041\). This settles the new seven-digit case for arbitrary spacing. The unrestricted conjecture proposed by Robert Israel also asks about roots with eight or more nonzero digits. [OEIS A136863](https://oeis.org/A136863)

## Two previously established reductions

Strip the trailing zeros of \(N\). The units digit must be 1, since 4 and 7 square to 6 and 9 modulo 10. At the next occupied decimal exponent \(a\) the square digit is \(2d\bmod10\); hence that root digit is 7. The previously checked six-digit classification leaves us with exactly seven occupied positions

\[
0=e_0<a=e_1<e_2<e_3<e_4<e_5=y<e_6=f .
\]

The leading-digit proof shows that the two leading digits after dropping the intervening zeros are 1 and 7, with \(f-y\ge37\). [Six-digit classification](https://github.com/Krgrocon/open-math-agents/blob/c474aeb64f282135414310d3c28f9bfc9040f6d8/research/oeis-a136863-sparse-squares/Proof.md) · [Leading-digit proof](https://github.com/Krgrocon/open-math-agents/blob/4f80ef28fe596eedb1f6358374224ecbb45fe20b/research/oeis-a136863-leading-digits/Result.md)

The independent small-representative theorem from the six-digit work applies to any support size \(d+1\). If the seven-digit class were nonempty, it would contain a root with the same seven digit values whose largest exponent is at most \(d(h+1)2^{d-1}\), where \(h\) is the number of decimal digits of \((1+7d)^2\). Here \(d=6\), \(h=4\), giving **960**. Each representative is itself a genuine admissible root, so the already proved \(37\)-position leading gap applies to that representative as well. [Small-representative theorem and proof](https://github.com/Krgrocon/open-math-agents/blob/c474aeb64f282135414310d3c28f9bfc9040f6d8/research/oeis-a136863-sparse-squares/IndependentCells/Proof.md)

## A forced lower digit when \(a\ge2\)

Put \(Q=(N-1)/10^a\). Before position \(2a\), the digits of \(N^2=1+2(N-1)+10^{2a}Q^2\) coincide with those of \(1+2(N-1)\). Ordinary doubling gives a forbidden digit for 1 or 4 under either incoming carry. Two adjacent 7s give a forbidden 5. Therefore all nonzero digits from positions \(a\) through \(2a-1\) are isolated 7s. In particular \(Q\equiv7\bmod100\).

At position \(2a\), the contribution \(Q^2\) ends in 9. If \(w\) is the root digit at \(2a\) and \(c\in\{0,1\}\) is the carry from doubling the previous root digit, the square digit is \(9+2w+c\bmod10\). If \(c=0\), \(w\) must be 1 or 4. If \(c=1\), position \(2a-1\) has digit 7. Consequently the root contains a 7 at \(2a-1\) or a 1 or 4 at \(2a\).

At least one such digit is among \(e_2,e_3,e_4\). Otherwise the 7 at \(2a-1\), if present, would have to be at \(y\). The next two digits of the root are then zero by the \(37\)-position leading gap. The two-digit slice of the square starting at \(2a\) is \(49+1=50\pmod {100}\), with the 1 supplied by the doubling carry. If the forced digit is instead the final 1 at \(f=2a\), the previous position is zero by the same gap and the two-digit slice is \(49+2=51\pmod {100}\). Both slices contain a forbidden 5. These computations use \(Q^2\equiv49\bmod100\).

## The short exceptional suffix \(a=1\)

A direct lower-end search starts at \(71\). If the current partial root is \(p\) and \(j\) is the first forbidden digit position of \(p^2\), the next nonzero position is at most \(j\). Once seven digits have been used, test the entire square.

One intermediate root, 1071, has a completely admissible square. Write its possible extension as \(1071+10^k z\), where \(z\) ends in a nonzero digit and has at most four nonzero digits. For \(k\ge9\), its square has the same digits in positions \(k,\ldots,2k-1\) as the first \(k\) digits of \(2142z\). This follows by expansion and \(1071^2<10^k\). A 39-node exact tree for \(2142z\) uses the same first-forbidden-position rule, since any higher added root digit changes the product only in its position and above. All unsuccessful nodes have first forbidden position at most 8. Its only entirely admissible product comes from \(z=47017\), with four nonzero digits. The original root would start with 47; its square starts with 22. Thus only \(k\le8\) needs to be explored. The subsequent 72-node search finds 1071 alone. [Exact suffix checker](tangent.py)

## Exhaustive physical positions

The reference program [scan.c](scan.c) uses ordinary schoolbook decimal arithmetic. For each \(a\ge2\) it starts with \(1+7\cdot10^a\). It selects the next nonzero digit in increasing position, stopping at the first already-forbidden digit of the partial square. At every step it adds all new cross terms and the square of the new digit. The test at the new root position is exact because all later contributions lie above it. The two final root digits are fixed to 7 and 1, separated by at least 37 positions. For \(e_6\le960\) these constraints and the lower forced digit imply \(2a-1\le922\); the scan through \(a=480\) includes every case. It reports no seven-digit root. The optional fourth argument `loose` also searches for the lower forced digit in either of the two highest positions.

Both C programs use the same published leading-gap and representative theorems. They implement different complete finite searches. The second program [seven.c](seven.c) uses two independently derived restrictions on the highest exponents. At position \(f\) the last cross term with the units digit contributes 2. If none of the lower square terms has exponent in \([f-2,f]\), all terms below \(f\) contribute less than \(10^f\): at each exponent their total raw coefficient is at most \(343\), and \(343\cdot10^{f-2}/9<10^f\). There must therefore be \(i,j\in\{1,\ldots,5\}\) and \(0\le\beta\le2\) with \(f=e_i+e_j+\beta\). A term indexed by 0 cannot suffice since \(f-y\ge37\).

Set \(A=N-10^f\). The top five digits of \(A\) consist of isolated 7s and zeros. Indeed for an exponent \(j\ge y-4\), the carry to position \(f+j\) from lower terms in \(2A\,10^f+A^2\) is at most 1. The fractional lower root portion gives at most \(14/9\) after doubling, while \(A^2/10^{f+j}\le(70/9)^2\,10^{4-(f-y)}<1/10\). This proves the ordinary doubling restrictions there. Hence

\[
7 \le A/10^y
\le 7+7/100+7/10000+7/90000 < 7.0708 .
\]

This puts \(A^2/10^{2y}\) between 49 and \(49.996213\). If no cross term \(2d_t10^{f+e_t}\) has exponent in \([2y-3,2y]\), contributions below the displayed position sum to at most \((140/9)10^{-4}<0.001556\) in those units. Contributions at larger positions leave its units digit unchanged. The resulting 9 would be forbidden. Thus \(f=2y-e_t-\gamma\) for \(0\le t\le4\) and \(0\le\gamma\le3\). The value \(f=2y\) is impossible: \(A\equiv1\bmod100\) gives the same forbidden two-digit slice \(49+2=51\bmod100\). Combining the two equations gives a finite list of \((y,f)\) for each five-digit prefix. Checking their actual decimal squares through exponent 960 took 105,390,537 distinct candidate pairs, including 606,909 complete final-square checks. It found zero solutions. [Optimized complete transcript](seven-960.json)

Exact replay with a C11 compiler and Python 3:

~~~sh
python tangent.py
cc -std=c11 -O3 scan.c -o scan
./scan 960 2 480
cc -std=c11 -O3 seven.c -o seven
./seven 960 2 480
~~~

An additional argument bounds the largest exponent of every hypothetical seven-digit root by 384, using integer grades of additive collisions. The two complete computations above use the earlier bound 960 and are independent of that strengthening. [Grading argument](Proof.md)
