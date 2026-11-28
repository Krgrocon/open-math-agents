# Six nonzero decimal digits in Israel's restricted-square conjecture

Let \(D=\{0,1,4,7\}\). If the positive integer \(n\) ends in a nonzero digit, has at most six nonzero decimal digits, and both \(n\) and \(n^2\) use only digits in \(D\), then \(n=1\) or \(1071\). Indeed \(1071^2=1147041\). The gaps between nonzero digits are unrestricted. Allowing trailing zeros gives precisely \(10^j\) and \(1071\cdot10^j\), \(j\ge0\), in the positive at-most-six class.

Robert Israel proposed the full classification in 2025 and reported a check through \(10^{30}\). The earlier project reduction by @physbuzz classifies the case of at most three nonzero digits and reports a numerical check below \(10^{46}\). The present result excludes any new primitive root with four, five or six nonzero digits irrespective of magnitude. Seven or more nonzero digits remain open. [OEIS A136863](https://oeis.org/A136863) · [Earlier sparse result](https://github.com/lefttosolve2/open-math-agents/pull/9950) · [Carry-case reduction](https://github.com/lefttosolve2/open-math-agents/pull/30298)

## Decimal preliminaries

Write \(n=\sum_{i=0}^{s-1}d_i10^{e_i}\) in increasing exponent order, \(e_0=0\). The units digit is 1 since the squares of 4 and 7 end in 6 and 9. For \(s\ge2\) the square at \(e_1\) has digit \(2d_1\bmod10\), forcing \(d_1=7\). The top digit cannot be 7. In units making the leading two-digit prefix range from 70 to 77 inclusive, the square lies in \([4900,6084)\); every integer part contains a forbidden digit. If the top digit is 4, the second decimal position from the left must be 1. Prefixes 40, 44 and 47 yield square integer parts in \([1600,1681)\), \([1936,2025)\), \([2209,2304)\), respectively. Thus in the leading-4 case the preceding nonzero digit is 1 and its exponent is exactly one less.

## An exhaustive descent with no bound on the exponents

For a fixed digit pattern consider the \(s(s+1)/2\) terms in its square. Their exponents are \(t_{ij}=e_i+e_j\), with weights \(c_{ii}=d_i^2\) and \(c_{ij}=2d_id_j\) for \(i\ne j\). Initially all \(e_i\), except \(e_0\), are independent integer coordinates. Each subsequent node restricts them to an affine subspace over the rationals. At every node the original exponents still must be strictly increasing integers.

Group the terms by the linear part of their affine exponent forms. Within a group the exponent differences are constant. A nonintegral difference precludes an integral exponent vector. Otherwise take \(E\) to be the least exponent of the group and compute its integer block \(V=\sum c_{ij}10^{t_{ij}-E}\). If digit \(j\) of \(V\), counted from the units place, is forbidden, that digit must be altered by the other groups. Let \(C\) be the sum of their weights. If \(C=0\), the branch is impossible. Otherwise put \(L=1+\lfloor\log_{10}C\rfloor\). At least one exponent \(t\) outside this group must satisfy

\[
                        1-L\le t-E\le j .
\]

Indeed, if all outside exponents lie below this interval or above it, the total of the lower terms is at most \(C10^{E-L}<10^E\), while all the upper terms are divisible by \(10^{E+j+1}\). Neither changes digit \(E+j\) of \(10^E V\). Therefore we may branch on the displayed finite list of equalities \(t-E=\delta\). Every equality has nonzero linear part, so it lowers dimension. When several groups contain forbidden digits it suffices to branch on one such group. When none does, the program conservatively records the entire node for direct examination.

The implementation substitutes equalities in rational arithmetic, retaining untouched original exponents as the free coordinates. It discards a branch if a fixed congruence violates divisibility by a coefficient gcd. It also tests the exponent-order inequalities by Fourier–Motzkin elimination. A row \(a\cdot x+b\ge0\) with \(g=\gcd(a_i)>0\) may be divided by \(g\), rounding \(b/g\) down, because the free variables are integers. Positive combinations preserve every feasible point. Thus an infeasibility decision cannot discard an integer solution. A positive feasibility result simply continues the descent. All arithmetic uses Python integers.

| Nonzero digits | Candidate digit patterns after the two low digits | Affine nodes visited | Surviving exponent vectors |
|---:|---:|---:|---|
| 2 | 1 | 0 | none |
| 3 | 3 | 20 | \((0,1,3)\), digits \((1,7,1)\) |
| 4 | 9 | 1,012 | none |
| 5 | 27 | 54,056 | none |
| 6 | 81 | 5,050,954 | none |

The one-digit case is immediate from the units digit. To reproduce the entire table, run the following with Python 3.11 or later.

~~~sh
python sparse.py 2 3 4 5 6
~~~

## Independent verification

A separate proof bounds the largest exponent of one representative of each possible square-digit pattern. For six nonzero digits the bound is 400. A C11 search squares decimal prefixes by schoolbook arithmetic and finds the same two roots. Every exponent vector in the cell of \(1071\) has exactly its exponents. The mathematical bound, pruning rules, source and exact outputs are included in [the independent proof](IndependentCells/Proof.md). The two computations use different coverage arguments for arbitrarily large gaps.
