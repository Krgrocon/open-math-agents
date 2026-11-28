# Decimal squares over \(\{0,1,4,7\}\) with at most six nonzero root digits

**Theorem.** Suppose that a positive integer \(N\) and its square have all decimal digits in \(\{0,1,4,7\}\). If \(N\) has at most six nonzero digits, then \(N=10^j\) or \(N=1071\cdot10^j\) for some \(j\ge0\). Both families occur, since \(1071^2=1147041\). The bound on the number of nonzero digits concerns the root only. The unrestricted question is [OEIS A136863](https://oeis.org/A136863).

The earlier project proof by physbuzz established this classification through three nonzero digits. The cases with four, five and six nonzero digits here allow arbitrarily many intervening zeros. Cases with at least seven nonzero digits remain open. [Earlier proof, PR #9950](https://github.com/lefttosolve2/open-math-agents/pull/9950)

## A small representative for each pattern of carries

Remove all trailing zeros. A nonzero units digit of the root must be 1, since 4 and 7 square to 6 and 9 modulo 10. Write the primitive root as

\[
N=\sum_{i=0}^{d}u_i10^{x_i},\qquad
0=x_0<x_1<\cdots<x_d,\qquad
u_0=1,\quad u_i\in\{1,4,7\}.
\]

Let \(h\) be the number of decimal digits of \((1+7d)^2\). We show that any such root with an admissible square has a representative with the same digit vector, the same carry pattern specified below, and

\[
 x_d\ \le\ d(h+1)2^{d-1} \qquad(d\ge1).
\]

To define its pattern, sort all forms \(x_i+x_j\), \(0\le i\le j\le d\), in increasing order at the given point, breaking ties by the pair of indices. For each difference between successive forms, retain its exact value if it is less than \(h\), and otherwise record that it is at least \(h\). Retain also \(x_{i+1}-x_i\ge1\). The records specify a nonempty rational polyhedron \(P\subseteq\mathbb R^d\), with \(x_0=0\) throughout.

Split the ordered forms at each recorded gap of at least \(h\). Within a resulting block every difference is fixed. The block's contribution to the square at another integral point of \(P\) is consequently the same string of decimal digits translated to its new location. To check that the translations cannot interact, take any block whose largest exponent is \(e\). The sum of all its coefficients is at most \((\sum_i u_i)^2\le(1+7d)^2<10^h\), so its contribution is strictly less than \(10^{e+h}\). The next block begins at exponent at least \(e+h\). This also holds for the sum of all preceding blocks, by the same global coefficient bound. Thus the translated strings are disjoint and the spaces between them contain zeros. Admissibility of the square is constant on the integral points of \(P\).

Here is the size estimate. Set \(e_0=0\), and let \(e_1,\ldots,e_d\) be the standard unit row vectors. Each inequality row, up to sign, is either \(e_i-e_j\) or a sum of two such rows. Every square minor of a matrix with rows of the first type is \(0,1\), or \(-1\). Indeed, if a restricted row contains at most one nonzero entry, expand along it and apply induction. Otherwise every row sums to zero. By multilinearity of the determinant, any \(r\)-row square minor of the full inequality matrix has absolute value at most \(2^r\).

The ordering inequalities make \(P\) pointed. At each vertex choose \(d\) independent active rows. Their right sides have magnitude at most \(h\), and their nonzero integer determinant has magnitude at least 1. Cramer's rule and expansion along the inserted column bound each vertex coordinate in absolute value by \(dh2^{d-1}\). For each extreme ray of the recession cone, choose \(d-1\) independent active rows of that cone. Their signed minors give an integral generating direction whose coordinates have magnitude at most \(2^{d-1}\). Choose its orientation and divide out any common divisor. The active-row assertions also apply when \(P\) or its recession cone is lower dimensional, with affine equalities represented by two inequalities.

The representation theorem for pointed polyhedra writes an integral \(x\in P\) as \(v+\sum_i\lambda_i r_i\), where \(v\) is a convex combination of vertices, the \(r_i\) are primitive integral extreme-ray directions and \(\lambda_i\ge0\). Conic Carathéodory permits at most \(d\) rays. Subtract \(\sum_i\lfloor\lambda_i\rfloor r_i\). The remainder lies in \(P\), is integral, and has each coordinate at most \(dh2^{d-1}+d2^{d-1}\). This proves the bound. The case \(d=0\) already gives \(N=1\). For background on the standard polyhedral results, see [Michel Goemans's MIT notes on linear programming and polyhedral combinatorics](https://math.mit.edu/~goemans/18433S13/polyhedral.pdf).

## Exhaustion at the proved bounds

For roots with three, four, five and six nonzero digits the exponent ceilings are respectively \(16,48,128,400\). The six-digit bound alone also contains every smaller necessary case. The finite search builds the root from right to left. Suppose a current root \(m\) ends in 1, its largest exponent is \(e_0\), and the first forbidden digit in \(m^2\) is at exponent \(b\). If the next nonzero digit is \(u\) at \(e>e_0\), then \(e\le b\) is necessary because the new square agrees with \(m^2\) below \(e\). When the square is already admissible there is no additional restriction on \(e\). The new digit at \(e\) equals the old digit there plus \(2u\), modulo 10. Every further extension preserves it.

At the final depth the C verifier uses one more necessary condition. If the leading two decimal digits of the root represent \(D\) and its largest exponent is \(e\ge1\), then

\[
 D^2\le \left\lfloor N^2/10^{2e-2}\right\rfloor < (D+1)^2 .
\]

At least one integer in this short range must have only permitted digits. All remaining branches use exact base-10 addition of \(2mu10^e+u^2 10^{2e}\). The C verifier retains everything in fixed arrays of 808 bytes per depth and checks counter overflow. The six-digit run visited the following numbers of prefixes at depths 1 through 6. The last depth includes the leading-digit test.

| 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|
| 1 | 400 | 39,802 | 2,588,585 | 124,351,725 | 62,135,069 |

The only primitive roots output were \(1\) and \(1071\). Finally, the representative theorem preserves the entire recorded pattern. For \(1071\) the ordered labelled forms have values \(0,1,2,3,4,6\), all successive differences less than \(h=3\). The forms labelled \(x_0+x_1\) and \(x_0+x_2\) are fixed at 1 and 3 since the first form is anchored at 0. Thus its cell has just this root. The one-digit root is likewise fixed. Restoring trailing zeros proves the theorem.

## Replay

Run the following in this directory with a C11 compiler and Python 3. The first command pair checks the full six-digit result. The Python checker independently computes whole squares with ordinary arbitrary-precision integers, omits the leading-digit test, and by default checks through five nonzero digits. Its independent blind enumeration through exponent 8 also checks the prefix search on a small range.

~~~sh
cc -std=c11 -O3 finite.c -o finite
./finite 6 400
python verify.py
~~~

The command **python replay_native.py** builds the C program in a temporary directory and checks every output against the saved transcripts. Use **--cc clang** to select Clang or **--binary ./finite** to supply an existing build.

The four JSON Lines files store the complete C outputs. The file [receipt.json](receipt.json) gives the exact C source digest and the results of a second build and replay. Passing the optional flag **--six** to the Python checker repeats the complete six-digit computation with ordinary integer squares and no final-prefix shortcut. Its work substantially exceeds the default Python run.
