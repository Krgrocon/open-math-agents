# All seven-digit candidates have bounded length

Let \(D=\{0,1,4,7\}\). Suppose that a positive integer \(N\) and its square have only digits from \(D\). Remove any trailing zeros. If exactly seven digits of \(N\) are nonzero, then its largest decimal exponent is at most **384**. This bound applies to every individual primitive root. The existence of such a root requires a further finite check. The argument uses the earlier [classification through six nonzero digits](../Proof.md).

## A grading obstruction

Write \(N=\sum_{i=0}^6 d_i10^{e_i}\) with \(0=e_0<\cdots<e_6\). Form one row \(v_{ij}\) for each square term, so \(v_{ij}\cdot e=e_i+e_j\), dropping the column for \(e_0=0\). Build a matrix from the differences \(v_{ij}-v_{kl}\) whenever their observed exponents differ by at most two.

This matrix has rank six. Otherwise its rational kernel contains a nonzero integral grading \(h=(h_1,\ldots,h_6)\), with \(h_0=0\). Add a constant to all seven grades so the minimum is zero. Assign the seven root terms to their grades and write \(A_u=\sum_{h_i=u} d_i10^{e_i}\). Each occupied grade then has an allowed positive block \(A_u\). All the coefficients of \((\sum_u A_u T^u)^2\) have allowed decimal digits as well. To see this, order the actual square terms by decimal exponent and cut between consecutive exponents at every gap of at least three. Each resulting component has a single grade. At any one decimal exponent the sum of the raw coefficients is at most \(7\cdot49=343\), counting the square as ordered pairs. Terms through exponent \(j\) therefore sum to less than \(343\cdot10^{j+1}/9<10^{j+3}\). Components occupy disjoint decimal positions. Each coefficient belonging to one grade is a union of whole components of \(N^2\), with zeros elsewhere.

There are \(2\le m\le 7\) occupied grades. Their smallest and largest \(A_u\) have allowed squares since both extreme square coefficients are isolated. Each extreme block uses at most six nonzero digits. Consequently after removing its trailing zeros it is either 1 or 1071. Both have units digit 1.

## Enumerating the possible grades and units

Order the occupied grades \(0=x_0<x_1<\cdots<x_{m-1}\) after translation. Write \(u_i\in\{1,4,7\}\) for the last nonzero decimal digit of block \(i\), with both endpoints forced to 1. For each pair \(i\le j\), its weight modulo 10 is the residue of \(c_{ij}=u_i u_j(1+[i\ne j])\). A term with forbidden residue cannot have a unique grade \(x_i+x_j\). Branch on which other pair shares its grade. Two distinct pairs can share a sum only when their sorted indices are strictly nested. Each new equation lowers dimension. The program [slopes.py](slopes.py) does this using exact rational substitution and the integer feasibility filter in [sparse.py](../sparse.py). Strict order can be tested on integer variables because the actual grades are integers.

For each resulting flat, group equal pair grades. Any distinct formal grade forms can become equal only on a proper hyperplane. All terminal flats have dimension one, except two of dimension two for \(m=6\). The checker explicitly includes all feasible one-dimensional specializations of those two as well as their generic cases.

Within a fixed grade let \(v_i\) denote the decimal valuation of the associated block \(A_{x_i}\). Choose the nonempty set of pair terms whose \(v_i+v_j\) are minimal in that grade. The sum of their weights modulo 10 must be in \(D\), allowing zero for a carry. For a fixed choice, the equalities among these minima and strict inequalities separating the other terms are linear in the valuations. The checker [units.py](units.py) tests all choices simultaneously. It permits arbitrary integral valuations and therefore retains all actual possibilities. The exact feasibility filter uses only implications from integer linear inequalities, as documented in the earlier six-digit proof.

| Occupied grades | Grade/unit cases excluded by the minimum test | Cases retained |
|---:|---:|---:|
| 2 | No grade profile survives the first test | 0 |
| 3 | 0 | 1 |
| 4 | 1 | 0 |
| 5 | 4 | 1 |
| 6 | 32 | 0 |
| 7 | 161 | 1 |

In each of the three retained cases the grades form an arithmetic progression, and the units alternate \(1,7,1,\ldots,7,1\).

* **Three blocks.** The preceding [three-block obstruction](../Independent/Analysis.md) treats arbitrary middle blocks when the two stripped endpoints are 1 or 1071. The low digit of the middle-square column forces the square term and the twice-endpoint term to have the same valuation. If both endpoints are 1, the stripped middle \(b\) must satisfy \(b\equiv7\bmod100\) and \(b^2+2\equiv51\bmod100\). Mixed endpoints give \(2142b\equiv94\bmod100\). With both endpoints 1071, \(2142b\) forces \(b\equiv17\) or \(47\bmod100\). The latter gives \(b^2+2(1071)^2\equiv91\bmod100\). In the former case \(2142b\) forces \(b\equiv17\bmod1000\), giving \(b^2+2(1071)^2\equiv371\bmod1000\).
* **Seven blocks.** Every block is a single digit. At grade two the two terms are shifts of \(49\) and 2. Unequal valuations give a forbidden last digit 9 or 2. Equal valuations give the forbidden block 51.
* **Five blocks.** If an endpoint is 1071, its two extra nonzero digits leave four singleton blocks. Starting from the opposite endpoint, the same grade-two calculation gives 51. Otherwise both stripped endpoints are 1. Call the stripped interior blocks \(B,C,F\), with respective last digits \(7,1,7\). Both \(2B\) and \(2F\) have allowed digits. In the ordinary doubling of a number with digits from \(D\), a 1 or 4 gives a forbidden digit for either incoming carry, and adjacent 7s give a forbidden digit 5. Thus \(B\equiv F\equiv7\bmod100\). The columns two positions in from either end force \(2v_1=v_0+v_2\) and \(2v_3=v_2+v_4\). The first of those columns has stripped value \(B^2+2C\). Writing \(C\equiv10w+1\bmod100\) with \(w\in D\), its tens digit is \(5+2w\bmod10\), forcing \(w=1\). Hence \(C\equiv11\bmod100\). Subtract an affine function of the grade index from all valuations; this merely translates each coefficient's decimal positions. The valuations now read \((0,0,0,v,2v)\). If \(v<0\), grade four has the unique lowest term \(2\) from the two endpoints, impossible. At grade three the value up to a common shift is \(2BC+2F10^v\). For \(v=0\) its last digit is 8. For \(v=1\) its tens digit is 9. For \(v\ge2\) its tens digit is 5. Every case is excluded.

This proves the rank assertion. Choose six independent near-collision rows. Their right-hand sides have magnitude at most two. Every \(5\times5\) coefficient minor has magnitude at most \(2^5\). Indeed each row is the sum of two signed differences of standard coordinate rows (allowing the zero coordinate for \(e_0\)). A matrix of single differences is totally unimodular: expand along a row with at most one nonzero restricted entry, or use zero row sums when there is none. Multilinearity gives the stated bound. Expand the numerator determinant in Cramer's rule along its replaced column, and use the fact that the nonzero determinant in the denominator is an integer. Each actual \(e_i\) is bounded by \(6\cdot2\cdot2^5=384\).

To reproduce the two short tables, run the following from this directory with Python 3.

~~~sh
python slopes.py
python units.py
~~~
