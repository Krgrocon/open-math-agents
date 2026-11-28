# Restricted decimal squares with at most seven nonzero root digits

Let $D=\{0,1,4,7\}$. If a positive integer $N$ has at most seven nonzero digits, and all digits of both $N$ and $N^2$ belong to $D$, then $N=10^j$ or $N=1071\cdot10^j$ for an integer $j\ge0$. Both families work, since $1071^2=1147041$. There is no restriction on the number of intervening or trailing zeros. The classification for eight or more nonzero digits remains open. [OEIS A136863](https://oeis.org/A136863)

## Reducing the digits and the exponents

Strip trailing zeros. The units digit is 1 because the other nonzero options have squares ending in 6 or 9. If the next nonzero digit is $d$ at position $a$, the digit of the square at $a$ is $2d\bmod 10$, forcing $d=7$. The [six-digit theorem](https://github.com/Krgrocon/open-math-agents/blob/c474aeb64f282135414310d3c28f9bfc9040f6d8/research/oeis-a136863-sparse-squares/Proof.md) handles smaller supports. For exactly seven, the [prefix and perturbation argument](Leading.md) in this archive shows that the highest digit is 1 and the next nonzero digit is 7, at least 37 positions below it. Consequently only 27 digit vectors in increasing position order remain, of the form $(1,7,d_2,d_3,d_4,7,1)$ with $d_2,d_3,d_4\in\{1,4,7\}$.

Write $0=x_0<x_1<\cdots<x_6$ for the positions. A solution with a given digit vector would have a representative with $x_6\le960$. Here is the finite reduction. Sort the 28 linear forms $x_i+x_j$ for $0\le i\le j\le6$ at the proposed solution. For gaps between successive forms retain their exact value when below 4, and otherwise require the gap to be at least 4. These constraints and the strict integer ordering of the $x_i$ define a rational polyhedron. Within each block between large gaps the coefficients and their relative positions stay fixed. Contributions up to exponent $e$ have total size at most $1849\cdot10^e<10^{e+4}$ since $(1+6\cdot7)^2=1849$. Thus blocks cannot carry into one another, and admissibility of the square is constant at the integer points of the polyhedron.

Each inequality row is a difference of two coordinate vectors, or a sum of two such differences, allowing the zero vector as a coordinate vector. Every square minor of a matrix of differences has absolute value at most 1. Expand along any row with at most one nonzero entry. If no such row exists, all rows sum to zero and the determinant vanishes. By multilinearity, each $r$-row square minor of the constraint matrix has absolute value at most $2^r$. All right-hand sides have magnitude at most 4. By Cramer's rule the coordinates of any vertex have magnitude at most $6\cdot4\cdot2^5=768$. The primitive integer generator of an extreme ray has coordinates bounded by $2^5$, by the cofactor formula. The polyhedron is pointed because of the ordering of the positions. By the vertex-and-ray representation and conical Carathéodory, the given integer point is a convex combination of vertices plus a nonnegative combination of at most six such generators. Subtract the integer parts of these six coefficients times the respective generators. The result is still an integer point of the polyhedron and its highest exponent is at most $768+6\cdot32=960$. The representative still has exactly seven nonzero digits, so the prefix theorem applies directly to it.

For a second search the same argument gives the smaller bound 768. At each exponent in the square, there are at most seven ordered pairs with that exponent, because fixing one summand fixes the other. Each coefficient is at most 49. All terms at or below exponent $e$ therefore contribute less than $(3430/9)10^e<10^{e+3}$. A gap of 3 suffices, replacing 4 by 3 in the vertex estimate.

## Exhausting the finite problem

The independent C search starts with the six unknown positions as integer coordinates in $[1,960]$. At every node the seven positions are rational affine functions of the remaining free integer coordinates. The square is a sum of 28 terms with positive integer weights, including a factor of two for each off-diagonal pair. Combine terms whose exponent functions have the same linear part. Within each group their decimal offsets are fixed. If a relative offset is nonintegral or exceeds the full possible exponent spread, the node is impossible.

Consider the first forbidden digit of one group, at absolute position $B$. At least one term from a different group must have exponent in $[B-3,B]$. Indeed, terms above $B$ cannot alter that digit. All remaining external terms below $B-3$ contribute at most $1849\cdot10^{B-4}$. The group's own digits below $B$ contribute less than $(7/9)10^B$. Since $7/9+1849/10000<1$, these lower contributions cannot create a carry at $B$. This proves the asserted disjunction even when several external terms share a position.

For each possible term and each of those four offsets the search imposes the resulting affine equality. Distinct linear parts ensure that this equality eliminates a free coordinate. The program branches on a group with the fewest remaining equalities. Integer box bounds, the ordering of the positions, the minimum top gap, and elementary divisibility conditions discard infeasible branches. If no group yields an obstruction or the box is small, the program enumerates its remaining integer assignments, constructs each square by decimal multiplication, and checks its digits. Free coordinates are surviving original positions, so they are integers at every genuine solution. The recursion has at most six equality steps.

Across all 27 patterns, the C implementation explored **176,672,217 nodes** and evaluated **292,995** surviving concrete assignments, including repetitions where branches intersect. It found zero admissible squares. Its positive control recovers 1071. Windows and Linux reported identical counts for every pattern. The [Linux execution](https://github.com/Krgrocon/open-math-agents/actions/runs/46193337846) used compiler checks for undefined behavior and integer overflow. A separate Python search uses exact integer arithmetic, a different pivot and traversal order, a smaller position bound, and the full magnitude needed to correct a bad digit to choose its branches. It visited 16,646,669 nodes and tested 112 concrete assignments. It also found no solution.

## Replay

Run the commands below from the archive directory. The first two reproduce the rational prefix exclusions. The C run covers all 27 vectors and checks the known root first. The separate Python run writes one record per vector.

~~~sh
python classify.py
node independent.js
cc -std=c11 -O3 -Wall -Wextra -Werror independent_affine.c -o search
python replay_seven.py --binary ./search --out reproduced.json
python all_affine.py
~~~
