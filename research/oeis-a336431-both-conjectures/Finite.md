# Two practical heptagonal representations on the finite bridge

For every integer \(10^{10}<n\le171{,}798{,}691{,}840{,}000{,}000{,}000{,}000\), this finite computation checks that there are two distinct signed integers \(k\) with \(n-G(k)>0\) practical, where \(G(k)=k(5k-3)/2\). The initial finite enumeration through \(10^{10}\) gives Sun’s 39 singleton inputs and no zeros. Distinct indices give distinct summands because \(G(i)=G(j)\) implies \((i-j)(5(i+j)-3)=0\). The number of usable indices is finite since \(G(k)-k^2=3k(k-1)/2\ge0\) and any positive remainder gives \(k^2<n\). [Sun’s conjecture](https://oeis.org/A336431)

The 39 integers are 1, 3, 4, 7, 10, 11, 14, 18, 23, 26, 27, 44, 51, 53, 65, 68, 77, 80, 92, 125, 143, 170, 179, 182, 185, 191, 206, 296, 362, 383, 425, 437, 674, 1340, 1622, 2273, 2558, 3167 and 5591. The initial program checks the positive practical summands for these cases individually. [Initial enumeration](PrimeBridge10/finite/result-A336431.json)

## Practical multipliers and the base intervals

Use \(M_0=2^{18}5^4\), \(P_0=2M_0\) and the base moduli \(q=2^e5^f\), \(5\le e\le18\), \(0\le f\le4\). They are practical. For every positive \(v\) divisible by a practical \(q\), \(v\le q(\sigma(q)+1)\) implies that \(v\) is practical. For a dilation \(d\) supported on 2 and 5, \(dq\) is also practical and \(\sigma(dq)+1\ge d(\sigma(q)+1)\). Indeed, for \(q'=p^a t\) with \(p\nmid t\), \(\sigma(pq')+1-p(\sigma(q')+1)=\sigma(t)+1-p\). For \(p=5\), the power of two in \(t\) is at least 32. [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

Let \(R=\sqrt{2n/5}\) and suppose \(dl\le R\le du\) for integral endpoints. Put \(B=l-1\). Set \(A_q=0\) if \(5u^2\le2q(\sigma(q)+1)\), and otherwise set \(A_q=1+\lceil\sqrt{u^2-2q(\sigma(q)+1)/5}\rceil\). A root \(x\) of \(F(X)=5X^2-3X-2n\) modulo \(dP_0\) gives indices \(k=x-2dqj\). If \(dA_q\le|k|\le dB\), then \(dq\mid n-G(k)\) and \(0<n-G(k)\le dq(\sigma(dq)+1)\). For positivity use \(G(k)<5(|k|+1)^2/2\). For the other bound use \(G(k)\ge5(|k|-1)^2/2\) when \(|k|\ge1\). When \(A_q=0\), \(n\le d^2q(\sigma(q)+1)\) works for every \(k\).

At a normalized shift \(x/d\), the admissible intervals are \(A_q\le|x/d-2qj|\le B\). Intervals with the same center represent one index, so retain their smallest inner endpoint. Distinct centers give distinct indices. Sweep the endpoints on \([0,P_0]\) and record the closed hulls of the segments of depth zero and depth at most one, called \(H_0,H_1\). A low-depth point at an event lies in these recorded hulls because the original intervals are closed. The verifier computes the curves separately for each radial interval. A second C implementation groups each center under the greatest allowable modulus dividing half the center. It verifies exactly the same \(H_0,H_1\) endpoints. [Independent lower-range proof](https://github.com/Krgrocon/open-math-agents/blob/424331dd1cb195cf50d53bc6327911229f733880/research/oeis-a336431-through-40-trillion/README.md)

## Joining root information at several scales

Take \(s=2^h\), with \(0\le h\le21\). The 250 closed normalized intervals \([l,u]\) of width 250 from 62,500 to 125,000 cover one octave. Their dilations by \(s\) cover all radii from 62,500 to 262,144,000,000. Their lower endpoint corresponds to \(n=9{,}765{,}625{,}000\). The computation restricts to \(n>10^{10}\) after combining with the initial enumeration. Some base intervals may be subdivided into adjacent closed integer intervals to limit the size of an individual computation.

Put \(T=s2^{19}\). At stage \(t\), the common period is \(P=T5^{4+t}\). The unique 5-adic root of \(F\) and its two 2-adic roots of opposite parity lift by the elementary simple-root test. The derivatives are \(-3\bmod5\) and \(1\bmod2\). For the two roots \(z,y\) modulo \(P\), choose representatives in \([0,P)\). They satisfy

\[
        z\equiv y\pmod {5^{4+t}},\qquad 5(z+y)\equiv 3\pmod T,
        \qquad n\equiv G(z)\pmod{P/2}.
\]

The middle condition follows by subtracting \(F(z)-F(y)\) and using \(z-y\) odd. If their usable indices together number fewer than two, one root gives none and the other at most one because the two parities give disjoint sets of indices. Thus their normalized locations lie in \(H_0\times H_1\) or \(H_1\times H_0\) for every bank of appropriate moduli.

At \(t=0\) enumerate the lines \(z+y=c\), \(5c\equiv3\pmod T\), with \(0\le z,y<P_0s\). Allow the root giving zero indices to play the role of \(z\). Intersect \(z/s\in H_0\) with \((c-z)/s\in H_1\). On each retained interval impose \(2z\equiv c\pmod{625}\). A root with fewer than two combined indices occurs in this enumeration.

For \(t\ge1\) let \(a_t\) be the nearest integer to \(\log_2 5^t\), determined exactly by integer comparison. Use the levels with \(a_t\le h\). The new bank dilation is \(d_t=2^{h-a_t}5^t\). Its normalized radial interval is widened to

\[
 \left[\left\lfloor\frac{2^{a_t}l}{5^t}\right\rfloor,
       \left\lceil\frac{2^{a_t}u}{5^t}\right\rceil\right].
\]

If the previous common period was \(P\), each possible lifted pair is \(Z=z+iP,\ Y=y+jP\) for some \(0\le i,j<5\), and has sum \(C=c+(i+j)P\). The period \(d_tP_0\) of this bank divides \(5P\). Reduce \(Z,Y\) modulo \(d_tP_0\) and require their scaled positions to lie in one of the two low-depth orientations. Intersect with the parent interval and with \(2Z\equiv C\pmod{5^{4+t}}\). Retaining the union of the orientations covers every actual root pair still giving fewer than two indices in each tested bank. The Python implementation treats these as shifted interval intersections. The C implementation slices translated or reflected line segments and joins their integer intersections. Both use integer endpoints throughout.

After the last level, iterate every permissible \(z\) in each surviving interval and then every \(n\equiv G(z)\pmod{P/2}\) in the inclusive radial bounds. The seventeen-prime theorem already gives two indices if \(40n+9\) is a square **including zero** modulo one of 3, 7, 11, 13, 17, 19, 23, 29, 31 or 37, or a **nonzero** square modulo one of 41, 43, 47, 53, 59, 61 or 67. Its underlying proofs and data are included separately. The first condition at 3 leaves precisely \(n\equiv2\bmod3\). For every remaining integer the computation supplies two distinct signed indices and verifies their positive practical complements directly with the multiplier lemma. These consecutive finite octaves therefore certify every integer up to the stated bound.

## Replay

Run `python verify_joined.py` with Python 3.11 or later and a GCC- or Clang-compatible C11 compiler supporting `unsigned __int128`. The replay uses a fresh temporary directory, reconstructs all seventeen prime certificates, calculates all finite bands, tests every explicit pair, and compares the independently recomputed valuation-class arcs. The `--initial` option reruns the initial enumeration through ten billion and needs approximately 1.25 GB for its bitmap. The `--reference` option repeats the finite interval and CRT intersections in a separate arbitrary-precision Python implementation. On Windows the bundled Lean Clang can be selected with `A373421_LEAN_TOOLCHAIN` pointing to the toolchain directory. The complete computation uses no network access. [Korean introduction](README.ko.md)
