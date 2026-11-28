# The exact four-point-line maximum in the generic anchor construction

Start with \(b\ge1\) generic rational anchors in the plane, keep all of them, and add a selection of intersections of pairs of anchor secants with disjoint endpoint labels. Require that no line contains five selected points. Here generic means that all potential intersections are distinct and finite, all prescribed incidences hold, and every collinear triple of potential points shares a defining anchor secant. Let \(M(N)\) be the maximum number of four-point lines in this class with exactly \(N\) selected points, allowing \(b\) to vary.

For every \(N\ge13\),
\[
 M(N)=N-b_0,\qquad b_0=\min\{b\ge1:N\le b(b+1)/2\}.
\]
For the smaller sizes, the exact values are as follows.

| \(N\) | 1–6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(M(N)\) | 0 | 1 | 2 | 3 | 5 | 6 | 6 |

In particular \(M(12)=6\) and \(M(13)=8\). These maxima concern the generic anchor construction with all anchors kept. The unrestricted asymptotic question in [Erdős 101](https://www.erdosproblems.com/101) remains open. This extends the [triangular-size configurations](https://github.com/Krgrocon/open-math-agents/blob/9b9302fc043dd05c7f8ea48bebda9acb0bcd2b5a/research/erdos-101-cyclic-secants/Result.md).

## Translating the incidences into a graph

The vertices of \(KG(b,2)\) are the \(\binom b2\) unordered pairs of distinct anchor labels. Two vertices are adjacent exactly when their label pairs are disjoint. Choose an edge for each added intersection. A graph vertex of degree \(j\) represents an anchor secant containing its two anchors and precisely \(j\) added points. The generic incidence condition ensures that every line with four selected points is such a secant. Thus the five-point restriction says that the selected graph \(H\) has maximum degree at most two. If \(t\) is its edge count, then \(N=b+t\), and the number of four-point lines is exactly the number of degree-two vertices in \(H\). All these assignments work in both directions.

CBaquero proved the generic incidence property in project note 219133 using normalized patterns on twelve labels. Our script \(\mathtt{generic\_twelve.py}\) independently checks all the disjoint-chord intersections for a different twelve-anchor example, directly with rational arithmetic. It finds 1,497 points and verifies that the only lines with at least three points are the 66 prescribed secants, each with 47 points. Any three specified objects involve at most twelve anchor labels. Relabel those injectively into this example. The determinant of every undesired triple specializes to a nonzero value. The same argument verifies nonzero denominators and distinctness. Multiplying these finitely many nonzero polynomials for a given \(b\) and choosing a rational point off the zero set gives the required generic anchors. In the finite witness, direct incidence lists identify both defining secants of every added point, so a shared secant in an embedded triple pulls back to one with the original labels. Smaller label sets use an injection into the same witness. [CBaquero's independent Lean result](https://github.com/CBaquero/open-math-agents/blob/86e110b00564e782eae0d18f627e37f03cbe49f4/notes/GenericSecants.lean)

The degree sum gives \(t\le\binom b2\) and at most \(t\) degree-two vertices. Therefore \(N\le b(b+1)/2\), so \(b\ge b_0\) and \(M(N)\le N-b_0\).

## Achieving the bound for every large size

Suppose \(N\ge46\), take \(b=b_0\) and put \(t=N-b\). Then \(b\ge10\) and \(\binom b2-b+1\le t\le\binom b2\). Select any \(t\) of the anchor pairs. Each such pair meets at most \(2(b-2)\) other pairs in a label, so the graph on the selected vertices has minimum degree at least \(t-2b+3\). For \(b\ge10\),
\[
\binom b2-b+1-(4b-6)=\tfrac12(b^2-11b+14)\ge0.
\]
Consequently the minimum degree is at least \(t/2\), and the graph has a Hamiltonian cycle.

For completeness, the last assertion follows from the longest-path proof of Dirac's theorem. A graph with this minimum degree is connected because every component would have more than \(t/2\) vertices. Take a longest path \(v_1,\ldots,v_k\). All neighbors of its endpoints lie on the path. The index sets \(\{i:v_1v_{i+1}\text{ is an edge}\}\) and \(\{i:v_iv_k\text{ is an edge}\}\) are subsets of \(\{1,\ldots,k-1\}\) with total size at least \(t\). A common index gives a cycle using all \(k\) vertices. If \(k<t\), connectedness supplies an edge from outside the cycle to it, giving a longer path. Thus the cycle has length \(t\). Its \(t\) edges give \(t\) added points and exactly \(t\) four-point lines.

For \(13\le N\le45\), \(\mathtt{every\text{-}size.json}\) gives explicit degree-two graphs on exactly \(N-b_0\) vertices using \(b_0\) anchors. At \(N=15\) the example is a union of cycles. Isolated vertices of the full Kneser graph contribute no links.

For \(1\le N\le12\), enumerate the subgraphs for \(1\le b\le5\), discarding degrees above two. The largest graph enumerated is \(KG(5,2)\), with ten vertices and fifteen possible edges, so at most \(2^{15}\) subsets are tested per \(b\). When \(b\ge6\), there are at most \(N-6\) selected edges and thus at most \(N-6\) four-point lines. The explicit witnesses in the data attain every entry of the small table. The pinned Lean kernel checks the small upper-bound enumeration and the degrees of the exhibited graphs for every \(1\le N\le45\) by ordinary reduction.

The extremal configurations can also satisfy the curve estimate in our earlier construction. Each added point has four distinct supporting labels, and each anchor label occurs in at most \(2b-1\) supports by the degree-two cap. A collection of points with disjoint supports can be placed independently. The evaluation determinant and support-packing argument therefore gives at most \(4(2b-1)(\binom{d+2}{2}-1)\) zeros of any nonzero real polynomial of degree at most \(d\), simultaneously with the incidence conditions. [Support-packing proof and Lean theorem](https://github.com/Krgrocon/open-math-agents/blob/07a64485563c0f114b2dc8ede10749833f08167e/research/erdos-101-cyclic-incidences/Result.md)

## Replay

Run \(\mathtt{python\ every\_size.py}\) to regenerate the small extremizers. The indices in each link refer to the lexicographically ordered list of two-element subsets of \(\{0,\ldots,b-1\}\), starting at zero. Run \(\mathtt{python\ generic\_twelve.py}\) for the exact geometric check. Use Lean 4.33.1 on \(\mathtt{AllSizesKernel.lean}\) and \(\mathtt{AllSizeWitnesses.lean}\) for the checked upper bounds and witnesses. The graph reduction, genericity argument, and Hamiltonian argument above are conventional proofs.
