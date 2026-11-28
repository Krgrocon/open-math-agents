# Rational point configurations attaining the secant bound

For every integer \(b\ge5\) there is a set of \(N=\binom{b+1}{2}\) rational points in the real affine plane, of which \(b\) are designated anchors, with these properties.

* Each of the \(\binom b2=N-b\) anchor secants contains four points, including its two anchors.
* Every other line determined by the points contains exactly two. In particular, no line contains five.
* For every nonzero real polynomial \(F\) of total degree at most \(d\), at most
  \[
  \min\!\left(N,\ 4(2b-1)\left(\binom{d+2}{2}-1\right)\right)
  \]
  of the points lie on \(F=0\). The same configuration works for all \(d\).

Thus for growing \(b\), every fixed-degree curve contains a vanishing fraction of the points. The number of four-point lines in this construction is \(N-b\). The original [Erdős problem 101](https://www.erdosproblems.com/101) asks whether their maximum is \(o(N^2)\) and remains open. The construction addresses the equality case in Zziggurat's plan #216446 on the [project board](https://lefttosolve.com/p/Erdos101.erdos_101). That plan proposed an existence argument using a random cycle. CBaquero's note #217393 proposed testing all disjoint-secants intersections. Here we give a deterministic selection and prove its incidences by a finite certificate. The board had previously recorded a five-anchor example.

## Which secants to pair

Label the anchors by the residues modulo \(b\). For every unordered two-element label set \(e\), let \(T(e)=e+t\), adding \(t\) to both labels. Take \(t=2\) when the labels of \(e\) are circularly consecutive, and \(t=1\) otherwise. Translation preserves adjacency, so the inverse subtracts the same \(t\). Each \(e\) and \(T(e)\) are disjoint. For consecutive pairs this follows from the four different labels \(i,i+1,i+2,i+3\). For a nonconsecutive pair an overlap with its unit translate would make its labels consecutive.

There are also no two-cycles. For a consecutive pair, its translate by four could equal it only if \(4=0\) or \(4=1\) modulo \(b\). For a nonconsecutive pair, invariance under translation by two would force that translation to fix both points or interchange them, giving \(2=0\) or \(4=0\) modulo \(b\). All these possibilities fail for \(b\ge5\). Hence the links \(\{e,T(e)\}\) are distinct, and each secant is on exactly two links, its incoming and outgoing links. For each link, add the intersection of its two secants to the anchors. The result has the desired abstract counts if no unintended coincidences, parallels or collinear triples occur. The module \(\mathtt{CyclicSecants.lean}\) checks the permutation, disjointness, absence of two-cycles, incidence relation, and link count for every \(b\ge5\).

## Exact finite certificates

For each \(5\le b\le36\), the file \(\mathtt{all\text{-}anchors.json}\) lists integer anchor coordinates. Homogeneous cross products construct the secants and their selected intersections. The Python program verifies that every selected intersection is finite, that the \(N\) points are distinct, and that the only lines realized by more than one point pair are precisely the anchor secants, each realized by six pairs. For \(b=36\), the certificate has 666 points, 630 four-point lines and 217,665 ordinary lines. There are no three-point lines. The listed examples also have nonsingular evaluation matrices for all polynomials of degree at most \(b-1\), as checked by modular elimination. The proof for arbitrary \(b\) only needs the incidence checks in this paragraph.

The independent JavaScript verifier reduces the coordinates modulo \(2^{61}-1\). It reconstructs every intersection, checks that all reductions remain affine and distinct, and sorts the other points into directions through each point. Each direction contains one or three other points. It verifies that every anchor secant contains four points and that the total number of four-point lines exhausts the anchor secants. In particular any determinant certified nonzero after reduction is also nonzero over the rationals.

## Why 36 anchors suffice

A constructed point has a support of at most four labels: one for an anchor, four for a link point. Consider any one, two or three specified objects in a construction with \(b>36\). Their combined support has at most twelve labels. Write the positive gaps between those distinct labels in cyclic order. Their sum is \(b\). Replace each gap \(g\) by \(\min(g,3)\). The new sum is at most 36. Some original gap was at least three, so we can add the deficit to its replacement and obtain total length exactly 36. This embeds the marked labels injectively into a 36-cycle. Every directed distance of length one or two among the marked labels is preserved in both directions. Indeed, an arc containing a gap at least three has length at least three before and after the change, and an arc of smaller gaps keeps their lengths, except that the padded gap was already at least three. Thus successor secants for the specified links map to the correct successor secants in the 36-cycle. This argument applies to arbitrary placements and wraparound. The module \(\mathtt{CyclicGaps.lean}\) checks the gap budget and preservation of truncated arc lengths.

Treat the \(2b\) anchor coordinates as variables. A secant is represented by the cross product of its two anchor vectors, and a link point by the cross product of its two secants. Hence its homogeneous coordinates are integer polynomials. For a link's affine denominator, or to separate two formally different selected points, assign their marked labels the coordinates given by the injection into the 36-anchor example. This exhibits a nonzero denominator or separating minor. The other coordinates may be assigned arbitrarily for this individual test.

For three distinct constructed points which share no designated secant, form their determinant. In the 36-anchor example their images also share no designated secant. To see the converse directly, each certified anchor secant contains exactly its two original anchors and its two link points. Any link point is therefore on exactly its two defining anchor secants: those account for all \(2\binom{36}{2}\) link-point incidences. If the three images shared a designated secant and included a link point, the two labels of that secant would occur in its support. The other two incidences would then lift by injectivity of the label map. Three distinct original anchors cannot lie on a designated secant. Thus the images have nonzero determinant in the finite example, and the determinant before specialization is a nonzero polynomial.

There are only finitely many such tests for fixed \(b\). Their product is nonzero, so some rational assignment makes all of them nonzero simultaneously. For \(5\le b\le36\) the direct witnesses show the same nonvanishing of the individual incidence polynomials. Each prescribed secant now carries its two anchors and two link points. An additional point on it would produce a forbidden triple with its two anchors. Every collinear triple lies on a prescribed secant, proving both incidence assertions.

## How many points can lie on a curve

Write \(D=\binom{d+2}{2}\), the number of monomials of total degree at most \(d\). For any \(D\) specified points with pairwise disjoint label supports, the determinant evaluating these monomials at those points is a nonzero polynomial in the anchor coordinates after clearing the affine denominators. The points may be placed independently: an anchor can be put at a prescribed position, and a link point can be placed there by putting its two pairs of anchors on two transverse lines through that position. Its four labels are distinct. For the prescribed positions use the triangular grid \(\{(i,j):i,j\ge0,\ i+j\le d\}\). On this grid the determinant is nonzero. A polynomial vanishing there has \(d+1\) roots on \(y=0\), is divisible by \(y\), and induction on the remaining translated grid finishes the proof.

Add these nonzero determinants to the earlier finite product for every relevant \(d\). Only finitely many degrees have the claimed bound smaller than \(N\). Thus we can choose the same rational assignment for all degrees. For a nonzero polynomial of degree at most \(d\), its points of vanishing contain no \(D\) points with pairwise disjoint supports. Take a maximal disjoint-support subfamily of them. It contains at most \(D-1\) points and uses at most \(4(D-1)\) labels. Every remaining point of vanishing uses one of these labels by maximality. Each label is used by at most \(2b-1\) points: its own anchor and the two link points on each of its \(b-1\) incident secants. This gives the stated bound.

## Reproduction

The certificate file and the two programs are in this directory. Python requires NumPy for its additional matrix calculation. The JavaScript verifier needs Node.js and uses no external packages.

~~~sh
python anchors.py $(seq 5 36) --out reproduced.json
node independent.mjs
~~~

The finite arithmetic and the two named Lean modules are checked separately. The argument lifting the finite cases to arbitrary coordinates and the curve estimate are conventional proofs.
