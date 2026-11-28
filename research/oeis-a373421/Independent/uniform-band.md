# Unrestricted intervals of practical-plus-pentagonal sums

Put \(P(k)=k(3k-1)/2\). For every even \(A\ge40\), put \(X=2^A\). Every integer \(n\) in the band
\[
  1.33999\le X^{-1}\sqrt{2n/3}\le1.34001
\]
is the sum of a practical number and an ordinary pentagonal number. The band has length \(0.0000804 X^2\) in the variable \(n\). There is no condition on its residues at odd primes.

**The two roots.** The polynomial \(f(k)=3k^2-k-2n\) has exactly two roots modulo \(4X\). Indeed it has the two roots \(0,1\) modulo \(2\), each simple, so each lifts uniquely. Their sum is \(3^{-1}\pmod{4X}\), since \(k\mapsto3^{-1}-k\) interchanges their parities. As \(A\) is even, the representative of \(3^{-1}\pmod{4X}\) is \((1+8X)/3\). Let \(z,z'\in[0,4)\) denote these two root residues divided by \(X\). They satisfy
\[
 z+z'\equiv 8/3+1/(3X)\pmod4.
\]
Modulo \(3\), \(f\) is linear with nonzero slope, and its unique root lifts uniquely through the powers of \(3\). At level \(b\) each of the two roots modulo \(4X\) therefore determines one CRT lift modulo \(4X3^b\). A lift at the next level differs from the old one by \(4X3^b j\) for some \(j=0,1,2\). The verifier allows all three lifts.

**A sufficient real interval.** At level \(b\le11\), set \(q=3^b\). For each exponent \(e\) tested in the program, put \(m=2^eq\), \(M=mX\), so \(e\le1\), \(m\le4\), and \(A+e\ge1\). Every \(M\) is practical by adjoining the factors \(3\) to \(2^{A+e}\) one at a time. If a CRT lift has a representative \(k\ge0\) modulo \(2M\), then \(M\mid n-P(k)\), because \(2M\mid 4Xq\). Here the lift refers to a root of \(f\) modulo \(4Xq\).

Write \(\lambda_-=\tfrac32(1.33999)^2\), \(\lambda_+=\tfrac32(1.34001)^2\) and \(\eta=(6\cdot3^{11}+2)/2^{40}\). Define
\[
 U=\sqrt{2\lambda_-/3},\quad
 L_m=\sqrt{\max(0,\tfrac23(\lambda_++\eta-(3-1/q)m^2))}.
\]
If \(L_m\le k/X\le U\), then \(P(k)<n\). At \(k=0\) this follows from \(n>0\); for positive \(k\) use the linear term \(-k/2\). Also,
\[
  \frac{\sigma(M)M}{X^2}
   =(3-1/q)m^2-\frac{(3q-1)m}{2X}.
\]
The correction \((3q-1)m/(2X)\), together with \(k/(2X^2)\), is at most \(\eta\). Thus \(n-P(k)\le\sigma(M)M\). The practical multiplier lemma applies to \((n-P(k))/M\).

**Finite cover.** The entire exact check is in [uniform_band.py](uniform_band.py). It takes less than one second under CPython and requires only the standard library. Set \(G=3\cdot2^{13}\) and \(F=3\cdot2^{28}\). At level zero the \(4G\) intervals \([i/G,(i+1)/G]\) cover all possible root phases. For each later level the program replaces a surviving cell by its three possible lifts. Every period \(2mF\) used by the verifier is an integer. The program rounds \(UF\) down to an integer \(u\) and \(L_mF\) up to an integer \(l\), by exact rational square-root comparison. A cell with left endpoint \(s/F\) and length \(c/F=1/G\) is deleted whenever
\[
   c\le (u-s)\bmod(2mF)\le u-l.
\]
In fact its translate ending nearest \(u/F\) then lies completely inside \([l/F,u/F]\), so every genuine root in it yields the required witness. Endpoints may belong to both cells, which only makes the test conservative.

After these deletions, let \(i\) be the base-cell index of a surviving lift. Since \(G\cdot 8/3\) is integral and \(0<G/(3X)<1\), the other root can lie only in cell \(8G/3-i\) or \(8G/3-i-1\), modulo \(4G\), when half-open cells are used to assign an index to a point. The program discards \(i\) if neither possible companion cell has a surviving lift. This preserves both members of every pair that could still fail. The numbers of surviving paired base cells for levels \(0,\ldots,11\) are
\[
  652,\;639,\;639,\;618,\;414,\;414,\;78,\;78,\;78,\;78,\;78,\;0.
\]
Consequently a representation exists for every \(n\) in the stated band.
