# A cutoff for every multiple of three

Put \(G(k)=k(5k-3)/2\) with signed integer \(k\). Every integer \(n\ge54\,931\,640\,625\,007\,031\,250\,000\,001\) with \(n\equiv0,1\pmod3\) has at least two distinct representations as a positive practical number plus \(G(k)\). In particular the bound applies to the previously uncovered classes \(3,6\bmod9\). Their complete classification below this cutoff remains open between the [exhaustive computation through \(10^{10}\)](../A373421/Finite/README.md) and the cutoff. For \(n\equiv0,1,4,7\bmod9\) the [stronger all-input classification](heptagonal-thirds.md) already applies.

Write \(D=40n+9\). For these \(n\), \(D\) is zero or a nonzero square modulo 3. Put \(M=3\cdot2^a5^b\), with \(a\ge2\). Starting with \(2^a\) and adjoining all the fives followed by 3 proves practicality by the [practical multiplier lemma](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The polynomial \(F(k)=5k^2-3k-2n\) has two simple roots mod 2 of opposite parity, each lifting to \(2^{a+1}\). Its root mod 5 is unique and simple, so lifts to \(5^b\). Choose a root modulo 3 by \((10k-3)^2-D=20F(k)\); this only requires a square root modulo 3, including zero. The Chinese remainder theorem gives two distinct classes modulo \(2M\). Representatives in \((-M,M]\) give distinct \(k\) with \(M\mid n-G(k)\). Distinct indices give different \(G(k)\), since equality at distinct integers would imply \(5(k+j)=3\).

Both representations work throughout the closed interval
\[
 L(M)=(5M^2+3M)/2+1\ \le n\le U(M)=M(\sigma(M)+1).
\]
Indeed \(G(k)<n\) and \(1\le(n-G(k))/M\le \sigma(M)+1\). The multiplier lemma makes each remainder practical. The [integer verifier](ramified-three.py) gives 17 such intervals covering \([T,4T-1]\) at the stated cutoff \(T\), by evaluating \(\sigma(M)=(2^{a+1}-1)(5^{b+1}-1)\) and comparing adjacent endpoints.

Doubling \(M\) preserves the shape of the rows, with \(L(2M)\le4L(M)\). Writing \(h=3\cdot5^b\) gives \(\sigma(2M)=2\sigma(M)+\sigma(h)\), and therefore \(U(2M)-4U(M)=2M(\sigma(h)-1)\ge3\). Each covered integer \(v\) consequently gives rows for \(4v,4v+1,4v+2,4v+3\). This induction concerns interval endpoints and holds independently of the residue of \(v\). It covers every \(n\ge T\); the square-root condition is imposed only on the final integer.
