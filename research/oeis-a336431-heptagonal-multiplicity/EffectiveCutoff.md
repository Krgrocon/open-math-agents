# A finite upper bound for the location of every possible extra heptagonal singleton

Let \(R=\sqrt{2n/5}\) and \(G(k)=k(5k-3)/2\) for signed integers \(k\). Every integer
\[
          n\ge 32327190965547157608185630556160000000000000
\]
has two distinct indices at which the practical remainder \(n-G(k)\) is positive. The exact number of representations grows at least logarithmically by the independent [elementary argument](Annulus.md). [Sun’s conjectures](https://oeis.org/A336431)

Run `python verify_annulus.py` next to `annulus-cutoff.json`. Both files are portable, and the verifier uses integer arithmetic with Python’s standard library. The reconstructed radius threshold is \(3595952778641408000000\). Doubling all radii will cover all subsequent scales.

## What the finite certificate verifies

A seed specifies integer endpoints \(l,h\), a base \(B\) divisible by 4 and supported on 2 and 5, and a bank of moduli \(q=B2^i5^j\), \(0\le i\le a,0\le j\le b\). Every \(q\) is practical: start with the power of 2 and append factors 5 by the practical multiplier lemma. Put \(Q=B2^a5^b\). For every real \(z\bmod 2Q\) the checker verifies that some \(q\) and integer \(t\) satisfy
\[
                s_q\le |z+2qt|\le l-1,
\]
where \(s_q=0\) if \(5h^2\le 2q(\sigma(q)+1)\). Otherwise take \(s_q=1+\lceil\sqrt{h^2-(2/5)q(\sigma(q)+1)}\rceil\). The checker subtracts the two closed intervals translated by every relevant multiple of \(2q\) from a list initially containing \([0,Q]\). It retains closed hulls of unwitnessed open intervals, which can only make certification harder. Symmetry supplies the other half-period. All required square roots are rounded with integer square root; the extra one in \(s_q\) accounts for the linear term of \(G\).

If \(l\le R\le h\), the upper bound gives \(G(k)<n\). For \(|k|\ge1\) we have \(G(k)\ge(5/2)(|k|-1)^2\). Consequently \(n-G(k)\le q(\sigma(q)+1)\) also holds when \(|k|\ge s_q\), including the case \(s_q=0\), in which that last upper bound follows from \(n\le q(\sigma(q)+1)\). For each parity choose one of the two roots \(z\) of \(5z^2-3z-2n\pmod{2Q}\) by the lifting argument in [Annulus.md](Annulus.md). Every integer \(k=z+2qt\) has that parity and \(q\mid n-G(k)\). The two certified indices have practical remainders by the multiplier lemma.

## Propagation under products of 2 and 5

If \(d=2^u5^v\), then \(\sigma(dq)+1\ge d(\sigma(q)+1)\). For multiplication by \(p=2\) or 5 write \(q=p^e t\), \((p,t)=1\). The difference \(\sigma(pq)+1-p(\sigma(q)+1)=\sigma(t)+1-p\) is nonnegative. For \(p=5\) use \(4\mid t\). A seed therefore certifies \([dl,dh]\) with moduli \(dq\): divide the new real master shift by \(d\) and apply the original certified annulus; its index bounds scale by \(d\). Positivity follows from \(d(l-1)\le dl-1\); the lower bound follows from \(ds_q-1\ge d(s_q-1)\) for \(s_q>0\) and the displayed divisor-sum inequality. Root lifting works for each new master modulus independently.

The JSON groups the 671 seed intervals into 11 connected unions, and the 251 recorded smooth dilations cover an entire closed octave beginning at the stated integer radius. All subsequent octaves follow by doubling. The certified tail and the preexisting [finite check through \(10^{10}\)](https://github.com/Krgrocon/open-math-agents/blob/c754d3163413394f726585107d0761ed1e4830d3/research/practical-polygonal-residue-classes/A373421/Finite/README.md) still leave a finite intermediate range for the exact 39-term classification.
