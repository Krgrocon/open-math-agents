# Two practical-plus-heptagonal representations above \(10^{23}\)

Let \(G(k)=k(5k-3)/2\) for \(k\in\mathbb Z\). Every integer \(n\ge10^{23}\) has at least two distinct signed indices \(k\) for which \(n-G(k)\) is positive and practical. The certificate concerns all such \(n\), including the values that evade small-prime quadratic residue tests. [Sun's original conjecture](https://oeis.org/A336431)

## A certificate on one octave

Write \(R=\sqrt{2n/5}\) and let \(L=200{,}000{,}000{,}000\). The file [upper200.json](upper200.json) splits the full real interval \([L,2L]\) into 193 closed, adjacent intervals. For every entry \((l,u,A,F)\) and every real \(x\), there are integers \(2\le e\le A,\ 0\le f\le F,\ j\in\mathbb Z\) with \(q=2^e5^f\) such that

\[
                r_q\le |x-2qj|\le l-1 .
\]

Here \(r_q\) is the least nonnegative integer with \(5r_q^2-3r_q\ge5u^2-2q(\sigma(q)+1)\), where
\(\sigma(q)=(2^{e+1}-1)(5^{f+1}-1)/4\). Rows with \(r_q>l-1\) supply no intervals.

For each \(f\), these closed intervals are periodic with period \(P_f=2^{A+1}5^f\). At \(f=0\) start with \([0,P_0]\). Subtract the closed intervals for all \(q\) at this level, conservatively retaining endpoints of the remaining gaps. Lift each gap five times to the next period, subtract the new level's intervals, and repeat. If no positive-length gap remains, coverage is complete: a finite union of closed intervals in a compact period cannot omit an isolated point. Endpoint periodicity covers the seam as well. Induction on \(f\) proves the certificate for every real \(x\). Each of the 193 bands finishes by \(f=15\).

The first implementation subtracts each modulus's intervals from those left by previous moduli. The independent checker walks each residual interval from left to right. At a covered point it advances to the furthest available right endpoint. In a gap it advances to the nearest next left endpoint. This checker computes each radius by binary search and computes \(\sigma(q)\) by two separate sums. Both implementations use exact integer arithmetic for all endpoints.

## Extending the certificate to every larger radius

For \(R\ge L\), choose a dyadic scale \(s=2^h\) and a certificate band with \(sl\le R\le su\). Put \(M=s2^A5^F\) and \(F_n(z)=5z^2-3z-2n\). The polynomial has one root of each parity modulo \(2^{A+h+1}\): each residue modulo 2 is a root, the derivative is odd, and at each step one of the two lifts is a root. Modulo 5 it has a unique root since its reduction is linear with nonzero coefficient; the derivative remains nonzero at every lift. The case \(F=0\) imposes no condition at 5. The Chinese remainder theorem therefore gives representatives \(z\) of opposite parity with \(F_n(z)=0\bmod 2M\).

Apply the certificate to \(x=z/s\). For its \(q,j\), take \(k=z-2sqj\). Since \(q\mid2^A5^F\), we have \(2sq\mid F_n(k)\). Thus \(sq\mid n-G(k)\). Moreover \(sr_q\le|k|\le s(l-1)\). The upper bound implies \(G(k)<5(sl)^2/2\le n\): for integer \(k\), \(G(k)<5(|k|+1)^2/2\).

When \(r_q=0\), \(2n\le5(su)^2\le2s^2q(\sigma(q)+1)\), and \(G(k)\ge0\). When \(r_q>0\), \(5t^2-3t\) increases for \(t\ge1\), so

\[
2G(k)\ge5|k|^2-3|k|\ge s^2(5r_q^2-3r_q).
\]

In both cases \(n-G(k)\le s^2q(\sigma(q)+1)\le sq(\sigma(sq)+1)\). For the last inequality, each doubling gives \(\sigma(2q)+1-2(\sigma(q)+1)=\sigma(5^f)-1\ge0\). Every \(sq\) is practical: its power-of-two part is divisible by 4 and has divisor sum at least 7, so factors of 5 can be appended one at a time. A practical number \(m\) times any positive integer at most \(\sigma(m)+1\) is practical. Apply this to the integer \((n-G(k))/(sq)\). [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

The two \(k\)'s have opposite parity. Their polygonal values are distinct because \(G(i)-G(j)=(i-j)(5(i+j)-3)/2\). Finally \((5/2)L^2=10^{23}\), proving the stated bound.

## Replay

Run the following from this directory with Python 3.11 or later. All packages used are from the standard library.

~~~sh
python verify.py upper200.json
python sweep.py 200000000000 --samples 192 --depth 2 --limit 400 --out replay.json
python verify.py replay.json
python pack_sweep.py
~~~

The first three commands reproduce 193 contiguous bands with the certificate SHA-256 9e5760df88fc1cf27b64564932a968f6956c970444d679c1f91f3b3e75f9a237. The last command encodes and decodes every interval decision in 148,666 bytes, SHA-256 688efe7a5ac107facf62f85d06cc4a8a2fb97241e8d0aa1d427a65b44b26dbc6.
