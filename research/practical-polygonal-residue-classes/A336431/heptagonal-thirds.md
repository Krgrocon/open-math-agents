# Two generalized heptagonal representations on four residue classes

Let \(G(k)=k(5k-3)/2\) for signed integer indices. Every positive integer \(n\) congruent to 0, 1, 4 or 7 modulo 9 is the sum of a positive practical number and a generalized heptagonal number. Exactly six integers in these classes have a unique representation. They are **1, 4, 7, 10, 18, 27**. All the others have at least two representations. These classes have natural density \(4/9\). [Sun's Conjecture 1](https://oeis.org/A336431)

## An interval giving two indices

Put \(D=40n+9\). Use \(q=3,r=1\) for \(n\equiv1\pmod3\), and \(q=9,r=0\) for \(9\mid n\). In both cases \(D\equiv r^2\pmod q\). Set \(S=2^a5^b\) for \(2\le a\le6\), \(b\ge0\), and \(M=qS\). The rows satisfy \(q\le\sigma(S)+1\). Both \(S\) and \(M\) are practical. Start at the power of 2, adjoin 5 repeatedly, then multiply by \(q\). This uses the lemma that \(mj\) is practical whenever \(m\) is practical and \(1\le j\le\sigma(m)+1\). [Somu–Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

The polynomial \(F(k)=5k^2-3k-2n\) has two roots modulo \(2^{a+1}\). The two roots modulo 2 are simple and lift uniquely. Their sum is \(3/5\bmod 2^{a+1}\), since substituting \(3/5-k\) exchanges them. Choose one root at modulus 128 and put \(v=10k-3\bmod128\). The difference between the dyadic roots is \(v/5\), up to sign. Modulo \(5^b\) choose a root \(k_0\) by lifting the simple linear congruence modulo 5. Write \(k=k_0+5^b j\).

Put \(w=2^{a+1}q\). Up to translation, the successful classes of \(j\bmod w\) are the sums of an element of \(\{0,e\}\) and an element of \(B\), where

\[
 e=q\,(v/(5^{b+1}q)\bmod 2^{a+1}),\qquad
 B=\{2^{a+1}((s-r)/(10\cdot5^b2^{a+1})\bmod q):s^2\equiv r^2\pmod q\}.
\]

The quotients within residues use modular inverses. The formula follows from CRT and \((10k-3)^2-D=20F(k)\). Changing the sign of \(v\), or choosing another base root \(r\) modulo \(q\), translates the set. There are four successful classes for \(q=3\) and six for \(q=9\). Sort them on the circle and write \(g\) for the maximum distance from any class to the class two positions beyond it, including wraparound. Every closed interval of length \(5^bg\) contains at least two distinct admissible integer indices. In particular two have absolute value at most \(H=\lceil5^bg/2\rceil\). Both give \(2M\mid F(k)\), hence \(M\mid n-G(k)\).

Every integer with this signature in the following interval has two representations:

\[
 L=(5H^2+3H)/2+1\le n\le U=M(\sigma(M)+1).
\]

Each remainder is positive and is \(M\) times a positive integer at most \(\sigma(M)+1\). Also \(G(k)=G(j)\) for distinct integers would force \(5(k+j)=3\), so the heptagonal summands differ.

## Covering all scales

Set \(T=100000\). For each of the 32 odd signatures modulo 128 up to sign and both \(q\)'s, the [integer certificate](heptagonal-thirds.json) gives intervals covering \([T,25T]\). The [replay](heptagonal_thirds.py) recalculates the endpoints and checks the cyclic gaps against direct polynomial evaluation for every admissible class modulo \(64q\).

On increasing \(b\) by one replace \(v\) by \(5v\bmod128\) and \(r\) by \(5r\bmod q\). The root set modulo \(q\) scales by 5 and the reduced \(j\)-offsets stay the same. For \(q=3\) the changed base root translates the same set, and for \(q=9\) it remains 0. The scale preserves practicality and \(q\le\sigma(S)+1\). The new radius is at most \(5H\), whence \(L'\le25L\). With \(K=2^aq\) we have \(\sigma(5M)=5\sigma(M)+\sigma(K)\). Consequently \(U'-25U=5M(\sigma(K)-4)\ge24\). If the old interval covered \(t\), the new one covers \(25t,\ldots,25t+24\). Multiplication by 5 permutes the odd signatures up to sign. Induction on the integer to cover now gives intervals for every signature and every \(n\ge T\). This induction uses only interval coverage, so the discriminant of the smaller integer need not have any particular residue.

For \(n\le T\) the replay generates every practical number with the Stewart–Sierpiński prime-factor criterion, shifts their bitset by every \(G(k)\le T\), and tracks two distinct indices. Exactly the six stated integers are singletons in the specified classes. The [separate exhaustive search](../A373421/Finite/README.md) agrees through \(10^{10}\).
