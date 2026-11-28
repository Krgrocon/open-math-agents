# A practical number and two ordinary polygonal numbers

**Theorem.** For each \(s\in\{4,5,6,7,8,10\}\) and every positive integer \(n\), there exist a positive practical number \(t\) and nonnegative integers \(i,j\) with

\[
 n=t+P_s(i)+P_s(j),\qquad P_s(k)=\frac{k((s-2)k-(s-4))}{2}.
\]

One index can always be chosen at most 794. A positive integer \(t\) is practical if each positive integer through \(t\) is the sum of distinct divisors of \(t\).

This gives all six cases of Conjecture 14 of Sai Teja Somu and Duc Van Khanh Tran. They proved the representation for all sufficiently large integers at each order \(s>3\) in Theorem 2 and reported computational verification below \(10^8\) at these six orders. Their Conjecture 14 asks for every positive integer at the listed orders. The bounds below overlap the full finite checks at the same explicit thresholds. [Somu and Tran, *On Sums of Practical Numbers and Polygonal Numbers*, Journal of Integer Sequences 27 (2024), §5](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

| \(s\) | Ordinary polygonal summands | Finite check through \(T\) | Factor multiplying the arguments of the intervals | Uniform bound for \(j\) | Proof |
|---:|---|---:|---:|---:|---|
| 4 | squares | 127,637 | 25 | 794 | [Order 4](Orders4and8/Proof.md) |
| 5 | pentagonal | 3,500,000 | 16 | 54 | [Order 5](Order5/Proof.md) |
| 6 | hexagonal | 4,615 | 4 | 24 | [Order 6](Orders6and10/Proof.md) |
| 7 | heptagonal | 752,708 | 25 | 64 | [Order 7](Order7/Proof.md) |
| 8 | octagonal | 1,036,621 | 9 | 364 | [Order 8](Orders4and8/Proof.md) |
| 10 | decagonal | 103,809 | 4 | 74 | [Order 10](Orders6and10/Proof.md) |

## Proof

All six constructions use the following lemma of Somu and Tran. If \(M\) is practical and \(1\le d\le\sigma(M)+1\), then \(Md\) is practical. Here \(\sigma(M)\) is the sum of all positive divisors of \(M\). It suffices to choose two ordinary indices such that \(n-P_s(i)-P_s(j)\) is a positive multiple of \(M\) at most \(M(\sigma(M)+1)\). [Somu and Tran, Lemma 4](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)

For each row of the table the linked proof exhibits practical moduli with that property on explicit numerical intervals. The first intervals overlap from \(T\) through at least \(hT\), where \(h\) is the factor in the fourth column. The proof for each order shows that rescaling a modulus supplies new intervals that cover every integer in the next scale. This induction uses uniform bounds on the gaps between appropriate modular roots, or bounds holding for every needed root signature. It supplies a representation for every integer \(n\ge T\). The modular restrictions, both interval endpoints and the rounding direction in the induction are given in each linked case.

For \(1\le n\le T\), each proof constructs practical remainders and sums them with actual polygonal numbers at nonnegative indices. Unions of shifted bitsets check each positive position, with one bit per integer. Every set bit has an integer witness, and the final mask contains every positive position through \(T\). The upper bounds on the second polygonal index in the table apply to both this finite step and the infinite induction. Taking the largest bound proves the stated uniform bound of 794.

The [order-five proof](Order5/Proof.md) is also available with its complete Lean 4.33.1 source and reproducibility instructions at an independently accessible signed commit. The other case directories contain their finite and interval certificates. The [replay script](replay.py) checks the supplied files and reruns the integer verification in isolated temporary directories. [Order-five Lean proof and dependencies](https://github.com/Krgrocon/open-math-agents/tree/39c110602aa7da3ad4cacc17aa9f68d3dbb3e16d/research/oeis-a373687)

The six sequence entries record the corresponding representation counts. [A373686](https://oeis.org/A373686) · [A373687](https://oeis.org/A373687) · [A373688](https://oeis.org/A373688) · [A374344](https://oeis.org/A374344) · [A374415](https://oeis.org/A374415) · [A375582](https://oeis.org/A375582)
