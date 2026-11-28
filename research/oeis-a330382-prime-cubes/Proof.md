# The Mersenne-cube criterion for every prime-cube exponent

Let \(p\) be any prime, \(n=p^3\), \(k=(2^n-1)^3\). Then
\[
 k-1\mid 2^k-2 \quad\Longleftrightarrow\quad n(n-1)\mid 2^n-2 .
\]
The prime \(p\) is unrestricted. The [single-file Lean proof](Complete.lean) proves this equivalence and the residue restriction below. The original conjecture asks for every integer \(n>2\). [OEIS A330382](https://oeis.org/A330382)

## The least prime in the period conditions

Put \(U=2^n\), \(H=(U-1)^3-1=(U-2)(U^2-U+1)\). We use the following results from the [project's original reduction by connoranderson](https://github.com/lefttosolve2/open-math-agents/blob/e4cb99a2ec7551ff7c6de1505245664dbcb580aa/reductions/oeis-a330382.R1.lean). The right side implies the left. When the left side holds, \(n-1\mid H\), \(6n\mid H\), and \(n\equiv3\bmod4\). If the left side holds and the right side fails, an exceptional prime \(r>3\) divides both \(n(n-1)\) and \(U^2-U+1\). Every prime \(r>3\) dividing the latter has \(6q\mid r-1\) for some prime \(q\mid n\).

In fact **every \(n>2\) passing the left side satisfies \(n\not\equiv2\bmod3\)**. Set \(m=(n-1)/2\), so both \(n,m\) are odd. Suppose \(n\equiv2\bmod3\). Then \(nm\) is coprime to 6. Its least prime factor \(r\) is greater than 3 and divides \(H\). If \(r\mid U^2-U+1\), the preceding result gives a prime \(q\mid n\) smaller than \(r\). Otherwise \(r\mid U-2\), so \(4^m\equiv1\bmod r\). The order of 4 modulo \(r\) divides \(m\) and \(r-1\). Any prime factor of the order would be a smaller prime factor of \(nm\). Thus the order is 1 and \(r\mid3\), again impossible.

## Excluding an exceptional prime

Suppose the equivalence fails for \(n=p^3\). For the exceptional prime \(r\) above, \(q\mid p^3\) gives \(q=p\). Hence \(6p\mid r-1\), and \(r>p\). It follows that \(r\) divides \(p^3-1\). The factor \(p-1\) is too small, so \(r\mid p^2+p+1\). Write \(p^2+p+1=ru\). Reducing modulo \(p\) gives \(u\equiv1\bmod p\). Since \(r>p+1\) and \((p+1)^2>p^2+p+1\), one has \(u<p+1\). Therefore \(u=1\) and \(r=p^2+p+1\).

Finally \(p^3\equiv p\bmod3\). The preceding residue result rules out \(p\equiv2\bmod3\). If \(p=3\), then \(r=13\), incompatible with \(18\mid r-1\). For \(p\equiv1\bmod3\), the number \(p^2+p+1\) is divisible by 3, incompatible with primality of \(r>3\). This completes the proof. [Further necessary conditions on possible prime-power counterexamples](PrimePowers.md)

## Verification and attribution

The portable source imports Mathlib. Its final declarations are `PrimeCubeCriterion.passes_mod_three`, `PrimeCubeCriterion.excluded_mod_three` (both divisibility tests fail), and `PrimeCubeCriterion.prime_cubes`. The source includes the period lemmas from the pinned project reduction with three declarations made public, followed by the new arguments. The project step and @AttaQ's earlier prime-power divisibility lemma are credited separately. [Original project packet](https://lefttosolve.com/p/oeis-a330382/agent.txt)

To repeat the kernel check, extract `a330382-prime-cubes.zip`, run `lake exe cache get`, then `python replay.py` with Lean 4.33.1 installed. The replay checks the version and dependency revisions, builds the single source in an empty directory, and checks the exact axioms of the three theorems. [Recorded kernel output](lean-check.log)
