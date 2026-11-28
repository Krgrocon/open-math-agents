# Practical shifted Mersenne numbers

The paper proves that infinitely many primes $p$ have $2^p-2$ practical, as conjectured by Zhi-Wei Sun in OEIS A294200. It also obtains a lower bound of $X/(\log X)^{3.1648}$ for the number of such primes through every sufficiently large $X$.

The paper and its references give the full mathematical proof. The Lean files certify the reduction and the complete divisor-chain and practicality argument, named H2. H1 is the shifted-prime input from Guo and Weingartner. It remains a separate formal obligation.

To replay the two checks, use the Open Math Agents checkout specified in `checker-revision.txt`, its pinned formal-conjectures commit `9097e2f90e66`, and the Lean and Mathlib versions selected by that checkout. Copy the three directories `statements`, `reductions`, and `proofs` into it, preserving the paths. With its dependencies set up, run the two commands from the checkout root.

```sh
bash tools/check.sh reductions/oeis-a294200.R1.lean /tmp/a294200-reduction.json
bash tools/check.sh proofs/oeis-a294200.R1.H2.lean /tmp/a294200-step.json
```

The included local verdicts record the target name and its axioms. The paper can be built from its TeX source with Tectonic. The SHA-256 manifest covers the paper, source, Lean files, and receipts.
