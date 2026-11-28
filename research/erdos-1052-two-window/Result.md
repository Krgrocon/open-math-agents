# Two small simple primes in the 19423 branch of Erdős problem 1052

Let the ten forced simple prime divisors be 3, 5, 7, 19, 31, 223, 607, 3967, 8191, and 19423. Suppose two more simple prime divisors satisfy 19423 < a < b < 126943. The [three-shape classification of Pixelstorm44](https://github.com/lefttosolve2/open-math-agents/pull/39854) supplies a repeated-prime witness at most 63472 for each of a and b. This note proves two restrictions on these witnesses.

They must be distinct. If both have witness z, the shapes and their residues modulo three imply a = 2z − 1 and b = 4z − 3. Thus z ≤ 31736. The ten fixed primes contribute the reduced abundancy 281474976710656 / 140740892133313. Since including a and b must keep the product below two, exact integer arithmetic gives z ≥ 31012. A divisibility sieve checks all 725 remaining values of z. At least one of z, 2z − 1 and 4z − 3 has a proper divisor between 2 and 151 in every case. The sieve is checked by the Lean kernel and uses no axioms.

Every third repeated prime t must exceed 117820. The two distinct witnesses x and y are at most 63472. If t ≤ 117820, their three factors in the thinness product are at least (1 + 5/63472)²(1 + 5/117820), strictly greater than the allowed 5001/5000. Consequently the presence of any repeated prime between 63473 and 117820 allows at most one extra simple prime in the window. This includes 65537.

The verified declarations in `TwoWindow.lean` are `no_shared_witness`, `third_prime_floor`, and `at_most_one_with_seed` in the `UnitaryWindow19423` namespace. Their assumptions state precisely the abundance inequality, successor shapes, and thinness inequality used in each argument. The uniform bound on the two-adic valuation remains open.

`UnitaryApplication.lean` derives strict subset abundance from the unitary-perfect identity and proves the Fermat-prime implication directly in the 16 times odd branch.
