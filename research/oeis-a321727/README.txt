A counterexample to Sun's Conjecture 4.5 (OEIS A321727)

Read PrimePermutation.pdf for the one-page proof. Bays and Hudson's published modulo 3 prime-race crossing gives the explicit example independently of the attached C implementation. Their cited oscillation theorem gives infinitely many.

Compile the independent census with a C11 compiler:
  cc -std=c11 -O3 prime_race.c -o prime_race
  ./prime_race
Output columns: cutoff, total primes, class 1, class 2, class 1 minus class 2.
To check against Eratosthenes at 5513 cutoffs and the published 10^12 counts:
  python verify.py ./prime_race
replay.json records the expected output. On Windows pass the path of the .exe.

Obstruction.lean proves that a positive class difference at any x >= 2 implies the negation of the registered statement. Its second lemma rewrites the character sum as that class difference. It compiles with import Mathlib in the official Lean 4.33.1 environment. Obstruction.log records the axiom check. The explicit numerical prime-race inequality is presently certified by the 1978 publication and the executable census; it still requires its own Lean proof for an official full solve.
