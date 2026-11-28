# A237721 through 2,905,435,453,380,973,424

Let a(n) count the primes p ≤ n for which the integer part of √(n−p) is a perfect square, including zero. For every integer n from 2 through 2,905,435,453,380,973,424, at least one such prime exists. Within this range the integers with exactly one such prime are 2, 9, 10, 11, 12, 15, 16 and 17. The registered finite prime-supply condition H2 holds throughout its specified interval as well. The unrestricted conjecture requires a further analytic theorem. [Sequence definition](https://oeis.org/A237721) · [Registered reduction and exact finite hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/24262)

The standalone archive contains 141 Lean sources, the lockfile for Lean 4.33.1 and mathlib, and the kernel audit. To replay it, extract the archive, run `lake exe cache get`, then `python replay.py`. To check source integrity by itself, run `python replay.py --sources-only`. [Download the archive](quartic-sun-original-433.zip) · [한국어 설명](README.ko.md)

Both the finite prime-supply theorem and the original range theorem use exactly `propext`, `Classical.choice` and `Quot.sound`. [Root Lean file](OriginalRange433.lean) · [Root axiom report](OriginalRange433.log) · [Finite grid axiom report](PackedComplete.log) · [Root audit](OriginalRange433.audit.json) · [Verified hashes](SHA256SUMS.txt)
