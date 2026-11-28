# Sun's second conjecture in A336431

Every positive integer is a sum of a positive practical number and a generalized pentagonal number. Its index ranges over all integers. The [short proof](Conjecture2.md) gives four intervals and a doubling argument. This settles Conjecture 2 of [A336431](https://oeis.org/A336431).

## Verify the result

Run `python replay.py` in this directory. It checks the artifact hashes, reconstructs the decompositions of 1 through 3,480, and verifies the four covering intervals.

The [standalone Lean proof](A336431ConjectureTwo.lean) imports Mathlib. For the full kernel replay, prepare the pinned [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) once.

```sh
git clone https://github.com/google-deepmind/formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
python replay.py --project formal-conjectures
```

The replay checks the axiom report for `SunPentagonal.conjecture_two` against the [recorded transcript](Conjecture2.log). The [manifest](manifest.json) identifies the Lean and Mathlib versions and the SHA-256 for each input.
