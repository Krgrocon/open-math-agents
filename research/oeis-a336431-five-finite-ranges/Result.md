# Verified finite ranges in Sun's practical-plus-heptagonal conjecture

Every positive integer through 17,015,625,000 is the sum of a positive practical number and a signed heptagonal number. The integers with precisely one representation are exactly the problem's 39 listed exceptions throughout this range.

For every integer n in any of the following intervals, there are at least two distinct integers k for which n minus k(5k−3)/2 is a positive practical number.

- 10,000,000,001 through 17,015,625,000 inclusive
- 39,062,500,000 through 68,062,500,000 inclusive
- 156,250,000,000 through 272,250,000,000 inclusive
- 35,645,440,000,000 through 35,796,640,000,000 inclusive
- 142,581,760,000,000 through 143,186,560,000,000 inclusive

Together these disjoint ranges contain 908,015,625,004 integers. The Lean theorem `HeptagonalAnnulus.Joined.StackExample.five_ranges` uses the exact registered `heptagonalIndices` definition. The kernel checked the theorem with propext, Classical.choice and Quot.sound. The first three ranges each join nine neighboring intervals. The latter two share three geometric certificates at different physical scales, with two successive congruence lifts.

The archive contains the complete Lean source dependencies, toolchain pins, recorded kernel verdicts and a replay script. With the pinned Mathlib cache installed, run `python replay.py` from the extracted directory. These ranges establish a partial result for the heptagonal conjecture. The official site credits a submission after it accepts and merges the proof.
