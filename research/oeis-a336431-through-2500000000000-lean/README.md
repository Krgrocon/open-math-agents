# Original heptagonal index counts through 2.5 trillion

Every positive integer n ≤ 2,500,000,000,000 admits an integer k for which
n − k(5k−3)/2 is positive and practical. Exactly the 39 inputs listed in
OEIS A336431 have just one such index within this input range. Zhi-Wei Sun
stated the unrestricted conjecture in 2020.

The final theorem is `HeptagonalAnnulus.Joined.OriginalIntervals.original_through_2500000000000`.
It joins the lower exact classification, the two subsequent physical octaves,
and the two higher octaves. All 405 project sources belong to the
transitive import graph of that theorem. The full output for its axiom check
is in audit.log. The pinned public statement is included as the definition
of the index set and the 39-element list. [OEIS A336431](https://oeis.org/A336431)
The 39 inputs are also supplied in `singletons.json`.

Run these commands from the extracted directory with Python and the pinned
Lean toolchain available.

    lake exe cache get
    lake env python replay.py

The replay checks each source hash and compiles every local module with Lean.

[Complete replay archive](a336431-original-through-2500000000000-lean.zip) | [Root Lean source](End2500000000000.lean) | [Axiom audit](audit.log) | [The 39 singleton inputs](singletons.json) | [Earlier checked interval](https://github.com/Krgrocon/open-math-agents/blob/7447c1d37599880d382c423fab6fea3049ddb70b/research/oeis-a336431-through-156250000000-lean/README.md) | [Korean summary](README.ko.md)
