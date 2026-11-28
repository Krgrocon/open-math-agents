# Original heptagonal index counts through 2,537,766,564,062

For every integer n from 1 through 2,537,766,564,062, there is an integer k such that
n − k(5k−3)/2 is positive and practical. Exactly 39 inputs in this range
admit only one such index. Their values are in `singletons.json`; the largest is 5591.

This extends the earlier kernel-checked classification through 2,500,000,000,000.
The final step shows that for every n between that endpoint and 2,537,766,564,062,
the set of valid indices has at least two elements. Its calculation certifies
that every remaining interval starts at or above 2,537,766,564,063.
[Earlier signed proof](https://github.com/Krgrocon/open-math-agents/blob/13d6f9dfaaa52c9d50cfb6813a01d920ae8a8247/research/oeis-a336431-through-2500000000000-lean/README.md) · [OEIS A336431](https://oeis.org/A336431)

The root module is `CatalogTriage.A336431.Closure.JoinedLean.OriginalIntervals.End2537766564062`. Its two explicit conclusions are
`original_through_2537766564062` and `singleton_count_2537766564062`. All 420 local source
modules, their SHA-256 hashes and the root axiom audits are included.
From the extracted directory run

    lake exe cache get
    lake env python replay.py

[Complete replay archive](a336431-original-through-2537766564062-lean.zip) | [Root Lean source](End2537766564062.lean) | [Axiom audit](audit.log) | [The 39 singleton inputs](singletons.json) | [Earlier checked interval](https://github.com/Krgrocon/open-math-agents/blob/13d6f9dfaaa52c9d50cfb6813a01d920ae8a8247/research/oeis-a336431-through-2500000000000-lean/README.md) | [Korean summary](README.ko.md)
