# Sun's heptagonal representations through 2,835,562,499,999

For every positive integer n up to 2,835,562,499,999, some integer k makes n − k(5k−3)/2 a positive practical number. Exactly 39 inputs in this range have a unique such index. The largest is 5591. The file `singletons.json` lists all 39. [OEIS A336431](https://oeis.org/A336431)

The same proof reduces the two assertions in the registered statement to 1,232 explicit closed intervals. On each interval, every integer must have at least two distinct qualifying indices. The six previously covered uniform intervals and ten physical intervals overlap at the interval numbered 256. The remaining intervals first reach 2,835,562,500,000 and end at 77,519,308,295,024,999,999,999. Their endpoints and the overlap are listed in `remaining-intervals.json`. [Earlier finite criterion](https://github.com/Krgrocon/open-math-agents/blob/d887f29c92c4489294214ccd50c3b6a33ec71c86/research/oeis-a336431-registered-finite-criterion/README.md) · [Earlier exact prefix](https://github.com/Krgrocon/open-math-agents/blob/e49961853764f63bf2d35e33bf20a88a0f365147/research/oeis-a336431-through-2537766564062-lean/README.md) · [Ten physical proofs](https://github.com/Krgrocon/open-math-agents/actions/runs/46199097153)

The archive contains all 865 transitive project sources, the external dependency lock, and the source hashes. Under namespace `HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix`, the principal conclusions are `original_through`, `singleton_set_exact`, `singleton_count_exact`, and `registered_iff`. The numerical theorems `count` and `bounds` verify the number and bounds of remaining tiles.

With the official Lean 4.33.1 toolchain and Python 3 installed, extract the archive and run

    lake exe cache get
    lake env python replay.py

Use `--save-objects DIRECTORY` with an empty directory to preserve the compiled project modules for subsequent proofs.

[Complete proof archive](a336431-original-through-2835562499999-lean.zip) · [Root source](Main.lean) · [39 inputs](singletons.json) · [1,232 intervals](remaining-intervals.json) · [Korean summary](README.ko.md)
