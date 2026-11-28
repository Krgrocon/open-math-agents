# Two heptagonal representations

For every integer n from 10,000,000,001 through 156,250,000,000, there are two distinct
integer indices k for which the two values n − k(5k−3)/2 are distinct
positive practical numbers.
There are 146,250,000,000 inputs. The final theorem is `HeptagonalAnnulus.Joined.LowOctaves.Through28.both_octaves`.

Joining the previously checked small range also proves the original cardinality
assertions for every positive input through 156,250,000,000. Each has a representation.
Exactly the 39 listed inputs have a single representation. The theorem is
`HeptagonalAnnulus.Joined.LowOctaves.Through28.exact_from_one`. The cardinality of the set of these inputs is proved
explicitly by `HeptagonalAnnulus.Joined.LowOctaves.Through28.singleton_inputs`.
Zhi-Wei Sun stated the unrestricted conjecture in 2020. [OEIS A336431](https://oeis.org/A336431)

The 29 radius intervals apply at two scales. The exact congruence checks
reduce the proof to seventeen square-discriminant classes and three
individual repairs. Each ingredient belongs to the transitive source
closure of the final theorem. Its only inputs are the two endpoints.

The last eight radius windows group the second-coordinate intervals in
batches of sixteen by their starting residue. The checker skips a batch
when its bounding interval misses the three possible translates of the
first-coordinate interval. A checked index for each original interval
proves that every one occurs in the batches.


Install the indicated Lean toolchain, then run in the extracted directory

    lake exe cache get
    lake env python replay.py

`receipt.json` gives all 337 source hashes in dependency order,
inclusive intervals, compiler resource measurements and the final axiom
audit. The Python replay rebuilds the complete graph through the Lean kernel.

[Complete replay archive](a336431-two-octaves-lean.zip) | [Root Lean source](Link21.lean) | [Root axiom audit](audit.log) | [Korean summary](README.ko.md)
