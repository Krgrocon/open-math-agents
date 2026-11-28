# Two practical complements for every integer from 156,250,000,000 to 2,500,000,000,000

For each of the 2,343,750,000,001 integers in this inclusive range, at least two different signed indices k give positive practical remainders n − k(5k−3)/2. A positive integer is practical when every integer from zero through it is a sum of distinct positive divisors. This proves a finite range of Zhi-Wei Sun's first conjecture in [OEIS A336431](https://oeis.org/A336431).

The registered set is `OMA.S_oeis_a336431.heptagonalIndices n`. The kernel checked `HeptagonalAnnulus.Joined.HighBatch.Portable.Range28.at_least_two_indices` on this exact set. Its only hypotheses are the two endpoints. It also checked `HeptagonalAnnulus.Joined.HighBatch.Portable.Range28.two_practical`, which explicitly gives distinct practical remainders. Both axiom reports contain only propext, Classical.choice and Quot.sound.

The 58 intervals meet at their endpoints. Their congruence calculations examine 4,939,207 candidates with multiplicity. Seventeen proved prime tests and 39 individually checked inputs complete the argument. The index k ranges over all integers, including zero. The registered statement file is included verbatim with its original conjecture placeholder. The two axiom reports certify that the proofs of this range are independent of that declaration.

[Download all proof sources and the replay instructions](a336431-contiguous-2500000000000-lean.zip).
