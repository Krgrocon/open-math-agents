# Practical numbers and generalized heptagonal numbers

For each positive integer \(n\), count signed integer indices \(k\) for which
\(n-k(5k-3)/2\) is a positive practical number. [The mathematical proof](Annulus.md)
gives an unconditional lower bound of \(c\log n\) for all sufficiently large
integers, with a fixed \(c>0\). A separate effective argument proves that
every integer at least 32327190965547157608185630556160000000000000 has
at least two such indices. [Effective argument](EffectiveCutoff.md).

Run `python verify_annulus.py` and `python verify_greedy.py` next to
`annulus-cutoff.json`. Both use the Python standard library. The first
checks the real intervals by subtracting covered arcs. The second determines
the inner radius directly from the heptagonal quadratic, then checks each
circle by advancing to the furthest available right endpoint.

Sun conjectured that every positive integer has a representation and exactly
39 have only one. The interval between the enumeration through 10 billion
and the effective bound remains open. [Original conjecture](https://oeis.org/A336431)
· [Finite verification](https://github.com/Krgrocon/open-math-agents/blob/c754d3163413394f726585107d0761ed1e4830d3/research/practical-polygonal-residue-classes/A373421/Finite/README.md).
