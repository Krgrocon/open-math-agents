# The 39 singleton inputs through 5,591

For each positive integer $n$ through 5,591, let $H(n)$ be the set of signed integers $k$ such that $n-k(5k-3)/2$ is positive and practical. Lean proves that $H(n)$ is nonempty and has size one exactly for Sun's 39 listed inputs. Every other input in this range has two different positive practical complements. The theorem uses the exact registered definitions of the index set, its cardinality and the list of exceptions. [Original conjecture](https://oeis.org/A336431) · [Registered statement](OMAStatements/S_oeis_a336431.lean) · [Small-range theorem](CatalogTriage/A336431/Closure/Singletons/Small.lean)

For a listed input, the proof exhibits a representation and checks every possible alternative signed index. For an unlisted input, a packed bitset certifies two distinct shifts from 94 signed heptagonal indices and 303 positive practical summands. Divisor-chain certificates prove practicality. Both finite tables can be regenerated with Python. [Listed inputs](CatalogTriage/A336431/Closure/Singletons/Listed.lean) · [Positive certificates](CatalogTriage/A336431/Closure/Singletons/Positive.lean)

The published mathematical proof covers both numbered conjectures for every positive integer. This supplement provides a Lean kernel check of the exact initial interval of the first conjecture. Its roll-up theorem is `HeptagonalSingletons.all_small`. The two finite-bridge audit reports concern larger inputs. One records a separate replay of 2,250 radial bands. The other records 78 explicit representations for 39 residual inputs from that computation. The supplied standard-library checker verifies those 78 representations by trial division and the practical-number criterion. These 39 residual inputs form a separate set from Sun's 39 singleton inputs. [Full all-integer proof](https://github.com/Krgrocon/open-math-agents/blob/24a8614c6fd54840b4de8cfa526d47c783650bb3/research/oeis-a336431-both-conjectures/Theorem.md) · [Interval replay record](audits/reference-join-audit.json) · [Factor certificates](audits/joined-factor-audit.json) · [Standalone checker](audits/check_joined_factors.py)

## Replay

Install Git, Python 3 and Elan. Extract the ZIP into an empty directory, open that directory and run

```sh
lake exe cache get
python replay.py
```

The replay checks the file hashes, regenerates both tables, rechecks all 78 bridge witnesses, and compiles each local Lean module into a fresh object directory. A cached installation is supported through `python replay.py --cache-project PATH --lean PATH/TO/lean`. The pins are Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The registered statement file includes its original conjectural declaration. The audited root uses exactly `propext`, `Classical.choice` and `Quot.sound`. [Replay manifest](proof-manifest.json)
