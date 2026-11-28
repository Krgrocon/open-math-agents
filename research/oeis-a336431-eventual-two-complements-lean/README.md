# Every sufficiently large integer has two different practical heptagonal complements

There is an integer $N$ such that each $n\ge N$ admits two representations

$$n = u + x(5x-3)/2 = v + y(5y-3)/2$$

with different positive practical integers $u,v$ and different signed indices $x,y$. Lean proves this statement as `HeptagonalAnnulus.eventual_two_practical`. An explicit sufficient threshold and an exact geometric cover of all sufficiently large real radii are proved alongside it. Sun's full conjecture also specifies 39 singleton values. Its remaining finite interval lies between the existing computation through $10^{10}$ and the smaller threshold of the published independent interval certificate. [Proof](Eventual.md) · [Lean source](CatalogTriage/A336431/Closure/Lean/Eventual.lean) · [Original conjecture](https://oeis.org/A336431)

## Replay

Install Python 3, Git and Elan. Extract the archive into an empty directory and run these commands from its root.

```sh
lake exe cache get
python replay.py
```

The replay checks all file hashes and the pinned external dependencies, constructs 350 example witnesses, checks the finite octave arithmetic, and rebuilds all seven local Lean modules into an empty object directory. At an existing pinned mathlib installation, use `python replay.py --cache-project PATH --lean PATH/TO/lean`. The required versions are Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Proof manifest](proof-manifest.json) · [Finite octave verifier](check_step.py) · [Prior signed six-source project](https://github.com/Krgrocon/open-math-agents/tree/7e122e1c35e594fae725494890d1758bc674e034/research/oeis-a336431-heptagonal-annulus-lean)
