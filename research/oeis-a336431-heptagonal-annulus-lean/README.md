# Two different practical complements for generalized heptagonal numbers

Put $G(k)=k(5k-3)/2$ for a signed integer $k$. If $M=2^A5^B$ with $A\ge10$ and $B\ge4$, every integer $n$ in the closed interval

$$
\tfrac52(1.002M)^2\le n\le\tfrac52(1.003M)^2
$$

has two representations $n=t+G(x)=u+G(y)$ with $t,u$ different positive practical integers and $x,y$ different signed indices. The proof lifts an even root and an odd root modulo $2M$, then chooses either $M$ or $M/2$ as a practical divisor of each remainder. [Lean theorem](CatalogTriage/A336431/Closure/Lean/AnnulusRoots.lean) · [Divisor-sum inequalities](CatalogTriage/A336431/Closure/Lean/AnnulusCore.lean)

This archive formalizes the annulus step in the published proof of logarithmic growth of the representation count. The original conjecture also specifies exactly 39 singleton values. [Signed mathematical argument](https://github.com/Krgrocon/open-math-agents/blob/a854134d999ea49c26c78c5f42876e9da6d3dfbe/research/oeis-a336431-heptagonal-multiplicity/Annulus.md) · [Sun's original conjecture](https://oeis.org/A336431)

## Replay

Install Python 3, Git and Elan. Extract the archive into an empty directory and run the following commands from its root.

```sh
lake exe cache get
python replay.py
```

The first command obtains the pinned mathlib cache. The second checks SHA‑256 file hashes, constructs 350 integer witnesses, verifies the Lean and dependency versions, and compiles all project sources in dependency order into a new temporary object directory. It checks the axioms printed by the kernel for both representation theorems.

With an existing cache at exactly the bundled pins, run `python replay.py --cache-project PATH --lean PATH/TO/lean` instead. The archive contains all six project sources, the Lake lockfile and the replay scripts. Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` are required. [Proof manifest](proof-manifest.json) · [Arithmetic examples](examples.py)
