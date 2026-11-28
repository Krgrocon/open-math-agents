# Practical values of powers minus one

For every $a\ge0$, the integer $m=3^{2^a}$ has $m^k-1$ practical simultaneously for every $1\le k\le2^a$. This proves Sun's infinitude conjecture for all positive bounds on $k$. The [proof](Proof.md) gives the factorization and its two inductions. The [Lean source](Theorem.lean) proves `PracticalPowerTowers.family` and `PracticalPowerTowers.infinitely_many`. [OEIS A294307](https://oeis.org/A294307)

Extract the ZIP into an empty directory and run:

```sh
lake exe cache get
python replay.py
```

The replay requires Python 3, Git, Elan and Lean 4.33.1. It checks the hashes, uses mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, checks explicit sample multiplication chains, and independently rebuilds the standalone theorem. Its axiom audit permits `propext`, `Classical.choice` and `Quot.sound`. To run only the sample check, use `python verify.py`.

The ZIP also contains the project proof, its original statement translated by **darealpandaboi**, and the result of running the project's official checker locally against that statement. [Statement PR #30281](https://github.com/lefttosolve2/open-math-agents/pull/30281)

## 한국어 안내

임의의 양의 정수 $n$에 대해, $k=1,\dots,n$인 모든 경우에 $m^k-1$이 실용수가 되는 $m$이 무한히 많습니다. $2^a\ge n$이 되도록 잡으면 $m=3^{2^a}$이 한 예입니다. 위의 두 명령으로 전체 증명을 Lean 커널에서 재현할 수 있습니다.
