# A practical number plus half a practical number

Zhi-Wei Sun conjectured that every integer $n>4$ can be written as $p+q/2$, where $p$ and $q$ are practical numbers strictly smaller than $n$. The standalone Lean theorem `SunHalfPractical.all` proves the statement, including positivity of both summands. [Sun's Remark 4.26(a), page 21](https://arxiv.org/pdf/1211.1588v26#page=21) · [OEIS A214841](https://oeis.org/A214841)

The [mathematical proof](Proof.md) constructs two practical multiples with a Chinese remainder calculation. The six initial intervals scale to cover every integer from 9,601 onwards. The [independent finite check](verify.py) recovers all 9,596 witnesses from the divisor-subset definition. The [Lean proof](Theorem.lean) derives the practical-number criteria it needs and checks its own separate finite certificate in the kernel.

## Reproduce the proof

Extract the ZIP into an empty directory. With Python 3, Git, Elan and the Lean toolchain named in `lean-toolchain`, run the following commands there.

```sh
lake exe cache get
python replay.py
```

The project pins Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The replay checks the source hashes and dependency revisions, runs the independent arithmetic verifier, builds the one-file proof in an empty object directory, and checks the theorem's axiom report. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

For just the finite verification, run `python verify.py`. To construct witnesses for a particular input, run `python construct_witness.py 1000000007`. This returns $p=982108160$ and $q=35783694$. The file `proofs/oeis-a214841.lean` is the companion project submission written against the frozen `OMAStatements.S_oeis_a214841.main` statement. Its statement translation and its official local verdict are included. The independent mathematical theorem can be checked using Mathlib alone.

## 한국어 안내

쑨즈웨이의 추측은 모든 정수 $n>4$가 $n=p+q/2$로 표현되며, 실용수 $p,q$는 모두 $n$보다 작다는 명제입니다. 증명은 $n\ge9601$에서 여섯 개의 시작 구간과 중국인의 나머지 정리로 두 수를 구성합니다. $5\le n\le9600$의 모든 경우는 Lean 커널이 확인합니다. 위 두 명령으로 전체 증명과 독립적인 유한 검산을 재현할 수 있습니다.
