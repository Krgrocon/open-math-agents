# Two practical complements in an infinite family of heptagonal intervals

For every integer `h ≥ 7`, put `s = 2^h`. Every positive integer `n` in the closed interval

    5 (80000s)² ≤ 2n ≤ 5 (80250s)²

has two distinct representations as a positive practical number plus a generalized heptagonal number. The heptagonal term is `H(k) = k(5k−3)/2` for an integer `k`. Both indices and both practical complements differ. This gives explicit infinite families within the first conjecture associated with OEIS A336431. [Original OEIS entry](https://oeis.org/A336431) · [Earlier full mathematical argument](https://github.com/Krgrocon/open-math-agents/blob/24a8614c6fd54840b4de8cfa526d47c783650bb3/research/oeis-a336431-both-conjectures/Theorem.md)

There are two independently checked Lean conclusions.

| Declaration | Range |
|---|---|
| `HeptagonalAnnulus.Joined.LaterCells.Oct8.physical` | Every integer from 1,048,576,000,000,000 through 1,055,139,840,000,000 inclusive |
| `HeptagonalAnnulus.Joined.LaterCells.Uniform.every_octave` | All the displayed intervals, with `h=j+7` for arbitrary natural `j` |

The first proof retains the congruences at three successive five-adic lifts. Its four checkpoints contain 2, 2, 4 and zero segments. The second projects the original two coordinates by `x ↦ floor(5x/2^j)`. This leaves five possible rounding offsets and four nonzero diagonal residues. Its corresponding checkpoints contain 20, 40, 160 and zero segments. Each proof derives a contradiction from the final empty set. The signed interval proof is described in [UniformArgument.md](UniformArgument.md).

## Reproduction

Unzip the archive into an empty directory. Python 3.10 or later is sufficient for the independent arithmetic check.

```sh
python replay.py --arithmetic-only
```

For the complete kernel replay, install the pinned Lean toolchain with elan. From the extracted directory, run the following commands.

```sh
lake exe cache get
python replay.py
```

The script checks the pinned package revisions, compiles the 67 local modules in a new temporary object directory, and inspects the axiom list of both final declarations. The archive contains their transitive research sources, all certificate data needed for these two results, a SHA-256 manifest, and the exact dependency lock. The pinned versions are Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Both public theorem sources were recompiled from an extracted archive with the recorded, pinned prerequisite objects. The independent interval arithmetic and the declared axioms have also been checked. A fresh compilation of all 67 local modules from an initially empty local object directory is in progress. Its evidence will be added to this research branch after completion. [Lean license](licenses/Lean-Apache-2.0.txt)

## 한국어 요약

모든 정수 `h ≥ 7`에 대해 위 닫힌 구간에 있는 각 정수는 양의 실용수와 일반화 칠각수의 합으로 서로 다르게 두 번 표현된다. `h=8`인 구간은 별도 유한 증명으로도 확인했다. 두 정리의 Lean 커널 검사에는 `propext`, `Classical.choice`, `Quot.sound`만 쓰였다. 압축을 푼 뒤 `python replay.py --arithmetic-only`를 실행하면 원래의 네 구간표와 압축 구간표를 각각 독립적인 정수 계산으로 대조한다.
