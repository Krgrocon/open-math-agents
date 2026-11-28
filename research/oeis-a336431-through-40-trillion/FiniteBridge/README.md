# Two heptagonal representations through 752,073,813,481

Every integer from 10,000,000,001 through 752,073,813,481 has at least
two distinct signed integers `k` for which `n − k(5k−3)/2` is positive
and practical. The upper endpoint is the lower previously verified bound
of 10 billion plus one full period of the ten quadratic tests, 742,073,813,481.
Together with the existing finite enumeration, exactly the 39 integers
listed by Sun have unique representations up to this endpoint.
[Ten-prime theorem and finite enumeration](https://github.com/Krgrocon/open-math-agents/blob/d3ca56a93cb57f2161e1137446ab4c28d4bce9a7/research/oeis-a336431-ten-prime-classes/README.md)

The ten-prime theorem supplies both representations if `40n+9` is
a square modulo any of 3, 7, 11, 13, 17, 19, 23, 29, 31 and 37.
Enumerating the complementary residues recursively gives each input once.
At each stage, exactly the candidates `r+jM`, with `0 ≤ j < p`, extend
the previous unique representative `r` modulo the partial product `M`.
CRT predicts exactly 269,438,400 complementary integers in one period,
and both runs reach that count.

For each interval choose a fixed power of two `q`. Make a table of
the multipliers `m=uv` with `1 ≤ u ≤ 2q` and `u ≤ v ≤ 2qu`. The practical
multiplier theorem applied first to `q` and then to `qu` proves that each
marked `qm` is practical. Sort the signed heptagonal values into buckets
by residue modulo `q`. Two distinct values strictly below `n` in its
bucket, each with marked `(n−G(k))/q`, give two representations.
The polynomial is injective on the integers. Its values increase in the
enumeration order `0,1,−1,2,−2,…`. For unresolved inputs, trial division
applies the Stewart–Sierpiński criterion to the positive complements in
that order until two distinct witnesses are found. A deficit aborts the
verification. [Practical multiplier theorem, Lemma 2.1](https://arxiv.org/pdf/1809.01532#page=3)

Compile and run with a C11 compiler and Python 3.11 or later.

```sh
cc -O3 -std=c11 wheel.c -o wheel
python replay.py --binary ./wheel --record repeat.json
python replay.py --binary ./wheel --alternative --record second.json
```

The runs traverse residue classes in different orders, and the second
doubles each power of two used for the practical-number certificates.
Their complementary counts and sums modulo 2⁶⁴ agree in each of the
three subintervals. The direct run used trial division for 6 integers,
and the alternate run used it for 11,360.
