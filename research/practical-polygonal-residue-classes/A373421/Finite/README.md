# Practical and polygonal sums through 10,000,000,000

Every bound in this report is inclusive. The five ordinary searches found no exception above the proposed largest one.

| OEIS sequence | Polygonal order | Number of exceptions | Largest exception | Remainders independently ruled out |
| --- | ---: | ---: | ---: | ---: |
| [A373421](https://oeis.org/A373421) | 5 | 13 | 2,671 | 206 |
| [A373611](https://oeis.org/A373611) | 9 | 186 | 325,808 | 8,896 |
| [A373615](https://oeis.org/A373615) | 11 | 68 | 105,712 | 1,230 |
| [A373617](https://oeis.org/A373617) | 14 | 79 | 106,878 | 1,584 |
| [A373633](https://oeis.org/A373633) | 15 | 767 | 1,486,748 | 54,970 |

The pentagonal exceptions are 10, 15, 22, 27, 103, 114, 186, 244, 494, 619, 1154, 1854 and 2671. The largest pentagonal index ever needed for a first representation in the interval was 1275. The JSON files give the complete lists for all five orders.

For [A336431, Conjecture 1](https://oeis.org/A336431), every integer in the interval had a representation as a positive practical number plus a generalized heptagonal number. Exactly the 39 integers in Sun's list had one representation, with the last at \(5591=2752+P_7(34)\). All larger integers in the interval had at least two distinct representations. The signed index and the practical summand of each singleton appear in the A336431 results file.

## Previous computations

Somu and Tran, Section 5, Table 1, count ordinary polygonal exceptions below \(10^8\). The authors' notebook sets its bound to \(10^8\). Its counts and maxima for the five orders match the table above. I found no higher published A373421 bound in the authors' repository, OEIS, or the A373421 pull requests indexed by the project at the time of this computation. The project's nested reduction describes a separate finite Lean certificate up to 98,000. Sun's A336431 entry reports positivity through \(5 \cdot 10^7\). These computations leave the universal conjectures open. [Somu and Tran, 2024](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf) · [Authors' notebook](https://github.com/ducvktran/On-Sums-of-Practical-Numbers-and-Polygonal-Numbers/blob/6cab3d7828d82951366a1d647000d29da381bac7/practical_one_polygonal_sum.ipynb) · [OMA nested reduction](https://github.com/lefttosolve2/open-math-agents/pull/26968)

## How to reproduce

Use Python 3.11 or later and a C11 compiler. The checks need no third-party Python packages. On Linux or macOS, the scripts choose an available compiler, or use the executable named by `CC`. On Windows, specify the directory of an existing Windows Lean toolchain with `A373421_LEAN_TOOLCHAIN` to use its bundled Clang. The largest run uses about 1.25 GB for its bitmap and temporarily writes an equally large file. All computations use one C thread.

```sh
sha256sum -c SHA256SUMS
python3 replay.py 1000000000
python3 replay.py 10000000000
python3 polygonal_replay.py
python3 heptagonal_replay.py
```

The `result-*.json` files are deterministic. The `run-*.json` files report host-specific timings and are rewritten by replay. The independent polygonal scan reconstructs its input and requires its SHA-256 to equal the recorded value before testing any sums. Every temporary bitmap is removed after verification. Through \(10^{10}\), the complete practical bitmap contains **582,798,892** set bits, matching the published independent count. [OEIS A322257](https://oeis.org/A322257)

| Inclusive bound | Practical numbers | Bitmap bytes | SHA-256 of all bitmap bytes |
| ---: | ---: | ---: | --- |
| \(10^9\) | 64,782,731 | 125,000,008 | e9926f76e6e7e567e348cc2186711b6fcfe822414f75e046fdff78ee8abaa929 |
| \(10^{10}\) | 582,798,892 | 1,250,000,008 | 572c2a3e99efee51d1d97f272ed140b5d16c1947b26651f3449a6775c29a98b5 |

## Correctness

1. By the Stewart–Sierpiński characterization, 1 is practical. A nonempty ascending prime factorization is practical precisely when each successive prime \(p\) is at most \(1+\sigma(v)\) for the product \(v\) of its preceding prime powers. `pentagonal.c` visits 1, then all admissible new primes and all positive exponents within the size bound. Unique factorization makes the visits disjoint and the characterization makes them exhaustive. To bound its prime sieve, the program uses \(\sigma(v)/v\le\sum_{i\le v}1/i\le1+\lceil\log_2 v\rceil\le35\) for \(v\le10^{10}\). Thus \(p\le36v\) and \(pv\le N\), implying \(p^2\le36N\). All arithmetic fits in 64 unsigned bits. [Stewart, *Sums of distinct divisors*](https://doi.org/10.2307/2372651) · [Somu and Tran](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf)
2. The bitmap encodes positive practical \(v\) at bit \(v\bmod 8\) of byte \(\lfloor v/8\rfloor\), least significant bit first. Trailing padding completes a 64-bit word. Bit zero is clear. Adding an ordinary \(s\)-gonal number \(P_s(k)=k((s-2)k-(s-4))/2\) shifts this set of bits by \(P_s(k)\). Each covered bit therefore supplies a representation. The first verifier uses shifts for \(0\le k<192\). The one in `polygonal.c` computes source positions directly and builds polygonal values from their first differences. It tests \(0\le k<320\). Each verifier tries all remaining \(k\) with \(P_s(k)<n\) on every unresolved integer. Larger values cannot have a positive practical remainder. Masking the first and last words excludes zero and positions beyond the inclusive endpoint.
3. For generalized heptagonal sums, the indices \(0,1,-1,2,-2,\ldots\) produce distinct, strictly increasing values. On each word, `heptagonal.c` maintains both whether each position has been seen and whether it still needs a second witness. A new shifted practical set removes a position from the latter precisely if it intersects a previously seen witness. All unresolved positions are checked individually to a second witness or the last possible index.
4. Independent Python trial division reconstructs all prefix bitmap bits through 100,000 and 5,000 fixed-seed samples throughout each primary run. For every ordinary exception, an independent direct formula enumerates every positive remainder and tests its prime factorization from scratch. For the thirteen pentagonal exceptions, a further verifier uses the original subset-sum definition on all 206 possible remainders. The generalized checker likewise reconstructs the full representation list for every singleton and compares it with Sun's stated list.
