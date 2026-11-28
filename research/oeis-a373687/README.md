# Every positive integer is practical plus two ordinary pentagonal numbers

The theorem supplies a positive practical number \(m\) and nonnegative integers \(k,j\) for every positive \(n\), with \(n=m+k(3k-1)/2+j(3j-1)/2\). The Lean definition of practical means that every natural number up to \(m\) is the sum of a subset of the distinct positive divisors of \(m\).

The stated conjecture and the earlier sufficiently-large result are credited in [Proof.md](Proof.md). The ordinary pentagonal numbers include zero. [Theorem.lean](Theorem.lean) gives the full quantifiers and the definition of the summands. [PracticalComplements/Defs.lean](PracticalComplements/Defs.lean) gives the practical-number predicate.

## Replay the finite computation

Extract the complete archive into a new directory. In that directory, run the following with Python 3.10 or later.

~~~sh
python replay.py --arithmetic-only
~~~

The standard-library script compares every entry in [certificate.json](certificate.json) with the output of [verify.py](verify.py), checks the small congruences, and verifies the file hashes. It checks all positive integers through 3,500,000 by bitsets and reconstructs nine interval certificates for square signature 1 and eleven for square signature 4.

## Replay the full theorem

Install Git, Python and [elan](https://github.com/leanprover/elan). In the extracted directory, run the commands below. The initial dependency download requires network access and disk space for mathlib's compiled cache.

~~~sh
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python replay.py
~~~

The project pins mathlib to commit 0df444a360eaa60ab8c11dca51a86af692955474 and includes its dependency lock. The replay checks every dependency's actual Git revision, builds the included mathematical sources in dependency order into a fresh temporary directory, and checks the axiom report for PracticalPentagonal.all_positive. The expected axioms are propext, Classical.choice and Quot.sound. [proof-manifest.json](proof-manifest.json) records the module order and dependency pins.

With an existing Lake project containing the exact same compiled mathlib and transitive dependency checkouts, the following is an offline alternative.

~~~sh
python replay.py --cache-project /path/to/lake-project --lean /path/to/pinned/bin/lean
~~~

The JSON in [verification.json](verification.json) records the archived source hashes checked in a separate temporary directory. [SHA256SUMS.txt](SHA256SUMS.txt) covers each file in this distribution other than the checksum list itself.
