# A Lean proof of Somu and Tran’s Conjecture 14

Every positive integer is a positive practical number plus two ordinary polygonal numbers of any one of the orders 4, 5, 6, 7, 8 and 10. The two indices are nonnegative integers. The [combined Lean theorem](Theorem.lean) quantifies over all six orders. The [mathematical proof](https://github.com/Krgrocon/open-math-agents/blob/9caf4503586d610e2af590fb15c7db268e52a27c/research/somu-tran-conjecture-14/Proof.md) explains the interval constructions and provides independent arithmetic verification for all six finite starts.

The [complete Lean project](somu-tran-six-orders-lean.zip) contains the source dependencies, exact version pins and replay program. A fresh extraction compiled in Lean 4.33.1. Its final axiom audit lists propext, Classical.choice and Quot.sound. See the [complete replay log](archive-replay.log), [verification record](verification.json) and [related prior work](PriorWork.md).

Archive SHA-256 digest is c2cc6dcc48a8d5f48c54e2fd7bf8eaf6f7c02118f536d4140092ab9563aa0d2e.
