# Sources and attribution

Duc Van Khanh Tran recorded the all-positive assertion in [OEIS A373687](https://oeis.org/A373687). The entry attributes the conjecture to Sai Teja Somu and Duc Van Khanh Tran. Their [On Sums of Practical Numbers and Polygonal Numbers](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf), Journal of Integer Sequences 27 (2024), proves the sufficiently-large result in Theorem 2.

The three PracticalComplements modules are the contributor's earlier formalization of practical numbers, including a subset-sum argument for the Stewart–Sierpiński criterion. Its [published A321152 proof source](https://github.com/Krgrocon/open-math-agents/blob/e7bb5d50da984f375ee261bb7596190f9fa6e57a/proofs/oeis-a321152.lean) and [earlier Coleman reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5541) give the provenance. Existing source comments are retained.

Lean and mathlib are external dependencies fetched from their own repositories. The distribution contains the full local proof source, an arithmetic verifier, and the project configuration. See the upstream [Lean license](https://github.com/leanprover/lean4/blob/v4.33.1/LICENSE) and [mathlib license](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE) for those projects' terms.
