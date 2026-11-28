# A finite prime-pair theorem for OEIS A237721

For every integer R from 131072 through 281474976972799 there are integers b and primes p < q with 9b³ ≤ R, q ≤ R and R ≤ p+2b². The Lean 4.35.0 kernel verified this theorem unconditionally across 460,277 intervals and 920,554 prime occurrences. The root declaration uses propext, Classical.choice and Quot.sound.

The formal theorem proves hypothesis H2 of [the submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/24262). In this environment H1, Schoenfeld's sharp bound for the Chebyshev function, implies the entire original statement. The official project uses Lean 4.33.1. The 4.35 finite certificate and the project's score are recorded separately.

The [complete standalone archive](https://github.com/Krgrocon/open-math-agents/releases/download/oeis-a237721-finite-9fcf0fda7bf3/quartic-prime-net-lean.zip) contains 101 Lean modules, per-module checker receipts, the pinned project and a serial replay script. SHA-256 is in archive-sha256.txt. The paper gives the [mathematical construction and an independent arithmetic verifier](https://github.com/Krgrocon/open-math-agents/tree/752026c48008551791938c6b510528d615ac7010/research/oeis-a237721).
