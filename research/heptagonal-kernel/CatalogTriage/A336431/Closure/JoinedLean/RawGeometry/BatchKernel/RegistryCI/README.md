# Lean verification of 500 normalized windows

The final theorem is `HeptagonalBatch.Registry.bank_backed` in Lean 4.33.1. It connects the 500 normalized windows referenced by 1,247 physical pieces to their original mathematical certificates. The mathematical inputs have fingerprint `97572fa257e818866a54b28c52e3cd4e8a259a8e67c951e72af45e8a982e1cb2`. The complete dependency graph has 610 Lean files and uses only Lean's standard library.

The preparation stage recreates all 505 original aperture tapes and their Lean sources using the reconstruction program in [the signed earlier commit](https://github.com/Krgrocon/open-math-agents/tree/c108905904d8404a46fdb4b9f3138ad696b148be/research/heptagonal-kernel). It verifies both hashes for each window, regenerates the 50 data files and their 50 proofs and checks the source hashes against `registry-freeze.json`. Each shard recompiles the original Lean proofs used by its groups. The final job imports those objects and checks all 50 groups together. Every saved object is associated with its source, imported object hashes, kernel version and printed axioms.

## Independent replay

Use a Linux x86-64 host with Python 3.10+, a C compiler, and the official Lean 4.33.1 Linux release on PATH. The expected SHA-256 for the release tarball is `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. From the directory containing this README, run the commands below. The worker counts can be reduced to fit available memory.

```bash
python3 registry_ci.py prepare
for i in 0 1 2 3 4; do python3 registry_ci.py banks --shard "$i" --workers 3; done
for i in 0 1 2 3 4; do python3 registry_ci.py checks --shard "$i" --workers 2; done
python3 registry_ci.py join
```

To reuse a successful GitHub run, download its twelve artifacts (prepared, five bank shards, five registry-check shards and final), extract the enclosed ZIP files into `out/`, and run `python3 registry_ci.py restore`. This authenticates the packed contents and import dependencies against the freeze and writes the 610-module manifest to `out/registry-verdict.json`. The collection of file hashes in the final run artifact allows bytewise comparison. The theorem certifies the normalized geometry used by the finite proof. The physical interval argument uses additional arithmetic.
