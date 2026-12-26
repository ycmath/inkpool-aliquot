# R24A · How many interventions identify a conservation law?

[Korean paper](Balanced_Cuts_R24A_KO.pdf) · [Source](Balanced_Cuts_R24A_KO.tex) · [Decision](DECISION_KO.md) · [Failures](FAILURES_KO.csv)

One snapshot of the signed supports of legal swaps identifies the grid, including its occupied cells, when capacities are at least two. A snapshot contains every legal pair swap at that assignment. Each actual swap is followed by another complete snapshot.

- With c components in the graph of executed swaps, the apparent linear laws have dimension m + n − 1 + binom(c−1, 2). Exactly m−2 interventions suffice and are necessary to remove the extra directions.
- The nonnegative cone has m + n + c max(0, 2^(c−1)−2) extreme rays. At eight rows and 32 columns, the counts fall from 1,048 to 40 after six well-chosen swaps.
- [Separate erasure experiment](RECONSTRUCTION_KO.md) uses all signed rectangles at an interior point. In an 8 by 32 grid it takes 217 targeted erasures to lose rank but 403 for grid ambiguity.

The continuous erasure proof assumes m ≥ 4 and n ≥ 2m−1. The decoder handles erasures. The substitution result in the appendix concerns uniqueness alone.

`active.py` verifies the scrambled row and column reconstruction, ranks, cone generators and a small history sweep. `recover.py` checks explicit examples near the erasure boundaries. General claims rely on the mathematical proofs.

## Reproduction

Run `sh replay.sh` with Python 3.10+ and a POSIX shell. The script checks SHA256SUMS, creates a fresh output directory and compares each stdout file with [checks](checks) byte for byte. See [run_config.json](run_config.json) for the exact scope and seeds. The checks need no other branch. They do not formalize the proofs in Lean. No claim of priority or security is made.
