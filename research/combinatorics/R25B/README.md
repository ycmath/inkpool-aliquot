# R25B · Memory for future choices and information acquired by moving

[Nine-page Korean paper](Balanced_Cuts_R25B_KO.pdf) · [Source](Balanced_Cuts_R25B_KO.tex) · [Conflict proofs](OBSTRUCTION_KO.md) · [Terminal feedback](ONLINE_KO.md) · [Decision](DECISION_KO.md) · [Failure log](FAILURES_KO.csv)

## Two experiments

1. A writer has the full response. An executor receives a message and then learns which coordinates remain available. For independent permutations of orders at least three, the minimum number of messages is a minimum product over sets meeting all requests. The largest inclusion-minimal obstruction is a maximum sum over minimal requests. Pages 4–5 solve the inverse problem under joint budgets.
2. In the charged half of [R24C](https://github.com/ycmath/inkpool-aliquot/tree/5f12a5060140230da449a0a4cfb7f07d5dc7f96f/research/combinatorics/R24C), the executor can stop at zero cost. For representative 27, one legal first swap leaves four signatures. Their 668 possible terminal partitions split into four disjoint regions. Their adjacency and a simultaneous choice of feasible representatives give the exact execution cost for all 160 nonempty signature sets admitting a first swap.

| Additional pre-move comparisons | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| 27, adaptive questions, worst swaps | 5 | 3 | 2 | 2 |
| 27, fixed questions, worst swaps | 5 | 4 | 3 | 2 |
| All 28, adaptive questions, worst rotations | 5 | 4 | 4 | 4 |

These counts exclude 496 initial binary comparisons and count stopping feedback separately. Only whole simple rotations of the active half are used. The peak is minimized first and width second. This is a fixed observation and action model.

## Reproduction

Run `sh replay.sh` with Python 3.10+ and POSIX sh. It verifies the manifest, regenerates online_data.json in a fresh folder, then compares four outputs byte for byte. See [run configuration](run_config.json).

| Check | What it tests |
| --- | --- |
| obstruction.py | 155 maximal feasible route families, all minimal failures, exact message covers, structural recovery |
| contract.py | An independent check on small permutation products and all upward-closed request families in selected dimensions |
| online.py | Exact rational costs, terminal-feedback schedules, a stronger lower bound allowing full edge profiles after the first swap |
| square.py | All 16 first swaps, 668 terminal partitions per swap, admissible representatives and fixed/adaptive trade-offs |

The four source24 modules are byte-identical snapshots of the pinned R24C files, included for offline replay. Original orbit classification and continuous peak bounds use [R23A](https://github.com/ycmath/inkpool-aliquot/tree/a22efc85a70ac02147430cede23f819459eeedd0/research/combinatorics/R23A). The general theorems rely on the written proofs. No claim of formal verification, priority or security is made.
