# R22B · When a three-cycle beats every sequence of completed swaps

[11-page Korean paper](Balanced_Cuts_R22B_KO.pdf) · [Source](Balanced_Cuts_R22B_KO.tex) · [Classification and higher floors](ISLANDS_KO.md) · [Decision](DECISION_KO.md) · [Failed arguments](FAILURES_KO.csv)

## Results

For one fixed 128-row table, start at an integral assignment of pair cost three with positive higher-order sum. Retain four-wise uniformity and zero sixth moment of the six new signs.

1. Exactly 59,802,624,000 labelled starting assignments occur. Each gives a separate component of the cost-three sublevel with the homotopy type of a 15-sphere for every positive absolute floor up to 2/19. This is a count of these integral components only.
2. Page 6 classifies the exact barrier to pair cost zero. In 576 of 1,648 normalized half-cube partitions, general paths reach 27/8 while paths completing one swap at a time require 17/5. Both preserve the starting higher-order sum. Every minimizer in these cases passes through a quarter of a minimizing three-cycle.
3. At all positive absolute floors up to 9/1250, these spheres can be contracted strictly before the first connection to the cost-zero set. Pages 9–10 reduce the exact death threshold for sufficiently small floors to a finite minimum. The vertices of that auxiliary polytope and the leading numerical constant have not been computed.

## Proof and checks

[R20, pages 2–3](https://github.com/ycmath/inkpool-aliquot/blob/cbe6c05a11a2f4cf86f30e88caa3af25387d6ac7/research/combinatorics/R20/Balanced_Cuts_R20_KO.pdf) supplies the sign table and moment identities. The classification and the barrier argument are independent of the R22A certificate.

- islands.py checks the shape and rank restrictions and both half-cube counts.
- escape.py proves the finite inequalities needed by the analytic lower bound and reconstructs labelled upper witnesses. A graph search is used only to find upper witnesses. The direct arguments for real paths are on pages 5–7.
- fill.py checks the strict upper bound from the opposite half. The 720 targets per representative are all ordered partitions into four squares of that half.
- moments.py checks seven explicit laws using the raw 21-bit words, independently of the compressed moment formula.

## Replay

Run `sh replay.sh` in this directory using Python 3.10 or later and a POSIX shell with cmp and mktemp. The manifest is checked first. A fresh output directory is printed. The script compares each result with [checks](checks) byte for byte. No other branch is required. See [the configuration](run_config.json) for the scope, arithmetic, discovery methods and output paths.

Use XeLaTeX twice in a separate build directory with xetexko, Lato and Noto Sans CJK KR for the source. The replay verifies the supplied PDF digest. It does not typeset the manuscript. The topological arguments are written proofs. No formal proof, priority or cryptographic claim is made.

