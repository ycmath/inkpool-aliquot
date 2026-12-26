# R21 · Changing one optimal path into another

[Read the Korean manuscript](Balanced_Cuts_R21_KO.pdf) · [TeX](Balanced_Cuts_R21_KO.tex) · [Decision memo](DECISION_KO.md) · [Failed arguments and repairs](FAILURES_KO.csv)

For a fixed 128-row table, impose four-wise uniformity, zero sixth moment of the six new signs and a pair cost of at most three. Fix one of the tight allocations and choose two distinct balanced words. Each word specifies an optimal path with the same two endpoints, as in R20 p. 17. An endpoint-preserving homotopy between the paths can retain **exactly 128/137** of the optimal path floor, even when every intermediate real conditional law is allowed. The earlier bounds were 128/137 and 8000/8001.

## Proof map

1. Pages 2–6 explain how removing the minimum common mass leaves a row missing a particular atom. Giving this row weight −15 and the others weight 1 cancels a pair polynomial in the average. The residual ratio is strictly below 7/8.
2. Pages 7–8 recover a continuous direction and force a crossing of a tilted hyperplane. A circle-valued map excludes detours via a different maximum pair. The construction uses the R20 path family.
3. Pages 9–12 split off the suspension of a cubical complex and distinguish the resulting integral homology classes from different labelled maximum pairs. At 128/137 the first graph contributes 170,171 independent two-dimensional classes per pair. At 7/8 the indicated classes die and 241,669 independent three-dimensional classes appear per pair. These are split lower bounds for the full space. The count on page 12 keeps all labels.
4. [A second estimate](ALTERNATIVE_KO.md) gives the same first threshold by projecting the output. Its residual ratio of 8/9 does not reach 7/8. Both computations share the definitions in [coordinates.py](coordinates.py).

The mathematical inputs are pinned to [R20](https://github.com/ycmath/inkpool-aliquot/blob/cbe6c05a11a2f4cf86f30e88caa3af25387d6ac7/research/combinatorics/R20/Balanced_Cuts_R20_KO.pdf) and the [corrected R19 appendix](https://github.com/ycmath/inkpool-aliquot/tree/cbe6c05a11a2f4cf86f30e88caa3af25387d6ac7/research/combinatorics/R20/Balanced_Cuts_R19) in [PR #5](https://github.com/ycmath/inkpool-aliquot/pull/5). Use the R20 formulas on pp. 2–12 and the uniqueness argument on p. 15. The replay below has no runtime dependency on that branch.

## Run the finite checks

From this directory, use Python 3.10 or later and a POSIX shell with mktemp and cmp.

```sh
sh replay.sh
```

The script verifies SHA256SUMS, creates a new output directory, then byte-compares the results of five deterministic checks with [checks](checks). An optional path must be new. Paths are resolved from this directory. The [configuration](run_config.json) distinguishes exploratory numerical searches from exact rational verification. The homotopies and homology arguments are paper proofs. No new Lean build, cryptographic claim or claim of priority is made.

To typeset locally, run XeLaTeX twice on the TeX source in a separate directory with xetexko, Lato and Noto Sans CJK KR installed. The replay checks the supplied PDF digest and does not re-typeset it.

