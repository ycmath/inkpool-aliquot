# R22A · Recovering the full separating locus

For one fixed 128-row table, impose four-wise uniformity, zero sixth moment on the six additional signs and pair cost at most three. Let the minimum higher-order sum be a fraction λ of the optimal path floor in R20.

[10-page Korean paper](Balanced_Cuts_R22A_KO.pdf) · [Source](Balanced_Cuts_R22A_KO.tex) · [Decision](DECISION_KO.md) · [Failed arguments](FAILURES_KO.csv)

## What is determined

- For **161/200 ≤ λ ≤ 1**, only the 20 attaining completions out of the 84 normalized choices can occur on the separating locus. Each labelled maximum pair has a fiberwise strong deformation retraction onto the fixed-allocation direction space. The deformation preserves the direction, never decreases the higher-order sum, and composes by multiplying remaining time fractions.
- A direct chord fails even above 98% of the optimal floor. The repair interpolates normalized observations and the slack in reciprocal cost.
- Page 7 gives the reduced integral homology at all 12 levels. Pages 9–10 split the part contributed by the separating locus from the groups of the two closed sides. At 199/246 a new rank of 1,103,675 in degree four is contributed per labelled pair. The two sides can carry additional topology.
- The threshold 161/200 is a certified cutoff. We do not claim it is sharp.

## Proof dependencies

[R20](https://github.com/ycmath/inkpool-aliquot/blob/cbe6c05a11a2f4cf86f30e88caa3af25387d6ac7/research/combinatorics/R20/Balanced_Cuts_R20_KO.pdf) supplies the base table, moment identities, maximum-pair classification and projected price estimate. [R21](https://github.com/ycmath/inkpool-aliquot/blob/ac378bc243d45503d82c25820cf35ac5a87af085/research/combinatorics/R21/Balanced_Cuts_R21_KO.pdf) supplies the initial output expansion, the common-mass method, symmetry count and path templates. The coordinate module here matches R21 byte for byte. The new shift in joint.py starts from **unshifted** D. It replaces the R21 shift. The proof uses the standard compatible triangulation and gluing results cited on page 10.

## Replay

Run `sh replay.sh` in this directory using Python 3.10 or later and a POSIX shell with cmp and mktemp. The manifest is checked first. A fresh output directory is printed. The script compares each result with [checks](checks) byte for byte. No other branch is required. See [the configuration](run_config.json) for the scope, arithmetic, discovery methods and output paths.

Use XeLaTeX twice in a separate build directory with xetexko, Lato and Noto Sans CJK KR for the source. The replay verifies the supplied PDF digest. It does not typeset the manuscript. The topological arguments are written proofs. No formal proof, priority or cryptographic claim is made.

