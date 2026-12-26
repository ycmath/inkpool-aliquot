# R23B · Inferring an operation from a cost budget

[11-page Korean paper](Balanced_Cuts_R23B_KO.pdf) · [Source](Balanced_Cuts_R23B_KO.tex) · [Decision](DECISION_KO.md) · [Failures](FAILURES_KO.csv)

## Main result

Start with a real assignment polytope, unit columns and integral row capacities. Width counts rows containing fractional entries. With a continuous concave cost, exact minimax connectivity at fixed width reduces to simple rotations of that length or less, priced by the peak on each full edge. The paper gives a path and cut characterization in both directions. The unrestricted convex-complement connectivity result appears in [Gorban, Propositions 2.3–2.4](https://arxiv.org/abs/1201.6315).

For the sign family on pages 4–7 the input Gram matrix and initial blocks determine a simple even graph. Write g for its shortest cycle length, B for the squared sign dimension and δ for the difference between a diagonal and a same-color off-diagonal entry in the shifted Gram matrix. All transfers are allowed. In units of **16 times the original cost increase**, the exact barrier at width r is

- (B + (r−2)δ)² / (rB) for 2 ≤ r < g
- gδ² / B for r ≥ g.

The optimum requires exactly g simultaneously open blocks. The proof includes an explicit operation and a completion schedule, stability under small Gram perturbations, and a limitation of reconstruction from anonymous local observations. Two disjoint squares and one octagon have identical anonymous observations on up to three blocks and require widths four and eight.

This is a variable-dimension family of distinct sign words, retaining block capacity four and unweighted pair features. It does not impose the fixed 128-row table, the full six-sign alphabet or any higher-moment floor. In particular the general graph theorem does not imply unbounded width in that fixed problem.

## Replay

Run `sh replay.sh` with Python 3.10+ and a POSIX shell. The script checks the manifest and compares outputs in a fresh directory against [checks](checks) byte for byte. See [run_config.json](run_config.json). No other PR is required.

| Check | Evidence |
| --- | --- |
| girth.py | Recover the graph from raw words, construct paths and verify the unrestricted first rotations |
| spectrum.py | Construct and price schedules at 98 width settings on 12 graphs |
| minimax.py | Exact generic path and cut search on the triangle and square without using the formula in the search |
| decks.py | Compare eight pairs of anonymous restriction multisets |
| stable.py | Flip a sign after repetition, re-evaluate every first rotation, then verify the selected path |

The general algorithm can require exponentially many states. It assumes exact Gram data, unit columns, unrestricted transfers and row-permutation-invariant targets. The optional label quotient also requires a target invariant under within-class permutations. The graph construction is a separate direct method for the specified family. These are mathematical proofs with finite checks. No formal verification, literature priority or security claim is made.

To typeset, run XeLaTeX twice in a new directory with xetexko, Lato and Noto Sans CJK KR. Replay verifies the PDF digest without rebuilding it.
