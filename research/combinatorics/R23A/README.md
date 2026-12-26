# R23A · How many blocks must be open at once?

[12-page Korean paper](Balanced_Cuts_R23A_KO.pdf) · [Source](Balanced_Cuts_R23A_KO.tex) · [Decision](DECISION_KO.md) · [Failures](FAILURES_KO.csv)

The model is the fixed 128-row sign table with four-wise uniformity and zero sixth moment of the six new signs. A block is open when some folded point is split between it and another block. Width is the largest number of simultaneously open blocks on a continuous path.

## Results

- **A fixed positive higher-order sum.** From A at cost 4 to cost 0, the exact peak is 49/10 at width two, 14/3 at width three and 9/2 at every larger width. Every optimal path passes through the specified quarter rotation. All three values can be reached with the higher-order sum fixed at 2.
- **A finite classification.** Among integral starts of cost at most 4 with positive higher-order sum and at least four positive-cost blocks, 288 of 4,528 normalized partitions need width four. The two orbits give 10,450,944,000 labelled assignments. The other 4,240 partitions attain the optimum with width two. A directed demand graph identifies exactly the exceptional class. Its shortest swaps fail in 816 cases.
- **Widths four to eight.** For each k in this range there is a start with exact peak 2k−2+1/(2 min(r,k)) at width r, for 2 ≤ r ≤ 8. At k ≥ 5 these particular starts force the higher-order sum to vanish.
- **Motion versus open blocks.** In A, allow four or more open blocks and at most p moving blocks on each of N intervals. For p = 2 or 3 the least possible excess above 9/2 is of order N⁻². Infinitely many switches permit a continuously differentiable optimum with at most two nonzero block velocities at any instant.

## Verification

Run `sh replay.sh` with Python 3.10+ and a POSIX shell. The script checks the manifest, writes to a new directory and compares six outputs against [checks](checks) byte for byte. See [run_config.json](run_config.json). No other PR is required.

| Check | Purpose |
| --- | --- |
| four.py | Rank, support, exact covers, all 28 orbits, exterior bounds and actual paths |
| demand.py | Graph criterion and the 816 failures |
| arity.py | 80,320 ordered block cycles up to rotation and 25 upper paths |
| infer.py | Derive the winning rotations from the seven full partitions by subset dynamic programming |
| moments.py | Compute raw moments for 191 inputs on 94 segments of 31 paths |
| switching.py | Verify the competitor gap, finite staircases and selected layers of the infinite construction |

In four.py and demand.py the owner of each listed point **receives** the next point. In arity.py and infer.py each point **goes to** the next owner. Reversing the list changes conventions. The raw checks apply this conversion.

[R20](https://github.com/ycmath/inkpool-aliquot/tree/cbe6c05a11a2f4cf86f30e88caa3af25387d6ac7/research/combinatorics/R20) supplies the sign table. [R22B](https://github.com/ycmath/inkpool-aliquot/tree/1706c84663fcbe13a2030111f589babb97421768/research/combinatorics/R22B) studied completed swaps at cost 3. The new width bounds allow overlapping fractional moves. The manuscript gives the continuous proofs. The checks use exact arithmetic and do not constitute a formal proof. No security or priority claim is made.

To typeset, run XeLaTeX twice in a new directory with xetexko, Lato and Noto Sans CJK KR. The replay checks the supplied PDF digest without rebuilding it.
