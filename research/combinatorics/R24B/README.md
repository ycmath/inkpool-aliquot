# R24B · Recovering point names from anonymous swap buttons

[Korean paper](Balanced_Cuts_R24B_KO.pdf) · [Source](Balanced_Cuts_R24B_KO.tex) · [Decision](DECISION_KO.md) · [Failures](FAILURES_KO.csv)

At a fixed integral assignment of the folded 6-cube, persistent swap IDs and scalar costs are available. No endpoint or block names are supplied. The observations are at the initial assignment, a swap midpoint, a swap endpoint or the midpoint of two endpoints.

- Keep just the longest swaps and three kinds of interaction. These data recover the 32 named stars and eight rows. At most two labelled Gram completions remain.
- All genuine ambiguities flip all eight internal matchings. One further binary choice is necessary in the worst case for the Gram matrix. Every ambiguous record admits a common optimal width-two schedule. Its peak is 65/4 or 82/5. Lengths 8 and 14 are witnesses only.
- For the seven designated starts in [R23A](https://github.com/ycmath/inkpool-aliquot/tree/a22efc85a70ac02147430cede23f819459eeedd0/research/combinatorics/R23A), the recovered geometry produces optimal rotations of lengths 4 through 8. Points are identified by pairs of original buttons. Each point goes to the **next** owner's row.

| Script | Scope |
| --- | --- |
| blind.py | Richer signed protocol, all original button endpoints, ten exact fixtures |
| anchors.py | Signed long-swap interactions only, rounding tests at alternating errors of magnitude 127/8192 |
| ternary.py | Three-symbol reconstruction and folded-geometry test |
| switch.py | Exhaustion of two normalized first switches and common routes replayed against both completions |
| compose.py | Ternary decoder followed by first-rotation inference on seven starts, then direct vector verification |

The universal decision procedure uses [R23B](https://github.com/ycmath/inkpool-aliquot/tree/76dc11c939862ac7b5ba13856dff0ae7806985d6/research/combinatorics/R23B). The general state graph was not enumerated. The actuator must track reference-frame points and support the requested rotations. The probes have no extra moment constraint.

## Reproduction

Run `sh replay.sh` with Python 3.10+ and a POSIX shell. The script checks SHA256SUMS, creates a fresh output directory and compares each stdout file with [checks](checks) byte for byte. See [run_config.json](run_config.json) for the exact scope and seeds. The checks need no other branch. They do not formalize the proofs in Lean. No claim of priority or security is made.
