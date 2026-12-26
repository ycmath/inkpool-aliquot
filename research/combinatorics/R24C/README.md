# R24C · Which observations must keep their identity?

[Korean paper](Balanced_Cuts_R24C_KO.pdf) · [Source](Balanced_Cuts_R24C_KO.tex) · [Decision](DECISION_KO.md) · [Failures](FAILURES_KO.csv)

A successful decision may need less information than a full observation table. The data needed to issue a first move can be insufficient for a whole route.

On the charged-half family of [R23A](https://github.com/ycmath/inkpool-aliquot/tree/a22efc85a70ac02147430cede23f819459eeedd0/research/combinatorics/R23A), keep the names of 32 points but hide their blocks. Read one threshold bit for each of 496 partial swaps. Then ask individual threshold-1 questions on charged cross-block pairs. Each row sends out the listed point and **receives** the next point. All queries are made at the starting assignment before executing a complete program.

| Goal | Adaptive worst case | Fixed worst case |
| --- | ---: | ---: |
| One optimal first move | 3 | 3 |
| One entire optimal route | 5 | 6 |
| Full second-threshold response | 6 | 8 |

The third target can still leave more than one Gram matrix. These are exact costs under the specified menu. The initial 496 comparisons are excluded. A path is a list of complete simple rotations on the charged half at minimum peak and then minimum width.

**Structure recovered from representative 27.** Exactly one of the 105 pairings of the eight remaining endpoints factors the responses into one true pair per link with four possible queries per link. The resulting graph is a square. Its 16 signatures are exactly four binary vertex choices. No two signatures share both a first move and an attainable common terminal across all completions.

**General theorem.** Given an unknown binary label on every vertex of a simple graph without isolates, each question tests one specified pattern on the endpoints of one edge. Deterministic exact identification requires n+c adaptive or 2n−ν fixed questions in the worst case. Here c counts components and ν is the maximum matching size. Pages 6–7 give proofs.

## Checks and proof supplements

- [BLIND_KO.md](BLIND_KO.md) covers the initial threshold, 840 representative pairs, cover ties, robustness and additional comparisons for the Gram matrix. Scripts are blind, choose, refine and policy.
- [ADAPTIVE_KO.md](ADAPTIVE_KO.md) describes the depth certificates and executable interface. Scripts are adaptive, fixed and factor.
- [MEMORY_KO.md](MEMORY_KO.md) treats fixed-length messages and errors in a separate [R23B](https://github.com/ycmath/inkpool-aliquot/tree/76dc11c939862ac7b5ba13856dff0ae7806985d6/research/combinatorics/R23B) cycle model. Scripts are memory_codes and identity_queries.

The hypotheses and the success criterion are specified externally. The finite designs were sought and checked on the same domain.

## Reproduction

Run `sh replay.sh` with Python 3.10+ and a POSIX shell. The script checks SHA256SUMS, creates a fresh output directory and compares each stdout file with [checks](checks) byte for byte. See [run_config.json](run_config.json) for the exact scope and seeds. The checks need no other branch. They do not formalize the proofs in Lean. No claim of priority or security is made.
