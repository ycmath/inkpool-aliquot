# Balanced cuts, R7

**Author review copy, 24 December 2026.** The 12-page English manuscript is Balanced_Cuts_R7.pdf. Its editable source is Balanced_Cuts_R7.tex. Balanced_Cuts_R7_KO.md explains the construction, the two signs, the real-root interpretation and the limits in Korean.

## Scope

The manuscript studies a single question about matchings under a minimum change of a word histogram. A fixed change can give two strict decreases on one balanced table and two strict increases on another table of the same size. Each triple of neighboring tables shares its own prescribed margins. The two backgrounds can have different margins. The all-distinct theorem holds for each fixed order k at all sufficiently large m of the same parity as k. The construction at k = 3, m = 47 is an explicit example. No minimality of 47 is claimed.

The minimum size for a unit binary trade is classical. See Ghorbani et al., [Lemma 4](https://arxiv.org/pdf/1810.02296#page=6). Page 2 gives a direct support argument. Pages 3–8 prove the response and the distinct-row construction. Page 9 gives a concrete integer check. Page 10 describes the reduction of candidate minima. Pages 11–12 derive the real-root and sampling interpretation. No external priority, formal verification or unrestricted corrected lower bound is claimed.

## Reproduce

From the extracted directory with Bash, Python 3.12, cmp and sha256sum available, run

~~~bash
bash replay.sh
~~~

The script prints its new output directory. To choose it, supply a path that does not yet exist as the only argument. Relative paths are interpreted from the script directory. The script checks the manifest, generates each result in the fresh directory and compares it byte for byte with its archived counterpart. It requires only the Python standard library, uses no random samples and keeps assertions on. REPLAY.txt records the clean run before final archiving. The verification of the archive manifest is separate. Run details and expected paths are in run_config.json.

For the manuscript alone, copy the TeX source to a fresh folder and run Tectonic 0.17.0 there. A local TeX bundle or access to its package service is required. PDF bytes can depend on the engine, fonts and metadata. The deterministic checks are for the numerical outputs.

## What each computation establishes

| Files in exact/ | Purpose |
|---|---|
| threshold | 9,801 comparisons with the repeated-row polynomial and six complete counts. Grid sign counts refer to the bracket before the parity factor. |
| distinct | 10,251 small checks of the exterior calculation, followed by four distinct-row examples at r = 8. |
| same_size | Both 47-row examples, with the same sixteen-cell change. Direct counts use the first six slots, followed by exterior completions. An independent expansion checks the three exterior values. |
| anchors | 840 small completion checks and 12 finite examples for the even-order construction with shared colors. |
| scaling | 36 finite coefficient checks. Odd k uses the main construction. Even k here uses a different experiment with odd m, one fewer row and two unused colors. It gives no endpoint-symmetry conclusion for that variant. |
| roots | 258 coefficient identities comparing a slot recurrence and the dummy-slot polynomial. 1,776 ordered-by-size multisets of log values test the variance and equality statements. The two rational ratios use the integer W values in same_size.json. |

In same_size.json, F and support are ordered by steps −1, 0, +1. W is ordered by h = −3, 0, 3. The endpoint change is the difference from the center to one neighbor. All counts, differences and sign decisions are exact. Fields named floor_at or ratio_floor_at use integer flooring, including for negative values.

## Additional directions

The notes in extra/ use local notation. Each directory contains evidence for its own statements.

- **gap/** defines the pair and triple correction. GAP.md separates one-face and simultaneous changes. THRESHOLD.md gives a 14-color obstruction to joint convexity with fixed pair margins. The smaller cases use 3,014 representative checks. SPARSE.md gives sufficient conditions for a reduction from four occupied words. The gap remains positive in the 14-color example.
- **parallel/** derives a quadratic form for simultaneous changes on parallel faces and sufficient size conditions for definite restrictions on the complement-even and complement-odd subspaces. The small range of the second sufficient bound uses 4,428 rational checks over 854 parameter triples. This statement concerns restrictions of a form. Invariance of the two subspaces under the matrix is not required.
- **repeat/** treats moving rows that copy the same sign. The least copy count d bounds the degree by 2d. Top differences, two and three copies, and a separate sparse range are treated in the two notes.

FAILURES.csv records hypotheses that failed, the evidence and the resulting changes of approach. The parent hash identifies the R6 package. No earlier file is needed to read or execute this package. The documents concern finite combinatorics. No repository operation or external submission is part of the reproduction.
