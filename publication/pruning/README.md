# Random pruning bounds for colored seed-tree covers

This package contains the editable source of the revised English manuscript and a standalone arithmetic check. The two original papers remain at the pinned GitHub URLs in the manuscript.

## Build

Run `tectonic InkPool_Pruning.tex` in a fresh working directory. The six-page PDF here was rebuilt with XeLaTeX in two passes. A current XeLaTeX distribution with the packages in the preamble can also compile the file in two passes. Fonts and pagination may vary by installation.

## Check

Run `python3 check.py > replay.json` with Python 3.10 or newer, without optimization. No third-party modules or random draws are used. Compare the result against checks.json. The two runs made here agreed byte for byte. Logarithms are for display and may vary slightly across platforms. Decisions compare integers or exact rational numbers.

* pruning records the four cap exclusions and the eight-color illustration. The variable U is a rational upper bound.
* floors independently tests each nonnegative candidate cap immediately below the formula for w in {16,21,95,96,256}. Larger w are covered by the written argument. The table contains 201 integer or rational comparisons.
* uniform records two witnesses and five excluded triples. Counts are exact. The polynomial variable is evaluated in a power-of-two base strictly larger than L^r. Terms above the cap are discarded by reduction modulo that base to power T+1. This checks the listed rows only. The theorem for the full uniform grid is attributed to the original Lean developments.
* toy_comparisons counts all tests over perfect binary trees of heights 1,2,3, all color assignments from one through three available colors, all caps from zero through the number of leaves, and z in {1/2,3/5,1}. Finite tests are distinct from the proof.

There is no new Lean build, independent security audit or claim of a new cryptographic construction. The PDF and its source are a focused revision of the prior pruning argument.
