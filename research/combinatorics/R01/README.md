# Cap reversals in colored binary trees · R1

The English manuscript is the main result. Read Sections 9–10 for the general interaction theorem and Sections 4–7 for the eight-color extremum. The Korean memo gives the interpretation, limitations and next test. ADDITIONAL_PROOFS.md covers the two separate extensions, finite four-color optimization and dyadic heaps. No numerical result is offered as evidence for a cryptographic security assumption.

## Replay

Use Python 3.10+ without -O and a C++17 compiler without -DNDEBUG. All branches are deterministic. No packages, network, GPU or Lean installation are needed for the arithmetic. Work in a fresh extraction. Never overwrite a review copy. Replace 'fresh' with a new directory name on each run.

```sh
python3 run.py fresh/core
python3 third.py > fresh/third.json
python3 signed.py > fresh/signed.json
python3 dyadic.py > fresh/dyadic.json
g++ -O3 -std=c++17 cap4_h8.cpp -o fresh/cap4
./fresh/cap4 > fresh/cap4_h8.txt
diff -r results/core fresh/core
diff results/third.json fresh/third.json
diff results/signed.json fresh/signed.json
diff results/cap4_h8.txt fresh/cap4_h8.txt
diff results/dyadic.json fresh/dyadic.json
```

Dyadic comparisons use exact rational numbers, with floating-point logarithms for display only. These logarithms may differ slightly by runtime. The supplied manuscript was built with Tectonic 0.17.0. To regenerate, run `tectonic --outdir fresh Cap_Reversals_R1.tex`. PDF bytes may depend on TeX engine, fonts and metadata. The hash list covers the original local files inside this package. The general theorem about all orders is proved in the text. The program checks its signed matching formula for 4, 8 and 16 colors.

## Output map

- results/core/four_rows.csv gives every cap from 0 through 8. Additionally, 6,651 assignments of the three four-color matchings for one, two or three upper levels were checked against the identity.
- results/core/spectrum.csv gives all 272 rows of raw pair weights and spectral bounds. summary.csv divides eigenvalue extrema by 2^60 using rationals. The raw root weights are unscaled.
- results/core/cap_counts.csv uses ordinary integer polynomials on color masks. Loss means aligned count minus the candidate count. The root split tests change four and sixteen edges, respectively.
- results/core/packed_pilot.txt cross-checks the pair formula with a distinct polynomial encoding. After the initial line, the columns are T, aligned count, root loss, predicted root loss, one-cell loss and predicted one-cell loss. The pilot uses the right-hand order 14570632. Predictions below 91 are deliberately left in the file to show failure.
- results/core/result.json records the fixed-leaf bound and the edit distance. The minimum_edits field is a necessary lower bound.
- results/third.json contains the eight values of the three-switch example. results/signed.json uses independent disjoint-mask multiplication to check the even and odd formulas. For the exact order-two interval see the nonconstancy argument at the end of the manuscript and the comparisons in cap_counts.csv.
- results/dyadic.json lists the rational certificates and all residual profiles after the coarser tests. The three final entries marked unexcluded are unresolved.
- results/cap4_h8.txt records the exact block enumeration and Cauchy bounds. Arrays for height ≤4 use touched count ≤15. Mask counts are tiny compared with signed 32-bit capacity there. The witness recurrence at height 8 uses at most 64^4 full selections. The program checks the range before storing a compressed cross table.
- LIMITS.csv records failed ideas, implementation corrections and open questions, including the numerical and symbolic domain of each statement.

The source snapshot for the earlier 27-page comparison is linked in the paper. None of the original research artifacts have been modified.
