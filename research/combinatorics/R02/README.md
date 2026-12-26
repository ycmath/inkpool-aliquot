# Cap reversals in colored binary trees · Research Note 2

Start with **Cap_Reversals_R2.pdf** or **Cap_Reversals_R2_KO.md**. The English paper is self-contained apart from the finite calculations supplied here. The TeX source compiles with Tectonic. The comparison class consists solely of layouts with minimum mean cover. No original paper, repository, or earlier result was edited. The independent note and the unified manuscript are not bundled.

## Replay

Run the following in the extracted directory on a system with Bash, Python 3.10+, a C++17 compiler named g++, and diff. Use ordinary assertions in both languages. Choose a new directory name for each replay.

```sh
bash replay.sh replay_01
```

The script creates that output directory, builds two local executables, removes those generated executables after use, and compares its results byte for byte with results/. The directory must not exist beforehand. The replay needs no network or external data. Tectonic is only needed to rebuild the manuscript. To check the archive payload before replay, run `sha256sum -c SHA256SUMS` where available. PDF binary identity across typesetting environments is not required.

## Proof and evidence map

| Item | Source | Output or scope |
|---|---|---|
| Local mask costs, orbits, convolution, finite inequalities | src/local.cpp | results/local.log, local.csv, hist.csv |
| Upper recurrence, coefficient check, spectra, sign conditions | src/tree.py, src/certify.py | results/summary.json, certificate.csv, spectra17.csv |
| Weaker scalar bound | same code | results/one_distance.csv |
| Separate explicit-indicator calculation of the split spectra at k=16,17 | checks/split_audit.py, checks/bounds.txt | results/split_audit.log. Shares local profile data |
| Alternative five-cell triple enumeration using incidence counts | checks/five_fast2.py | results/five.json. Scalar bound for the 76–90 band and its height shifts |
| Direct packed polynomial arithmetic on the original tree | checks/pilot.py | results/out/. Aligned row is absolute. Candidate rows are candidate minus aligned. The two mixed rows are differences of differences |
| Cross-root counts for offsets 0 to 2 | notes/crossing.md, checks/crossing.py | results/crossing_checks/ |
| Locality and cross-root bounds for offsets 3 to 8 | notes/higher.md, checks/higher.py | results/higher_checks/ plus four-cell rows of local.csv |
| Balanced cuts and the Gram determinant | notes/cubic.md, checks/verify_triples.py, checks/verify_four.py | results/triples.json, four.json |
| Arbitrary multiplicities of two cuts and an open conjecture | notes/two_cuts.md, checks/verify_five.cpp | results/five.tsv covers ten colors |
| Explicit failure of a stronger estimate, two-cut checks and comparison with raw counts | checks/contrast.py | results/contrast.json |

### Reading the certificate

The C++ code indexes a permutation by the position of each color. The inverse convention in the direct tree experiment gives the same set of layouts. The local CSV records exact scalar minima with discovery-order type indices for witnesses. hist.csv records the minimum loss at each budget for a fixed vector of unordered transition counts. The minimizing tuple can change with the budget. The five-cell row uses the triple quantity J in Section 4. The six-cell row checks the assignment to a specified pair of double cells, including the four singleton permutations through the factor 24.

The proof uses the fixed integer table on page 3. The scale 120 clears denominators. Negative values in the two-metric columns of certificate.csv can occur outside their proof range. The proof tag in each row specifies which test matters. split_by_child uses the analytic root bound and the matching row one level down. The columns for the exact pair upper tail omit the uniform positive factor 12. They are sufficient for signs only after the lower occupations become constant. Equality statements and the extension to larger heights are proved in the manuscript.

The coefficient search used exploratory linear optimization with the matching coefficient plus six times the cut coefficient as the objective. Only validity of the selected inequalities enters the proof. The script does not rely on a floating-point optimizer or on optimality of those coefficients. The 395 structured rows include repeated layouts and serve as checks. The proof never extrapolates from this collection. The additional balanced-cut conjecture is independent of the main theorem.

### Provenance

The motivating version is [the repository snapshot](https://github.com/ycmath/inkpool-aliquot/blob/dcaf12dfc8280d47ccddbbc2acd4a18b2ca87e14/README.md). The preceding local research note is Cap_Reversals_R1.pdf. The upper-tree recurrence and the upper-tail comparison build on that work. The present results do not extend any existing Lean theorem or establish a cryptographic security claim. No priority search or external review is claimed.
