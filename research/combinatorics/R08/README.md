# Balanced cuts · R8

**24 December 2026. Author review copy.** Read Balanced_Cuts_R8.pdf for the theorem and its proof. The first 12 pages give the main argument. The eight appendix pages establish the ingredients used there. Balanced_Cuts_R8.tex is the editable source. Balanced_Cuts_R8_KO.md is a Korean guide to the proof, the failures that led to it, the large example and the companion result on sparse changes.

## What is proved

For s labeled balanced cuts on 2m colors, the lower bound with the full sum of three-row corrections holds for arbitrary tables when m ≥ 10s and m² ≥ 1,440,000 s. The two inequalities are simultaneous. The bound includes a positive quantitative remainder away from the equality families. The four-row result and the case of all but three rows identical hold at every feasible size. These sufficient ranges leave the general dense case open.

A separate result in extra/joint/JOINT.md analyzes a fixed starting table with increasing numbers of constant colors. It gives a limit for the corrected gap and a different limit for its curvature, with the incidence matrix between pairs and triples. Its asymptotic estimates hold with fixed initial data. Its notation is local. The main uniform theorem does not rely on the asymptotic result.

## Reproduction

Extract to a fresh directory. With Bash, GNU sha256sum, cmp, mktemp and Python 3.12, run

~~~bash
bash replay.sh
~~~

An optional argument gives a new output path relative to the directory of the script, or an absolute path. The script refuses an existing output path and prints the path it uses. It checks SHA256SUMS, regenerates the nine numerical records and compares them byte for byte. REPLAY.txt records the pre-archive run in a clean copy. The release archive was also checked after extraction. No Python modules outside the standard library are needed. One diagnostic uses random.Random with seed 24122026. All finite certificates are deterministic. The run metadata and individual output paths are in run_config.json.

To re-typeset, copy the TeX source into a fresh directory and run Tectonic 0.17.0 there. A local TeX bundle or access to its package service is needed. The PDF timestamp and font files may affect the bytes. The numerical replay does not depend on TeX.

## Which computations enter the proof

| File stem | Role |
|---|---|
| extra/four/four | Finite proof. Mixed differences on 180 symmetry orbits, including the sign and equality checks in Appendix A. The list of balanced blocks is generated explicitly. |
| extra/four/pair_lift | Finite proof. Reads four.json, calculates rational expectations for the 168 smaller orbits, and verifies both inequalities for replacement by pairs. |
| checks/spectral | Finite proof. Exact traces, dimensions and mass comparisons on the 3,494 shapes of sizes 5–21. The script avoids constructing full permutation matrices. |
| checks/bounds | Finite proof. Reads the maxima in spectral.json and checks the order sum, the tail bound and retained margin with rational arithmetic. |
| checks/crosscheck | Diagnostic. Direct slot counts, contributions from even and odd cycles, 24 two-column tests and 16 group-operator tests. It includes the five-row signed example. |
| checks/example | Application. Verifies all 130,816 pair distances and both triple counts of the 512-row example. It evaluates the proved lower bound and does not count the full matching directly. |
| extra/multiplicity/multiplicity | Checks the analytic convexity and repeated-cut identities. |
| extra/multiplicity/mixed | Checks the mixed-difference formula on 264 examples. Universal mixed nonnegativity is open. |
| extra/joint/joint | Checks the companion expansion, including its finite interpolation step, direct slot counts and 54 minority-support examples. |

Each file stem has a Python source and a JSON record. The markdown notes in the subdirectories provide further derivations. The first four programs supply finite inequalities used in the main proof. Inspecting samples cannot replace them. The additional 512-row example uses 16 binary coordinate functions and 496 more nonzero functions, chosen by increasing masks after the basis functions.

## Limits and provenance

FAILURES.csv consolidates the main discarded hypotheses and describes how each affected the next calculation. Two smaller failure registers preserve local details. The numerical sign and eigenvalue certificates use integer and rational arithmetic. No Lean proof, external peer review or literature priority assessment has been performed. The prior R7 package is identified by its digest in run_config.json. Its contents are not needed for reproduction. This package concerns finite combinatorics and has no security implication. Neither a repository change nor any external submission is required.
