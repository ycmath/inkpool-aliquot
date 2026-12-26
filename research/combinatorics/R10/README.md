# Balanced cuts · research note 10

24 December 2026 · Working draft

## Reading order

- Balanced_Cuts_R10_KO.md gives the Korean overview, decisions, worked counts and open cases.
- Balanced_Cuts_R10.pdf is the 18-page main draft. It treats normalized extrema at fixed row count. Its only appeal to the earlier density theorem is the variable-row corollary in Section 12.
- Balanced_Cuts_R10_Full.pdf is the 10-page independent supplement proving the unnormalized full-occupancy bound at every size. The algebraic and finite checks form part of the proof.
- The two TeX sources share no external figures or bibliographies. Build them separately with Tectonic in a fresh directory. The mathematical replay does not require TeX.

The full-occupancy result concerns the sign of G. The normalized ratio R in the main draft and the defect count R in the separate supplement are local notation. The letter F with a set subscript counts matchings. Fourier sums in Appendices C–E have an integer degree subscript.

## Reproduction

Run **bash replay.sh** in the unpacked directory on Linux with GNU coreutils, a GNU C++17 compiler supporting 128-bit integers and UBSan, Python 3.10 or newer and SymPy. The recorded run used Python 3.12.16, SymPy 1.14.0 and GNU C++ 14.2.0. Assertions must be enabled. The launcher selects a fresh temporary output directory and reports its path. It compares the regenerated arithmetic results with the supplied files. No network, PRNG, external dataset or repository access is needed. The manifest covers every archived file except itself. REPLAY.txt records the successful arithmetic run before the manifest was added. The manifest was subsequently checked separately.

| Record | Role |
|---|---|
| checks/four.cpp and four.txt | Finite certificate for Theorem 1. Each line gives m, target fraction, screened distance triples, signed tuples, survivors of the triple and exception tests, surviving fourth-moment loops, feasible tuples tested, ties, off-target ties, minimum cross difference, and one equality witness with its score. Pair order is 01,23,02,13,03,12, followed by the four omitted-index triples and the fourth moment. |
| checks/identity.py and identity.json | Symbolic slot recursions for orders three and four. Exact coefficient checks for Appendices A and D. |
| checks/slot.cpp and examples.py | Independent slot counts on 17 structured examples. These numerical comparisons are diagnostics. |
| extra/fifth_opt | Classification for five rows within the optimal quartet class, including endpoint polynomials per residue. |
| extra/five | Block generation, polarization and finite positivity certificate for the fifth mixed difference. The code uses a second temporary directory. |
| extra/switch | Transfer proof for adjoining repetitions to three further rows. |
| extra/six | Independent hand argument and check for six different rows at full occupancy. Redundant for the full supplement. |
| extra/full | Proof and rational Bernstein certificate for m at least 28. |
| extra/small | Grouped row and column degree certificates at sizes 11 through 27. |
| extra/endpoint | Group generator, exact incidence checks, independent column orbit audit and slot counts at sizes 4 through 10. |

The proof in extra/endpoint uses the reference and overlap estimates in extra/full and extra/small. Run the top-level launcher to avoid writing into the reference directories. All enumerations count labeled rows, except where an explicitly documented symmetry is applied. Overlapping representations occur in the small-size endpoint check.

## Limits

The fixed-s threshold is existential. The exact comparisons under four-wise uniformity impose the stated divisibility constraints. The full-occupancy proof does not prove the sign for arbitrary intermediate finite sizes. Neither draft has been formalized in Lean or externally refereed. No prior artifact, repository or submission was changed.
