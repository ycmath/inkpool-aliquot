# Balanced cuts · research note 3

Read **Balanced_Cuts_R3.pdf** for the mathematical argument and **Balanced_Cuts_R3_KO.md** for the Korean decision memo. The editable file is Balanced_Cuts_R3.tex.

## Reproduce the exact calculations

Use a fresh extraction on a 64-bit Linux system with Bash, GNU g++ with C++17 and __int128 support, cmp, sha256sum and Python 3.10 or later. Only the Python standard library is used. Keep assertions enabled. The script creates its own new output directory and rejects an existing one. Use ordinary Python with PYTHONOPTIMIZE unset.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh replay
~~~

The optional larger independent sweep takes longer. Its outputs and those of the default run are compared byte for byte against the supplied references. The two expected negative tests are executed in both modes. The script checks their exact output and exit status.

~~~sh
FULL=1 bash replay.sh replay_full
~~~

Rebuild the PDF in a separate directory with Tectonic if desired. Fonts and the TeX distribution may need to be cached or downloaded. PDF metadata can vary. Numerical replay is independent of typesetting.

~~~sh
mkdir typeset
tectonic --outdir typeset Balanced_Cuts_R3.tex
~~~

## Map of evidence

| Claim or check | Program and output |
|---|---|
| Bounded-state induction on pages 3–4 | potential/verify_potential.cpp and potential/potential.tsv. See potential/potential.md for a longer derivation. |
| Unbounded color count on page 5 | src/cones.cpp and run/cones.csv with arguments 18 22 100 4. Columns are residual order, minimum half-size, families, immediate passes, nodes, certified leaves, excluded points, maximum depth and failed families. |
| Block monotonicity on page 8 | src/blocks.cpp, run/blocks.csv and run/diffs.csv.gz. The 5-label table fixes the fifth cut equal to the first. The proof uses K through degree 5. The G column at five labels is only a partial table. |
| Growing order on pages 9–11 | src/linear.py and run/linear.json. Integer and rational evaluations of the two-type coefficients, the variation constants and upper tails. M[10] starts the general formula. |
| Exact minima on page 12 | profile/anchor.cpp and profile/anchor.csv. Read profile/PROFILE.md for the full reduction and profile-local indexing. |
| Independent four-label argument | analytic/analytic.md, analytic/verify_analytic.py and analytic/analytic.json. The supplement uses its own notation. Its Gram determinant G is distinct from the main paper's slack G. analytic/signed.md states a stronger conjecture and its low-order cases. |
| Independent finite checks | profile/slot_identity.py and run/slots.txt, then profile/sweep.cpp and profile/sweep16.csv or profile/sweep34.csv. Counts include equivalent records. These finite sweeps are optional as mathematical evidence. |
| Six examples | src/examples.py and run/examples.json. Inclusion-exclusion on missing slots, allowing multiple colors to be assigned to a slot before inclusion-exclusion. |
| Limits on pages 13–14 | run/limit19.csv and .txt, run/limit22.tsv and .txt, src/obstruction.py and run/obstruction.json. Both failing local rows are regenerated before testing the full residual states by direct edge counts. |

The choice of potentials was exploratory. Only the final displayed coefficients and their finite certificates are needed for the theorem. No statistical estimates, random seeds, Lean runs or security assumptions enter the proof.

## Implementation details

For the unbounded certificate, the program uses 2 times DEN times n times (n−1) times (k−2) to clear the local inequality, with DEN=100. Its five-variable families use nonnegative coordinates in the order r0,r1,r2,r3,u. Lower faces discard positive powers in the corresponding binomial basis. Translation uses Pascal's identity. The two signs of the unbounded last direction are handled in separate families. The starting simplex uses total order at most six. Coefficients after translation are still differences of order at most six based at the shifted point.

For the shipped settings the starting half-size is at most 96, the recursion guard is 64 and each translated coordinate contributes at most two to the half-size per increment. All evaluations needed for any shifted difference therefore have n below 250, imbalance magnitudes at most 17 and absolute pair sum at most 250. Direct substitution bounds each cleared side below 10^28 even with the class products and 84 possible edge-class contributions. Differences cost a factor at most 64. Signed 128-bit arithmetic suffices. The bounded verifier has separate estimates in potential/potential.md.

In src/blocks.cpp the sorted zero-based block indices i_j, indexed from j=1, have rank sum binom(i_j+j−1,j). Up to five blocks use at most 30 colors. Each term of (6) is bounded by 30^10, allowing for every unfilled label by two factors at most 16. There are at most 32 terms and at most 32 sublists in a difference. This fits a signed 64-bit integer, including the intermediate subtractions. The shifted tests use at most 42 colors and eight slots. The replay compiles with -ftrapv.

The bounds and arithmetic in the paper concern the indicated integer ranges. Failure at an enlarged horizon is evidence about the proposed correction. The two-step check on page 14 is restricted to two specified sign tables. No universal two-step positivity is asserted.

