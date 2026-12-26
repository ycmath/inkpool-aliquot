# Balanced cuts · research note 04

This is an independent combinatorics working draft, dated 24 December 2026. Read Balanced_Cuts_R4.pdf for the proofs and Balanced_Cuts_R4_KO.md for the Korean overview and decision record. The first nine pages give the central result. Pages 15–16 show what can still be counted when pairs need not be separated.

## Replay on Linux

Use Bash, Python 3.12 with its standard library, GNU coreutils, xargs, and g++ with C++17 and signed 128-bit integers. Keep assertions on. From the extracted directory run the integrity check and any of the following replay modes. Use a fresh output directory each time. The script refuses to reuse an existing directory.

~~~sh
sha256sum -c SHA256SUMS
QUICK=1 bash replay.sh quick
JOBS=3 bash replay.sh replay
FULL=1 JOBS=3 bash replay.sh full
~~~

The quick run repeats all Python calculations. The default adds the integer certificates for the two general ranges and the earlier small-order assertions. The full run also rebuilds the two tables and checks intermediate bounds. The script compares outputs byte for byte. The merged cone file is ordered by decreasing residual order. Compiler binaries and TeX output are outside these comparisons.

To typeset the paper separately, run the commands below. Tectonic needs a populated package cache or access to its TeX bundle.

~~~sh
mkdir typeset
tectonic --outdir typeset Balanced_Cuts_R4.tex
~~~

## Evidence map

| Paper | Computation | Stored output |
|---|---|---|
| 1–8 | Exhaustion of the nine free signs at order four. Direct counts, equality checks and examples | run/cycle_four.csv and run/check_theorem.json |
| 9 | Independent verification of the common-core formula | extensions/star_checks.json |
| 10–11 | Fixed tables checked independently of their construction, with two deletions on the single exceptional layer | residual/PROOF.md, residual/correction38.tsv and residual/recover38.tsv |
| 12 | All integral cones, Newton differences and translated subdomains | run/cones28.csv |
| 13 | Old residual cases and reachable counterexamples to extending two old correction schedules | run/r3_baseline.json and residual/obstructions.json |
| 14 | Earlier small-order facts and derivation of the repeated-cut consequence | prior/ORDER_CHECKS.md and extensions/multiplicity.md |
| 15 | Binary matrices versus direct counts and inclusion–exclusion | run/transfer.json |
| 16 | All 105 fixed pairings and 210 partitions of type 4+2+2 for four examples. Six separate checks of the least-forbidden rule | run/switch.json |

In switch.json, strict_local_wins compares adaptive choices with fixed ones within the same partition. The two global minima compare all fixed pairings and all tested partitions. Changing the pairing preserves the count. It can improve a bound obtained by summing positive deficits. The comparison at four distinct common-core cuts uses minimization within profiles. Only the three-cut example there satisfies the exterior-pair hypothesis.

## Integer sizes and scope

The cone verifier uses signed 128-bit arithmetic for polynomial values and differences. At the fixed schedule, initial imbalances are at most 25. The four base excesses have magnitude at most 75 and their half absolute sum is at most 150. The depth guard and radius-six interpolation keep the required values of n below 300 even after translation. Consequently the half products have absolute value at most 300 and child imbalances at most 26 on actual nonempty edge classes. Substituting these bounds into the scaled formula in src/cones28.cpp, with multiplier numerators at most 1600, gives a bound below 10^30 for a value including the three parent terms and at most 84 class terms. A difference of order at most six costs a factor at most 64. The finite table verifier works at n at most 38 and scale 10^9. The largest stored correction at 38 is 117509632515439. Its accumulation uses signed 128-bit integers.

The finite checks of local inequalities form part of the stated computer-assisted proofs. The larger examples, comparison of pairings and choice of correction schedules are kept separate. The checks do not establish the unrestricted conjecture. See run/limits.csv and residual/failures.csv for boundaries and failed approaches. No Lean formalization, cryptographic claim or priority claim is made. This archive does not replace an earlier draft.
