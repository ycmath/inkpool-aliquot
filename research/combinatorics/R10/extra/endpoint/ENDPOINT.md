# Full occupancy for four through ten rows

**Result.** The strict inequality $G=Q+f-1-T>0$ holds for every nonexceptional balanced list with $4\le s=m\le10$. Together with FINITE.md for eleven through twenty-seven and FULL.md for all larger sizes, this covers every full list with $m\ge4$. The argument is computer-assisted. The exceptional lists from FULL §1 give equality independently of the computation.

## How the search stays finite

Use the minimizing reference from FULL §1. Keep the unnormalized notation of FINITE.md, including $N=m^2(m-1)$ and $q=NQ$. A possible failure must satisfy
$$
 q\le q_{\rm lin}=\left\lfloor N(1-4^{-m}\binom{2m}m)\frac{3(m-1)}{2m-3}\right\rfloor .
$$
Indeed (1) of FULL and $E_3\le (m-2) E_2/3$ give $T\le mQ/[3(m-1)]$. Each pair occurs in exactly $m-2$ triples, and each triple determinant is at most any of its pair determinants by projection. Apply the van der Waerden lower bound for $f$ as there. At $m\ge7$ also impose FINITE's quadratic bound on $[0,q_{\rm lin}/N]$, where its left side is increasing. At $m=7$ the derivative changes sign at $15/8$, above the linear cap, and even at $Q=2$ the left side $14/15$ is greater than the right side. Thus the feasible part of $[0,2]$ is still a prefix, as needed for the binary search. For $m\ge8$ the derivative is positive on $[0,2]$. Call the resulting integer cap $q_*$. The two reference bounds
$$
 m^2 R\le 2q,\qquad m^2R-2R^2\le q
$$
follow exactly as in FULL §2 without invoking the subsequent large-size threshold.

The generator uses only the degree constraints and the column majorization section of FINITE. In particular the weighted loss test is unnecessary in this range. Partition each possible $R$ by nonincreasing positive row counts $r_i\le m/2$, leaving out zero rows. At most one positive row gives an exceptional list. Partition $R$ again on each side into the positive column counts $t$. The maximum column counts on the two sides must sum to at most $m$. As in FINITE, group columns by $(\sum t_j^2,\max t_j)$ and use the minimum overlap bound in each group. Discard a pair of groups if the resulting lower bound on $q$ exceeds $q_*$. Swapping the two reference halves leaves the problem unchanged, so order the groups arbitrarily, once per unordered pair. A list of unit positive rows with $E=2R^2$ is exceptional.

For each remaining group pair, generate every binary incidence matrix of the given row and column degrees on each half, modulo permuting columns. The row order is fixed on both sides. **Equal row counts never justify identifying rows independently on the two halves.** For the columns, start with blocks of equal degree. At each row, a block of $n$ columns with the same prefix and residual degree $d$ splits after choosing $k$ of the $n$ columns to receive a one. Every choice of $k$ is equivalent to the first $k$ columns by a permutation preserving previous rows. Try every feasible $k$, forcing all $n$ when $d$ equals the remaining row count. Drop exhausted blocks and restore the zero columns implicitly. Induction on the row index proves coverage. Take the full Cartesian product of the two sets of matrices.

## Exact test

The program first computes $q$ and rejects if $q>q_*$. It also rejects if any row, used as a reference, gives total unoriented distance less than $R$. The remaining tests ignore lists with at least $m-1$ equal cuts, or two types at distance one.

Write $D=N(m-1)(m-2)$. For a triple let $x,y,z$ be its three signed correlations multiplied by $m$ and $v$ half the sum of the products of its three signs over all colors. If a row is represented by the two defect masks together, a pair has $x=m-\operatorname{popcount}(\text{XOR})$. For a triple, $v$ is the number of odd incidences on the negative half minus the corresponding number on the positive half. The R9 three-row identity gives
$$
 DT=\sum_{i<j<k}\left(\frac{m^3-m(x^2+y^2+z^2)+2xyz}{2}-v^2\right).
$$
The numerator of the fraction is even, also directly because $x,y,z$ have the parity of $m$. Set $L=D+DT-(m-1)(m-2)q$. Strict positivity is equivalent to $Df>L$.

Test first with the universal lower bound $f\ge4^{-m}\binom{2m}m$. When $m\ge7$ and $R\le m+1$, also use FINITE's $h_+h_-+g_+g_-$ with the actual column counts. Its proof needs only $n=m-1\ge6$ on this range. For any remaining list use inclusion-exclusion on the colors. Writing $A_i$ for the positive set of row $i$ and $C$ for all colors,
$$
 F=\sum_{X\subseteq C}(-1)^{|X|}\prod_i |X\cap A_i|\,|X\setminus A_i| .
$$
Indeed the product counts assignments of all slots allowing repeated colors in $X$. Inclusion-exclusion keeps only surjections, hence bijections since there are $2m$ slots. The strict integer test is $DF>L(m!)^2$.

## Verification record

| $m$ | $q_*$ | $R_{\max}$ | Matrix pairs | After exact $q$ | After reference test | After permanent lower bound | Exact counts | Failures |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 62 | 7 | 538 | 538 | 146 | 146 | 146 | 0 |
| 5 | 129 | 10 | 51,950 | 51,950 | 9,747 | 874 | 874 | 0 |
| 6 | 232 | 12 | 92,373,748 | 4,911,377 | 782,704 | 599 | 599 | 0 |
| 7 | 332 | 13 | 193,841,714 | 176,626 | 175,197 | 1,103 | 11 | 0 |
| 8 | 469 | 11 | 1,073,683 | 163,413 | 163,221 | 3,663 | 35 | 0 |
| 9 | 653 | 11 | 1,121,442 | 282,536 | 282,526 | 12,339 | 3 | 0 |
| 10 | 887 | 11 | 2,534,103 | 592,340 | 592,329 | 55,396 | 46 | 0 |

The counts include repeated representations of lists. The 290,997,178 matrix pairs are not claimed to be distinct isomorphism types. All 1,714 inclusion-exclusion checks were cross-checked with a second dynamic program assigning columns to slots. For each of these lists a six-slot recurrence independently checked the triple sum. If $F_J$ counts assignments to the six slots of a triple, then
$$
 DT=(m-1)(m-2)^2q+\sum_{|J|=3}\left(F_J-(m)_3^2\right).
$$
This follows from the definition of $H_J$. The two recurrences in audit.hpp use this definition directly, without the determinant formula.

An additional check counted all half matrices with labeled columns for each requested margin pair by choosing the rows for one column at a time. For a representative with column degrees $t$ the restored orbit size is the product of factorials of degree multiplicities divided by the product of factorials of identical-column multiplicities. We checked the margins, uniqueness up to column permutations and the sum of orbit sizes against the separate labeled recurrence. The 3,666 margin pairs produced 404,235 representatives accounting for 16,021,036 labeled matrices.

## Reproduction

Use a fresh working copy of this directory with Python 3.10 or later and GNU C++17 supporting signed 128-bit integers. No randomized steps or seed are used. The first command writes temporary data and an executable in that copy. Expected logs are supplied separately.

```sh
sh run.sh > replay.log
diff -u exact.log replay.log
python3 audit_columns.py > replay_columns.log
diff -u columns.log replay_columns.log
```

The largest possible absolute sum of inclusion-exclusion terms is at most $2^{20}10^{20}$, inside signed 128-bit arithmetic. The final count and the slot recurrence are bounded by $20!$ in signed 64-bit arithmetic. The six-slot recurrence counts at most $(20)_6$ assignments for each mask. The script compares the generated and consumed pair totals for every size.
