# Full occupancy from eleven through twenty-seven

This finite supplement to FULL.md proves strict positivity outside the same exceptional cases. It uses (1), (2), (4), (6) there and elementary refinements detailed below. Use a fresh working copy. Reproduce in Python 3.10+ without optimization using `python finite.py > finite.log` and `python eleven.py > eleven.log`. Both use only integer arithmetic and exhaustive partition bounds. No random seed applies.

## Degree constraints

For this supplement only write $U=\sum r_i^2$, $e_L=\sum_{c\in L}d_c^2$ and $E=e_++e_-$ **without normalization**. Write $N=m^2(m-1)$ and $q=NQ$, an integer. From the start of FULL §2, a possible failure requires $Q\le2$ and
$$
 Q-4Q^2/[3(m-2)]\le1-4^{-m}\binom{2m}m .
$$
The left side increases on this interval, so binary search gives a necessary upper bound $q_*$ on $q$. The reference argument of §2 yields $m^2R\le2q$ and $q\ge m^2R-2R^2$ independently of any large-$m$ cutoff. Testing these integers gives $R\le m$ for $12\le m\le27$ and $R\le12$ for $m=11$.

Generate nonincreasing positive row counts summing to $R$, at most $m$ entries and each at most $m/2$. Omitted rows have zero defects. Skip lists with fewer than two positive entries. In each half the sorted positive column counts $t$ also partition $R$, with at most $m$ entries bounded by the number of positive rows. The two maxima sum to at most $m$. If every positive row has one defect per half and $E=2R^2$, all positive rows share the same pair, another exception.

## A weighted rejection test

Index row pairs by their degrees $i\ge j>0$, put $x=m-i,y=m-j$ and $H(i,j)=xy-(m-i-j)$. This bounds the number of distinct good color choices for two rows in one half, by excluding collisions. Define
$$
 L_{ij}(k)=k\left[4H(i,j)(m-k)+3(x-\mathbf1_{i=1})H(j,k)+3(y-\mathbf1_{j=1})H(i,k)\right],
$$
$$
 a_{ij}=9(m-2)^2m^2(x-1)(y-2)-96(m-1)(m-2)xy
 -m^2\sum_{k\text{ other row}}L_{ij}(k).
$$
Multiplying (4) by $3m^2(m-2)^2(m)_2^2$ and using (6) gives a lower bound for this multiple of $G$ of
$$
 \sum_{i,j\text{ row pair}} a_{ij}(2ij-c_{ij}).
$$
In detail, after fixing the distinct same-half defects, the all-mixed losses of (5) pay $kH(i,j)(m-k)$ once for an opposite third defect and one third as much for a same-side third defect. If the within-half edge belongs to row $i$ on the chosen side, its good choice avoids the defect of $j$. When $i=1$ this excludes one extra good choice. On the other side the good choices of $j,k$ must differ. Exchange $i,j$ for the last term. These bounds give $L_{ij}$ after multiplication by three.

Since $0\le c_{ij}\le2j$ and $\sum c_{ij}=E/2-R$, subtract from $\sum 2ij a_{ij}$ the largest $E/2-R$ coefficients in the multiset containing $2j$ copies of each $a_{ij}$. A positive result suffices. The program first tests all possible prefix lengths to discard some row lists immediately.

## Column constraints and overlap

For each half, the sum of the first $j$ entries of $t$ cannot exceed $\sum_i\min(r_i,j)$. For each level $k=1,\ldots,\max r_i$ let
$$
 b_j=\min\left(\sum_{a\le j}t_a,\sum_{i:r_i<k}\min(r_i,j)\right),\qquad b_0=0 .
$$
The sorted column counts restricted to these low rows have prefix sums at most $b_j$, with equal final sum. The sequence $b$ is concave as the minimum of two concave sequences. Thus, by convexity and majorization, twice the number of shared columns counted over low row pairs is at most $\sum_j (b_j-b_{j-1})_2$. Put
$$
 p_L=\sum_k\left[e_L-R-\sum_j(b_j-b_{j-1})_2\right].
$$
A pair of degrees $i\ge j$ survives the low-row subtraction at exactly $i$ levels. Hence $p_++p_-\le2\sum c_{ij}\max(i,j)$. Since $c_{ij}\le2j$, (2) implies
$$
 q\ge 2m^2R-2mU+4U-2R^2-mE+2(p_++p_-).
$$
Dropping the last nonnegative term gives an early lower bound on $E$. For a half of maximal degree $d$ we use $e_L\le Rd$.

## A lower bound for the count

Let $P(n,r,B)=1-r/n+B[1-(r-2)/(3(n-2))]/[2n(n-1)]$. This improves (7) because each ordered disjoint forbidden pair extends to a triple in at most $r-2$ ways when pairs exist. With $B=R^2+R-U-e_L$, take
$$
 h_L=[P(m,R,B)]_+,\quad
 g_L=\sum_{d\in t}\frac{d}{m}\left[P(m-1,R-d,[B-2d(R-d)]_+)\right]_+ .
$$
As in FULL §5, $f\ge h_+ h_-+g_+g_-$. Indeed deletion of a degree-$d$ column leaves $r=R-d$ forbidden cells and destroys at most $2dr$ ordered pairs. Deleting an arbitrary row with $u$ more forbidden cells destroys at most $2u(r-1)$ more pairs for $r\ge1$. This loss is covered by the gain $u/n$ in the first-order term, as $(r-1)(1-(r-2)/(3(n-2)))\le n-1$ for $2\le r\le n+1$, $n=m-1$. For fewer cells there are no pairs.

The code scales $h,g$ by $6m(m-1)(m-2)(m-3)$ and groups columns by $(e_L,\max t)$. Independent minima of $p_L,g_L$ are safe, and $h_L$ is fixed. Test the resulting lower bounds for $f$ and $Q$ in $G\ge f-1+Q-4Q^2/[3(m-2)]$ or discard if the lower bound on $q$ exceeds $q_*$.

For eleven only, eight groups survive this last test. Delete one largest row of degree $a$. Its distance from each other row is at least $a-r_i$, by the triangle inequality. Therefore the residual second Gram sum is bounded by
$$
 Y=\max\left(0,2q_*-4\sum_{i\text{ other}}(a-r_i)(m-a+r_i)\right)/m^2 .
$$
Include zero rows here. Triples involving that row have determinant sum at most $Y$ by projection. The others contribute at most $2Y^2/[3(m-1)]$ by §2 on the smaller matrix. Use (1) with this total instead of the quadratic upper bound on $T$ to discharge these groups.

## Exploratory boundary

ENDPOINT.md resolves this range with actual incidence matrices. The same integer filters can be tested at ten by importing `eleven` and calling `eleven.run(10)`. Remaining groups are failures of the estimates, not counterexamples. No enumeration of actual cuts is claimed.

| m | surviving the quadratic bound | after deleting a largest row |
|---|---:|---:|
| 10 | 39 | 25 |
| 11 | 8 | 0 |
| 12–27 | 0 | unnecessary |
