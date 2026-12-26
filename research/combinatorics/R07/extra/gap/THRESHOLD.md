# The first negative second difference with fixed pair margins

Take $4\le s\le m$ and the corrected gap $G$ from GAP.md. Consider a balanced word histogram $N$ and any nonzero integral change $u$ preserving all pair histograms such that $N+u$ and $N-u$ are both nonnegative. Write $D^2_u G=G(N+u)+G(N-u)-2G(N)$.

**Theorem.** The smallest number $2m$ of colors admitting $D^2_u G<0$ is fourteen, attained with four rows. At every smaller size in the stated range all nonzero two-sided changes have $D^2_u G>0$. The obstruction at fourteen has an analytic proof, as does sharpness for four rows alone. The claim for all $s\le m$ below fourteen uses the accompanying finite enumeration.

## 1. A ten-word obstruction

For $s=4$ put three copies each at $++++$ and $----$, one copy at each of the eight words with a unique minority sign and zero on the other six words. Set
$$
 u(w)=\tfrac12\left(\prod_{i=1}^4 w_i\right)\sum_{i=1}^4 w_i .
$$
This is an integer direction supported on exactly the ten occupied words. It is the sum of four signed triple characters divided by two, so its pair projections vanish. Both unit moves fit. The center and endpoints have the following values, obtained by the slot update in gap.py.

| Quantity | Center | Each endpoint |
|---|---:|---:|
| Full count | 643,280 | 641,968 |
| Corrected gap | $17/2205$ | $83/11025$ |

Thus $D^2_u G=-4/11025$. Each individual three-dimensional coordinate face has a missing word, so none of the single-face moves is feasible. The result concerns curvature. All three gap values are positive.

## 2. The four-row quadratic

Use coordinates $z_0=\sum_w N(w)\prod_i w_i$ and $z_i=\sum_w N(w)\prod_{j\ne i}w_j$, without the factor $1/2$ of the triple formula in GAP.md. Let $A_{ij}=\sum_w N(w)w_iw_j$. With the pair margins fixed and $J=(m)_4^2 G/(m-3)$,

$$
 \nabla^2 J=\frac14\operatorname{diag}(9,(4m+3)I-A). \tag{8}
$$

For clarity, use the R6 square-zero variables $p_i=(x_{i,+}+x_{i,-})/2$, $d_i=(x_{i,+}-x_{i,-})/2$. The log of the selection polynomial has derivative $-6\prod_i d_i$ at $z_0$ and $2(1-3p_i)\prod_{j\ne i}d_j$ at $z_i$. These follow by expanding the logarithm on each color and taking the corresponding sign character. Each derivative has degree at least three in the slots, so third derivatives of the count vanish. Multiplication by the two derivatives gives its Hessian by taking the coefficient of the eight slots. Since $p_i d_i=0$ and $p_i^2=-d_i^2=x_{i,+}x_{i,-}/2$, the top entry is $9/4$ and the mixed top entries vanish by balance. For $i\ne j$ the remaining signed two-choice sum is $-A_{ij}$ after subtracting the diagonal, giving $-A_{ij}/4$. The $i$th diagonal uses $(1-3p_i)^2(1+2m p_i+2m^2 p_i^2)$ and gives $(9-2(m-3)^2)/4$. The correction in $J$ adds $(m-2)(m-3)\sum z_i^2/4$ over $i=1,\dots,4$ by (1). This proves (8).

The example has $\Delta z_i=8$ for all four lower coordinates and $\Delta z_0=0$. Also $\sum_{i,j} A_{ij}=128$, so $D^2_u J=16(4\cdot31-128)=-64$.

For four-row sharpness, every pair-preserving integer direction has the form
$$
 u(w)=\tfrac12\chi_{[4]}(w)(b_0+\sum b_iw_i),
$$
with integral $b_0,\ldots,b_4$ of even total sum. Indeed the only possible characters are those of orders 3 and 4, and changing one sign in $u(w)\chi_{[4]}(w)$ shows its corresponding linear coefficient is half-integral. For $2m\le12$ feasibility gives $\sum_w|b_0+\sum b_i w_i|\le24$. Averaging against each coordinate and the constant gives $|b_i|\le1$ for all five entries. Thus the number of nonzero coefficients is two or four. With at most two nonzero lower coordinates, the lower Gram contribution is at most $2(2m)\sum_{i\ge1}b_i^2$ by Cauchy–Schwarz, giving strict positivity in (8). If three lower coordinates and the constant occur, $\sum |u|=12$ so $N=|u|$, but this has unbalanced rows. After sign changes, with $b_0=b_1=b_2=b_3=1$ the positive total for row one is eight and the negative total is four. With all four lower coordinates and no constant, again $N=|u|$. Normalize all lower signs to $+1$. Then $\sum_{ij} A_{ij}=96<4\cdot27$ at $m=6$, finishing the four-row argument.

## 3. Exhaustion below fourteen colors

Let $P,Q$ be the disjoint positive and negative parts of $u$. Each is a multiset of $k$ words. Feasibility gives $N=P+Q+X$ with $|X|=2m-2k$. A nonzero projected change on a minimal set of coordinates must alternate on that set, since the sum over either sign of each used coordinate is zero. It involves at least three coordinates, hence $k\ge4$. Thus $k=4,5,6$ exhaust the possibilities up to twelve colors.

Regard each row of $P,Q$ as two bitmasks of length $k$. Their weights agree, and intersections have the same sizes for each pair of rows. Both signs must occur at least twice on each side. A constant sign would force $2k>m$ equal signs in $N$. A singleton sign on one side singles out a color on each side, and the pair histograms then force those two words to coincide. The counts of either sign are also at most $m/2$ per side by balance of $N$.

For $k=4$ the weights are therefore two. For $k=5$ they are two or three, which can all be oriented to three. For $k=6$ they are three. The verifier enumerate_trades.py performs the following exhaustive reductions.

1. For even $k$ choose the smaller mask up to complement in $P$ and apply the same row flip to $Q$. Sort the rows of $P$ and retain the lexicographically least tuples up to column permutations of $P$ followed by normalization. This covers all possibilities because $Q$ and $X$ have yet to be enumerated.
2. In $Q$, pin the first row to the first mask of the prescribed weight by an independent column permutation. Generate all next masks whose intersections agree with the corresponding intersections of $P$. Repeated $P$ masks force repeated $Q$ masks by equality of their overlap with their weight. Discard any common column word between $P$ and $Q$ and retain representatives up to the column permutations fixing the pinned mask.
3. No disjoint partners occur for $k=5$. For $k=6$ there is no residual table $X$. For $k=4$, $X$ has zero, two or four columns, each row balanced. Generate all such rows up to permutations of the residual columns. Sorting the residual masks among adjacent equal paired rows is legal by exchanging these rows. Retaining only lexicographically minimal prefixes under column permutations preserves coverage, since any smaller transformed prefix would also reduce the full tuple after sorting within equal-row runs.
4. Compute $F$ on $2P+X$, $P+Q+X$, $2Q+X$. For each color subset $B$, write $p_i(B),q_i(B)$ for the positive and negative cardinalities at row $i$. The signed sum
$$
 \frac1{(2m-2s)!}\sum_{B\subseteq[2m]}(-1)^{2m-|B|}|B|^{2m-2s}\prod_i p_i(B)q_i(B)
$$
counts assignments by inclusion–exclusion after adjoining $2m-2s$ unrestricted slots, then forgetting their order. Finally put $e=\sum_{|T|=3}(\sum_w u(w)\chi_T(w))^2$. By (1) test the integer
$$
 2(m)_s^2D^2_u G=2(m-s+1)D^2_u F +(m-2)(m-3)_{s-3}^2 e .
$$

These reductions need not give mutually inequivalent representatives. The table reports the number tested, and the minimum integer from the last display across the nonempty cases for that $m,s$.

| $m$ | $s$ | $k=4$ | $k=5$ | $k=6$ | Minimum |
|---:|---:|---:|---:|---:|---:|
| 4 | 4 | 1 | 0 | 0 | 192 |
| 5 | 4 | 8 | 0 | 0 | 384 |
| 5 | 5 | 24 | 0 | 0 | 1,728 |
| 6 | 4 | 60 | 0 | 1 | 576 |
| 6 | 5 | 468 | 0 | 3 | 9,216 |
| 6 | 6 | 2,442 | 0 | 7 | 27,648 |

All 3,014 tests are positive. The integer threshold is a statement about two-sided feasible moves, not about the Hessian on an unconstrained real extension.

## Replay

The two scripts require Python 3.10 or later with assertions enabled. The examples use zero bits for positive signs. The exhaustive search uses masks for the selected side, and flipping that convention does not affect squared triple differences. No seed, floating point or external input is used.

~~~sh
set -eu
out=$(mktemp -d)
printf '%s\n' "$out"
python3 enumerate_trades.py > "$out/trades.jsonl"
cmp trades.jsonl "$out/trades.jsonl"
python3 gap.py > "$out/gap.json"
cmp gap.json "$out/gap.json"
~~~
