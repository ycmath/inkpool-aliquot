# Two reductions for crossing selections

These statements use the notation in crossing.md. Both concern the number $X_T$ of selections meeting both sides of the upper root. The statements do not compare the selections confined to one side.

## Depth reduction for any number of colors

Fix an integer $d\ge0$, set $T=2k+d$, and write $m$ for the number of occupied cells. Let $e$ be the number of upper internal vertices touched beyond the $2k-1$ on a chosen pair of opposite paths. The upper cost is $2k-m+e$. Hence the total number of local uncovered blocks is at most $m+d-e$. Each color is uncovered in exactly $m-1$ cells. The dyadic block sizes therefore sum to $(m-1)r$. Merge equal smallest sizes until only $m-1$ sizes $r$ remain. At each step, divisibility by twice the current smallest size guarantees a partner. The number of merges is at most $d+1-e$, so every original size is at least $r/2^{d+1-e}$. The outcome can depend only on the color sets of the blocks at depth $\min(q,d+1-e)$ in each cell.

If $m\ge3$ the local cost is at least $2m-1$, whence $e\le d-m+1$. On either side of the root, if two occupied cells have common ancestor of height $u$, their paths contribute at least $u-1$ extra upper vertices. Thus $u\le e+1\le d-1$. Put $h=\max(0,d-1)$ and suppose $k\ge h+1$. Every crossing selection meeting the cap occupies exactly one height-$h$ block on either side, also when $m=2$. Deleting the two empty stretches above these blocks reduces cost by exactly $2(k-h-1)$. Consequently
$$
\max X_{2k+d}(k,r)=2^{2(k-h-1)}\max X_{2(h+1)+d}(h+1,r).
$$
The upper bound sums over the pairs of blocks, and copying an optimal left block throughout one side and its partner throughout the other attains it. This equality leaves $r$ unchanged. Compressing the colors into fewer common labels requires additional justification when their block partitions differ.

## Eight colors, offsets three through eight

Take $r=8$ and $3\le d\le8$, $k\ge d$. An opposite pair $x,y$ has $a_{xy}=4-|M_x\cap M_y|$, $b_{xy}=\mathbf1_{H_x\ne H_y}$. Let $D_{xy}$ count the unordered pairs of colors whose costs in the two cells differ. This is a Hamming distance. Write $n_{\ne}$ for the number of opposite pairs with different local cell types, equivalent to $a+b>0$. Let $X^0$ denote the aligned layout. Then
$$
X^0_{2k+d}-X_{2k+d}\ge c_d n_{\ne},\qquad
(c_3,c_4,c_5,c_6,c_7,c_8)=(16,16,56,112,128,176).
$$

**Pairs and triples.** For a triple with singleton side $x$ and two cells $y,z$ on the opposite side, write $L_s$ for the loss from alignment of the local count of all assignments into those three cells with summed local costs at most $s$. The following finite inequality suffices.
$$
L_s\ge\alpha_s(a_{xy}+a_{xz})+\beta_s(b_{xy}+b_{xz}).
$$

| $s$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\alpha_s$ | 1 | 1 | 10 | −3 | −14 | −56 | −20 |
| $\beta_s$ | 0 | 8 | −8 | 12 | 0 | −6 | −88 |

Outside this range the loss is zero. The finite check fixes the first cell by relabeling and tests all $315^2$ combinations for the other cells. It counts disjoint nonempty masks using a polynomial in base $8192$, above the total of $3^8-3\cdot2^8+3=5796$ surjections. Integer coefficients were chosen after exploratory inspection. The proof uses the exhaustive minima in higher_checks/triples.csv and does not claim an optimal choice.

When the common ancestor of $y,z$ has height $u$, the extra upper cost is encoded by $e=u-1$, so $s=d+4-u$. Each opposite pair occurs in $2^u$ such triples, since the third cell can join either endpoint. Hence each pair is assigned weight
$$
(U_d,V_d)=\sum_{u=1}^{d-1}2^u(\alpha_{d+4-u},\beta_{d+4-u}).
$$
Adding the exact two-cell loss at budget $d+2$ gives the following minimum over distinct cell types.

| $d$ | $U_d$ | $V_d$ | minimum |
|---|---:|---:|---:|
| 3 | 6 | 16 | 16 |
| 4 | 32 | 16 | 16 |
| 5 | 58 | 56 | 56 |
| 6 | 88 | 112 | 112 |
| 7 | 64 | 212 | 128 |
| 8 | 88 | 248 | 176 |

**Four occupied cells.** Here the local budget is $s=d+4-e$. The four-cell enumeration in local.cpp gives loss at least zero for $s\le11$, at least $2\sum D$ for $s=10$, and at least $-12\sum D$ for $s=12$. The sum runs over all six pairs in the four-set. Only $d=8,e=0$ can reach 12. Such four-sets consist of one sibling pair on each side, and each opposite pair occurs in exactly one such set. By the triangle inequality the sum of the two within-side distances is at most the sum of the four opposite distances. The total loss for these sets is at least $-24\sum_{\rm opposite}D$.

Retain only the $2+2$ four-sets of budget ten in which the two within-side common ancestor heights are $(1,3),(2,2)$ or $(3,1)$. These have $e=2$. Each opposite pair occurs $4+4+4=12$ times. Their loss is at least $24\sum_{\rm opposite}D$, enough to compensate the previous estimate.

**Five or more occupied cells.** Each extra internal vertex can supply at most one additional cell beyond the four children of the two bottom vertices of the two original paths. In particular $e\ge m-4$ for $m\ge4$. Thus the local budget is at most $d+4\le12$. With five occupied cells, budget 12 allows only three cherries and two singletons. For fixed cells assigned the cherries there are at most $4\cdot3\cdot2$ sequential choices, since each next matching has at most half as many remaining edges as there are unused colors. The two remaining colors can be assigned either way. Aligned cells attain this bound. For at least six occupied cells there must be at least four singletons. These consume all twelve units on their own, leaving none for the remaining nonempty cells.

This proves the asserted bound. The enumeration of pairs and triples uses Python 3.10+ and the standard library. Run `python higher.py new_directory` beside crossing.py. It does not overwrite existing directories. The four-cell checks use the corresponding rows of the separate local.csv computed by local.cpp. No random seed is used.
