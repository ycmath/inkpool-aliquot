# Root-crossing selections at the first three active caps

Let the upper tree have height $k\ge2$. Each of its $2^k$ leaves is a perfect cell with $r=2^q\ge8$ leaves, one per color. Choose one leaf of each color. The cost is the count of maximal subtrees disjoint from the selected leaves. Let $X_T$ count selections of cost at most $T$ that meet both children of the upper root. Let $P=2^{2k-2}$ count pairs of cells on opposite sides. Call the color sets of the eight depth-three subtrees of a cell its eighths. Define quarters and halves analogously.

**Theorem.** At the first three active caps, the maxima of $X_T$ are
$$
\begin{array}{c|ccc}
T & 2k & 2k+1 & 2k+2\\
\hline
\max X_T & 2P & 12P & 58P\\
X_T\text{ with aligned cells} & 2P & 10P & 58P .
\end{array}
$$
At $2k$ equality requires and suffices that all cells have the same unordered pair of halves. At $2k+1$ all cells must share the same four quarters, and no pair across the root may have the same halves. At $2k+2$ equality requires and suffices that all cells have the same quarters and the same eighths. More strongly, let $N_{xy}$ be the number of complementary selections in opposite cells $x,y$ with combined local cost at most four, both selections nonempty. Then
$$
X_{2k+2}\le58P-\sum_{x,y\text{ opposite}}|46-N_{xy}|,
$$
where pairs are counted once. The coefficient of the penalty is sharp. These claims concern only selections meeting both root children. If each side is internally uniform, the remaining selections have the same counts by color relabeling.

## Reduction to two or three cells

Suppose a crossing selection occupies $m$ cells. Two paths on opposite sides touch $2k-1$ internal vertices in the upper tree. Its cost is the number of touched internal vertices plus $1-m$, so at least $2k-m$. Each occupied cell has positive local cost, and cost one needs at least $r/2$ selected colors. For $m\ge3$ at most one occupied cell can cost one. Thus total cost is at least $2k+m-1$. For $m=3$, equality requires two cells that are siblings and a third on the opposite side. Their local costs must be $(1,2,2)$. A nonempty selection of cost two contains at least $r/4$ colors, since its complement is a disjoint union of two dyadic blocks with sum less than $r$. Hence the three selections are a half and two quarters. Conversely every such assignment to a crossing sibling triple is counted at $2k+2$.

For $m=2$ the upper cost is $2k-2$. The two color sets are complementary. Thus all uncovered blocks in the two cells together partition the colors. With at most $b$ blocks their smallest size is at least $r/2^{b-1}$. Indeed, the two smallest sizes coincide by divisibility, so they can be merged until a single size remains. The smallest size can be doubled at most $b-1$ times. For local budget $b=2$ this gives two half choices precisely when the halves agree. For $b=3$ a selection of a quarter with complementary three quarters requires the same quarter in both cells. There are at most eight oriented choices, all attained exactly for a common quarter partition. Selections of two halves require one half of cost one and the complementary half of cost at most two, giving at most four assignments, or two when the halves agree. A common quarter partition with different groupings attains four. This proves the first two columns and excludes crossings below $2k$.

## Pair count at local budget four

Both selections are unions of eighths in their respective cells. If the two partitions into eighths differ, match the eight blocks of one cell with those of the other along nonempty intersections. This is possible by Hall's theorem, as equal block sizes imply the neighborhood condition. We may also obtain such a matching by decomposing the regular bipartite multigraph with one edge per color. In every valid selection the sets are complementary on matched blocks. Identifying each matched pair with a single atom therefore gives an injection into the corresponding eight-color problem, preserving costs. If the two partitions differ, at least two eighths on each side are absent on the other side. Thus at least four assignments with sizes $1,7$ or $7,1$ counted on the eight atoms are lost. If the partitions agree, this correspondence is exact.

On eight atoms let $M_x$ be the matching of four quarters, $H_x$ the two halves and $A_x$ the six unions of two edges of $M_x$. Write $a=|M_x\cap M_y|$, $I=|A_x\cap A_y|$, $b$ for the number of edges of $M_x$ meeting both halves of $y$, and $c$ for the reverse count. Count both orientations, counting each assignment only once.
 
| Sizes | Passes | Explanation |
|---|---:|---|
| 1, 7 | $16$ | Every singleton works. |
| 2, 6 | $16-2a-b-c$ | A selected edge of $M_x$ works. A nonedge must lie inside a half of $x$ and be an edge of $M_y$. |
| 3, 5 | $16-2(b+c)$ | The selected triple in $x$ must lie inside a half of $x$ and contain an edge of $M_y$. Each such edge has two completions. |
| 4, 4 | $I+2\mathbf1_{b=2}+2\mathbf1_{c=2}$ | For a four-set, costs at most one, two, three mean respectively a half, a union of two edges, containment of at least one edge. Complementation preserves these tests. |

The resulting gain relative to 46 is
$$
g=2+I-2a-d(b)-d(c),\qquad (d(0),d(2),d(4))=(0,4,12).
$$
Common unions are unions of components in the two-matchings graph. Its component sizes partition 8 into even parts, giving the possibilities
$$
(a,I)\in\{(4,6),(2,2),(1,0),(0,2),(0,0)\}.
$$
Positive gain requires $b=c=0$, hence $H_x,H_y\subseteq A_x\cap A_y$ and $I\ge2$. The only positive case is $a=0$, $I=2$ and $H_x=H_y$. Its gain is four. The preceding injection excludes any positive gain for unequal eighth partitions. Thus a positive pair has identical halves and disjoint collections of quarters.

## Triple losses pay for every positive pair twice

For each crossing sibling triple define $J_x$ as the number of assignments in which $x$ supplies the half and $y,z$ each supply one quarter. Each quarter in $y$ has at most one completion, so $J_x\le4$. Equality forces the quarters of $y$ to refine the halves of $x$, and the completing quarters in $z$ must then be exactly the quarters of $y$. Consequently the loss $L=12-J_x-J_y-J_z$ is nonnegative and vanishes precisely when the three cells have identical quarter partitions.

Let $p$ count the positive pairs among the **two opposite-side pairs** in this triple. We claim $L\ge4p$. If $xy$ is positive, cells $x,y$ have identical halves. Hence $J_x=|M_y\cap M_z|$ and $J_y=|M_x\cap M_z|$, where $M$ now denotes actual sets of quarters. These sum to at most four, since $M_x,M_y$ are disjoint. If two pairs are positive, all three have the same halves. Two of the three intersection counts vanish, so $L\ge8$.

Each opposite pair belongs to exactly two such triples. There are $P$ triples since each triple contains two opposite pairs. Their combined loss is at least twice the sum of all positive pair gains. This proves the stated inequality. Attaining $58P$ requires all pair gains and all triple losses to vanish. The latter forces common quarters throughout. A matching of eighths along intersections then identifies identical quarters on eight atoms, giving pair count 46 there. Any disagreement of eighths therefore forces strict loss. Conversely common quarters and eighths attain the bound regardless of the half groupings.

For sharpness use the eight blocks in order 01234567 throughout the left side and 02134657 throughout the right. The halves agree, and no quarter is shared. Each pair gains four and every triple loses eight, so $X_{2k+2}=54P$ and the penalty is tight.

## Reproducibility

The proof uses no enumeration. The deterministic companion check uses Python 3.10+ with no dependencies. Run `python crossing.py new_directory` from this directory. The supplied output is in `crossing_checks/`. The reference cell is fixed by color symmetry, and all 315 cell types up to internal child swaps are used for the second and third cells. The script checks 315 count formulas and 99,225 triple inequalities. No random seed is used. These finite checks concern eight colors. Extension to all powers of two at least eight uses the matching argument above.
