# An exact curvature formula in the multiplicity of a cut

## Setup

On $2m$ distinguishable colors, a cut divides the colors into two halves of size $m$. It is identified with its complement. Each label in a list $J$ of $q\le m$ cuts requires an edge across its cut. Let $F_J$ count lists of such edges with all endpoints distinct, $(m)_q=m!/(m-q)!$, and $f_J=F_J/(m)_q^2$. Put
$$
H_J=\sum_{i<j\in J}\frac{2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
+(m-q+1)(f_J-1),\qquad G_J=H_J-\sum_{|T|=3,\ T\subseteq J}H_T,
$$
where $\delta_{ij}$ is the number of colors positive at $i$ and negative at $j$. All subsets select labels with their multiplicities. The same $m$ is used throughout. For at most three labels $G=0$. Indeed one edge at the first cut reduces the possible number of edges at the second cut from $(m-1)^2$ by one precisely when both endpoints lie in the same half there. There are $2\delta_{ij}(m-\delta_{ij})$ such edges.

## The curvature identity

Fix any other cut $A$ and write $JA^p$ for adjoining $p$ copies to $J$. In a matching $M$ for $J$, write $j_M$ for the absolute difference between the number of used positive colors in $A$ and $q$. Thus $j_M$ is also half the absolute imbalance of the residual colors. Let $b=m-q\ge2$. Then
$$
 \boxed{G_{JAA}-2G_{JA}+G_J=
 \frac{\sum_{M}j_M^2(j_M^2-1)}{(m)_q^2\,b^2(b-1)}.} \tag{1}
$$
Consequently $p\mapsto G_{JA^p}$ is convex on its entire feasible integer interval. Curvature is strict precisely when some matching leaves an imbalance of at least four.

**Proof.** A triple $AAi$ has $H_{AAi}=0$. In fact first choose an edge for $i$, and let $u=0,1$ be its absolute half-imbalance at $A$. After $p$ further copies of $A$ the normalized extension factor is
$$
 \frac{(m-1+u)_p(m-1-u)_p}{(m-1)_p^2}
 =1-\frac{pu}{(m-1)(m-p)}.
$$
Averaging over the first edge and using $\mathbb E u=2\delta_{Ai}(m-\delta_{Ai})/m^2$ proves $H_{iA^p}=0$ for all feasible $p$. Hence pairs and triples in $G_{JA^p}$ contribute only affine terms. The remaining non-affine part consists of $(m-q-p+1)f_{JA^p}$.

For a matching of $J$ with $j=j_M$, the residual halves have sizes $b+j,b-j$. The count for $p$ copies is $(b+j)_p(b-j)_p$. At $p=0,1,2$, the contributions after removing the common factor $1/(m)_q^2$ are
$$
 b+1,\qquad b\frac{b^2-j^2}{b^2},\qquad
 (b-1)\frac{(b^2-j^2)((b-1)^2-j^2)}{b^2(b-1)^2}.
$$
Their second difference is precisely the summand of (1) divided by $b^2(b-1)$. Replacing $J$ by $JA^h$ proves the result at every feasible integer step. The integrality of $j$ is essential for the nonnegative sign.

The identity also describes which repeated labels first matter. Telescoping gives
$$
 G_{JA^p}=G_J+p(G_{JA}-G_J)+\sum_{h=0}^{p-2}(p-1-h)\Delta_A^2G_{JA^h}.
$$
A nonnegative initial slope can therefore be propagated indefinitely up to the available color count. Convexity by itself does not determine that slope.

## Two arbitrary outliers

Let $m\ge4$ and $p\ge2$ with $p+2\le m$. For cuts $A,B,C$ let $N_A(B,C)$ count disjoint labeled crossing edges at $B,C$ for which all four endpoints lie together in one half of $A$. Then
$$
 \boxed{G_{BCA^p}=\frac{6p(p-1)N_A(B,C)}
 {(m)_2^2(m-2)(m-3)(m-p)}.} \tag{2}
$$

To prove this, start by choosing the two edges for $B,C$. The imbalance index $j$ is $0,1$ or $2$. Set $b=m-2$ and $d=b-p$. After multiplying the normalized extension factor by $d+1$, the contributions for $j=0,1$ are affine, respectively $d+1$ and $(b+1)d/b$. For $j=2$ the contribution is
$$
 \frac{(b+1)(b+2)}{b(b-1)}\frac{d(d-1)}{d+2}
 =\frac{(b+1)(b+2)}{b(b-1)}\left(d-3+\frac6{d+2}\right).
$$
Since $G_{BC}=G_{BCA}=0$, remove the affine interpolant at $p=0,1$. The residual of $1/(m-p)$ is $p(p-1)/[m(m-1)(m-p)]$. This gives (2).

If either $B$ or $C$ is $A$, then $N_A(B,C)=0$. Otherwise their restrictions to each half of $A$ are nonconstant. Within a half, two nonconstant bipartitions on $m\ge4$ vertices admit disjoint crossing edges unless both are stars at the same singleton. Indeed if the second has both parts of size at least two, its crossing edges can all be met by one first edge only when that first edge is a whole part of size two. Then every first edge would have to be internal to a second part, contradicting connectedness of the complete bipartite first graph. If the second is a star, every first edge must contain its center since the star has at least three leaves. For both halves to fail, $B$ and $C$ must select the same exceptional vertex on each half. Balance then gives the same cut up to complement, at distance one from $A$. This proves the equality classification.

## Two arbitrary types with one further label

For $p,q\ge1$ and $p+q+1\le m$ convexity and the vanishing of $G_{B^q C}$ give
$$
 G_{A^p B^q C}\ \ge\ p G_{AB^q C}\ \ge\ 0 .
$$
The last inequality follows from (2) with the roles of $A,B$ exchanged, or from the three-label identity when $q=1$. If $p+q+1\ge4$, equality holds exactly for all but one label equal, including the constant case, or for exactly two types at distance one. For three types take $q\ge2$ by swapping $A,B$ and use strictness of (2). For two types of multiplicities $u,v\ge2$, write the list as $A^{u-1}B^v A$ and use (2) for the lower bound. At distance one the changing region consists of just two exceptional colors. In every matching of $A,B$ edges the imbalance index at $A$ is at most one, because any $B$ edge that stays in one half of $A$ uses that half's unique exceptional color. Thus (1) vanishes along the entire line and its first two values are zero.

This even gives a conditional extension to three arbitrary outliers $B,C,D$. For $p\ge1$,
$$
 G_{A^pBCD}\ge pG_{ABCD}.
$$
It suffices to check the right side on four labels. No unconditional assertion about four distinct arbitrary cuts is needed in this note.

## Reproduction and a failed extension

Run the following from this directory.

~~~bash
out=$(mktemp -d)
python3 multiplicity.py > "$out/multiplicity.json"
cmp multiplicity.json "$out/multiplicity.json"
~~~

The script uses the standard library with exact integers and fractions, with no random seed. It compares (1) on 802 inputs, (2) on 766 inputs and the two-types-plus-one theorem on 464 inputs. For $m=4$ it tries every background of size up to two up to complement and label order with $A$ fixed. Larger cases are deterministic checks. The proofs do not require this computation.

A tempting strengthening would make every matching's contribution to (1) nondecreasing under the addition of a different cut. This fails already for $b=j=3$. The six residual colors occupy the same half of $A$. A new cut splitting them three against three gives nine extensions, each with $j'=2$. A termwise lower bound would require $9\cdot 2^2(2^2-1)\ge 2\cdot1\cdot3^2(3^2-1)$, i.e. $108\ge144$. Such a residual table is realized at $m=6$ by using all six negative colors of $A$ in three disjoint edges and taking the new cut balanced on each half. Any monotonicity proof along different rows would have to compare the masses at different imbalances.

