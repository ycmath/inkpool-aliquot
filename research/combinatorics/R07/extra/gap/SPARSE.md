# When four occupied words force descent

Use the two-row notation of GAP.md. The curvature in (4) may be bounded by the outside pair distances alone. This gives a structural test using a single occupied two-dimensional coordinate face.

**Theorem.** Assume $r=s-2\ge2$ and $b=m-2\ge16r^2$. Orient the outside rows so that the fixed face word $y$ is all positive. If either of the following conditions holds, then the triple-corrected gap $G$ has strictly negative second difference along the face.

1. All outside distances $\delta_{ij}\le b-16$ and some $\delta_{ij}>0$.
2. The mean of the outside distances $D_{ij}=\min(\delta_{ij},m-\delta_{ij})$ is at least 36.

The constants are sufficient. The two tests cover different regimes, with the first able to use even a single exchange. A global minimizer cannot contain this face under either condition. From any counterexample, moving to a minimizing endpoint preserves a counterexample and removes at least one word from its support. The move need only preserve balance because the comparison here is for $G$ itself. At any minimizer with a complete two-face the outside diameter in $D$ is less than $18r$. Indeed $D$ is the distance on half-sets modulo complement. Summing the triangle inequality over all third vertices gives $\sum_{i<j}D_{ij}\ge(r-1)\max_{i<j}D_{ij}$.

## 1. An exact recursion around identical outside cuts

Write $U=b^2-4$. Independently choose one uniform crossing edge for each outside label in a fixed order, without forbidding intersections between labels. Let $A_j$ be the event that the first $j$ edges are disjoint. Then

$$
 f_j=\frac{U^j\Pr(A_j)}{(b)_j^2}
$$

is the normalized count on these rows, so that $f_0=1$ and $f_r=f_R$. For the next row, indexed by $j+1$, let $\beta_i$ be the average of its two signs on edge $i$ for $1\le i\le j$. Put $\delta_i=\delta_{i,j+1}$ and $p_i=\Pr(\beta_i\ne0)$. Directly counting edges as in (5) gives

$$
 p_i=\frac{2\delta_i(b-\delta_i)}{U},
 \qquad \mathbb E\beta_i=-\frac{4\delta_i}{U}.
$$

The remaining imbalance in the next row on $A_j$ is $-2-\sum_i\beta_i$. With $Q_j=(2+\sum_i\beta_i)^2-4$ and $l_j=1-4/(b-j)^2$, the recursion is

$$
 f_{j+1}=l_j f_j-\frac{U^j}{(b)_{j+1}^2}\mathbb E[\mathbf1_{A_j}Q_j].
$$

If all outside cuts coincide, $f_r=\prod_j l_j$ and inserting this in (4) gives $L_0=6r(r-1)/[(b-1)(d+2)]$ by telescoping. In general,

$$
 L=L_0-\sum_{j=1}^{r-1}W_j \mathbb E[\mathbf1_{A_j} Q_j],
 \qquad
 W_j=\frac{b(d+1) U^j}{(b)_{j+1}^2}\prod_{k=j+1}^{r-1}l_k . \tag{6}
$$

## 2. Conditional collision estimates

Write $A_{-i}$ for disjointness within the first $j$ edges after ignoring edge $i$, and similarly $A_{-ik}$. A fixed color belongs to any independent edge with probability at most $1/(b-2)$. Conditioning on edge $i$ instead, the probability it meets the other edges given $A_{-i}$ requires care. Conditional disjointness can bias their distribution. The following bound avoids that bias.

For each $k\ne i$, condition first on all edges except $i,k$. Requiring $A_{-ik}$, the probability edge $k$ meets a fixed edge $i$ is at most $2/(b-2)$. Also

$$
 \Pr(A_{-i})\ge\left(1-\frac{2(j-2)}{b-2}\right)\Pr(A_{-ik}).
$$

Hence, conditional on $A_{-i}$ and any fixed edge $i$, the chance of a collision with edge $i$ is at most $2(j-1)/(b-2j+2)$. Since $4\beta_i+\beta_i^2$ is zero off an event of probability $p_i$ and has magnitude at most five,

$$
 \mathbb E[\mathbf1_{A_j}(4\beta_i+\beta_i^2)]
 \ge \Pr(A_{-i})p_i
 \left[1-\frac{8}{b-\delta_i}-\frac{10(j-1)}{b-2j+2}\right].
$$

For each ordered pair $i\ne k$, the independent expectation $\mathbb E[\beta_i\beta_k]$ is nonnegative. Given $A_{-ik}$, conditional on the other edges and integrating over $i,k$, we bound the absolute contribution lost to collisions touching these two edges. Edge $i$ may meet a background edge, edge $k$ may meet a background edge, or they may meet each other. For a background collision of $i$, we must keep the factor $p_i$. To do this, condition on $i$ and use the same argument as above for the $j-2$ background edges. The cost is at most $2(j-2)p_i/(b-2j+4)$, averaged over the disjoint background. For the remaining collisions, conditional on the background and $i$, edge $k$ meets at most $2(j-1)$ specified colors, costing at most $2(j-1)p_i/(b-2)$. Consequently

$$
 \mathbb E[\mathbf1_{A_j}\beta_i\beta_k]
 \ge-\Pr(A_{-i})p_i \frac{b-2}{b-2j+2}
 \left(\frac{2(j-2)}{b-2j+4}+\frac{2(j-1)}{b-2}\right).
$$

This and the single-edge bound imply
$$
 \mathbb E[\mathbf1_{A_j}Q_j]\ge
 \sum_{i=1}^j \Pr(A_{-i})p_i
 \left(1-\frac{8}{b-\delta_i}-\frac{4(j^2-1)}{b-4j}\right). \tag{7}
$$

Indeed, the two denominators in the cross cost can be replaced by $b-4j$ since $(b-2j+2)(b-2j+4)/(b-2)\ge b-4j$. The total numerator is $(j-1)(10+2(j-2)+2(j-1))=4(j^2-1)$. At $j=1$ only the independent single-edge term is present.

## 3. Uniform constants

The last error in (7) is at most $1/4$ for $1\le j\le r-1$ and $b\ge16r^2$. In (6) the weights satisfy

$$
  \frac45\le W_j\Pr(A_{-i})\le\frac87 .
$$

For the upper bound, $W_j\le(b/(d+1))^{2j+2}\le (1-2r(r-1)/b)^{-1}\le8/7$. For the lower bound, $U^j/(b)_j^2\ge1-4r/b^2\ge63/64$, $\prod_{k>j}l_k\ge1-4r/(d+1)^2\ge63/64$, and $b(d+1)/(b-j)^2\ge31/32$. A union bound gives $\Pr(A_{-i})\ge1-(j-1)(j-2)/(b-2)\ge15/16$. Finally $L_0\le3/(8b)$ since $(b-1)(d+2)\ge b^2(1-1/r)$.

Under condition 1 every bracket in (7) is at least $1/4$, and some $p_i\ge2(b-1)/U$. Hence
$$
 L\le\frac{3}{8b}-\frac{2(b-1)}{5U}<0
$$
for $b\ge64$.

Without condition 1 we still have
$$
 L\le\frac{3}{8b}-\frac2U\sum_{i<j}
 \left[\frac35\delta_{ij}(b-\delta_{ij})-\frac{64}{7}\delta_{ij}\right].
$$
Since $\delta_{ij}(b-\delta_{ij})\ge bD_{ij}/2-2b$ and $\delta_{ij}\le b$, this implies
$$
 L\le\frac{3}{8b}-\frac bU
 \left[\frac35\sum_{i<j}D_{ij}-\frac{724}{35}\binom r2\right] .
$$
Condition 2 makes the bracket at least $32\binom r2/35$, proving strict negativity.

The formula is analytic. The exact finite examples in gap.py check both signs without relying on the estimates above.
