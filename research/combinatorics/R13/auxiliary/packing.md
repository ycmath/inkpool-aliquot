# Selecting the comparison graph by its local independent sets

**Claim.** For every real probability law on ten signs, uniform on any four signs,
$$
V_5<293/50=5.86.
$$
No rounding bound, conditional cell lemma, linear program, or assumption on fixed products is used.

## A general weighted packing inequality

Let $E,F$ be symmetric loopless graphs on a finite common set, with neighborhoods $S(x)$ and $N(x)$. Let $a$ bound the independence number in $F$ of each $S(x)$, and $b$ bound the independence number in $F$ of $S(x)\cap S(z)$ for $z\in N(x)$. For arbitrary nonnegative masses $p_x$, define ordered pair masses $P_E,P_F$ for the two graphs and $P_0=\sum p_x^2$. Then
$$
                  P_E\le aP_0+bP_F.                                    \tag{1}
$$
Discard zero masses. For $y\in S(x)$ put
$$
 U_{xy}=\sum_{z\in S(x)\cap N(y)}p_z,\qquad
 u_{xy}=p_y/(p_y+U_{xy}).
$$
On a fixed shell $S(x)$ attach independent exponential clocks of rates $p_y$. The vertices whose clocks ring before all their $F$-neighbors in this shell form an independent set and the probability of selection is $u_{xy}$. Consequently the sum of these probabilities over any subset of the shell is at most that subset's independence number in $F$. No independence across different shells is needed.

Now apply $2p_xp_y\le p_x^2u_{xy}/u_{yx}+p_y^2u_{yx}/u_{xy}$ and sum over ordered $E$-edges. The right side after dividing by two becomes
$$
 \sum_xp_x^2\sum_{y\in S(x)}u_{xy}
 +\sum_x\sum_{z\in N(x)}p_xp_z\sum_{y\in S(x)\cap S(z)}u_{xy}.
$$
The two separate independent-set bounds prove (1). In particular, in the error term one pays the independence number of a common shell, even if many of its points have nonzero masses.

## Distance three against distance two

On the ordinary eleven-dimensional cube take $E$ at distance 3 and $F$ at distance 2. On a radius-3 shell an independent family of triples uses any pair at most once. Eighteen triples would leave just one unused pair out of 55, impossible as the unused degrees at all vertices are even. Hence $a=17$. A common radius-3 shell at centers two apart consists of one position from the two differing positions and two from the other nine. For each of the first two choices, the selected pairs in an independent family must be disjoint. Thus $b=2\lfloor9/2\rfloor=8$ works. With $P_j$ the probability of distance $j$ for two independent draws, (1) gives
$$
                      P_3\le17P_0+8P_2.                              \tag{2}
$$
The inequality uses the actual third shell. It does not treat cardinalities in a fractional relaxation as integers.

## The degree-ten moment forced by packing

Lift the ten signs to $Y=(U,UX)$ with an independent fair sign $U$. The law is even and uniform through strength five. Write $F_j$ for its Fourier level $j$ in the density $D=1+F_6+F_8+F_{10}$ relative to uniform. Expectations below use the lifted law. Put
$$
 l=\mathbb E F_6=V_5+V_6,\quad v=\mathbb E F_8=V_7+V_8,\quad
 w=\mathbb E F_{10}=V_9+V_{10}.
$$
Here $V_i$ refers to the sum of squared $i$-product means of the original ten signs. Define $D_j(y)$ as the sum of $D$ over all words at distance $j$ from $y$, so $\mathbb E D_j=2048P_j$. Set $Z=D_1$ and $z=\mathbb E Z$. The distance sums on constant, sixth, eighth and tenth levels have multipliers
$$
\begin{array}{c|rrrr}
 j&0&6&8&10\\\hline
0&1&1&1&1\\
1&11&-1&-5&-9\\
2&55&-5&7&35\\
3&165&5&5&-75
\end{array}.
$$
They follow by choosing how many of the flipped positions occur in the product. In particular,
$$
 z=11-l-5v-9w,\qquad D_2=5Z+32F_8+80F_{10}.
$$
Substitution into (2) gives $16\le28z+208v+624w$.

For $\delta=6-V_5$, $2\delta\ge z+4v+8w+2V_9$. Indeed the difference equals
$1-V_5+V_6-V_7+V_8-V_9+V_{10}+2V_7$,
where the first alternating sum through $V_{10}$ is the nonnegative expectation of the original density evaluated at $-X$.

## A local test that contradicts too much tenth level

Write $F_{10}=(\prod_iY_i)\sum_i d_iY_i$, where $\sum d_i^2=w$. Suppose $\delta\le d=7/50$. Then $w\ge1/13-d/2>0$. Put $H=F_{10}/\sqrt w$. We have
$$
 |H|\le\sqrt{11},\quad \mathbb E H^2=1,\quad \mathbb E H^4\le3,
 \quad \mathbb E[F_8H]=0,\quad \mathbb E F_8^2\le(11/3)v.
$$

Let $\rho=V_9/w$. This is the proportion of squared coefficients $d_i^2$ at positions other than the reference, since the coefficient missing the reference is the original full product. Thus
$$
\mathbb E H^4=3-2\sum_i d_i^4/w^2 \le 1+4\rho-2\rho^2.
$$
This uses independence through degree four. The product of two complementary monomials of degrees 8 and 10 has degree 2 or 4. For the last bound on the eighth level, strip the full product from $F_8$, leaving a cubic. Select a uniform coordinate and retain all triples containing it, each scaled by $11/3$. The resulting random cubic is unbiased for the original one and its retained monomials are orthonormal. Jensen yields the bound.

Partition $[0,1]$ into 32 intervals $[r,R]=[k/32,(k+1)/32]$. In an interval containing $\rho$ put $s=4R-2R^2$. Hence
$$
 \mathbb E[F_8 H^2]\le v+\sqrt{(11/3)vs},\qquad
 \mathbb E[F_{10} H^2]\le (1+s)w+\sqrt{6vw}.
$$
The first uses $\mathbb E (H^2-1)^2\le s$. For the second expand $\mathbb E F_{10}^3$. The repeated-index terms sum to $3w^2-2\sum d_i^4\le (1+s)w^2$ because the expectation of the product missing position $i$ is $d_i$. The distinct terms are at most $6\sqrt{v\sum_{i<j<k}d_i^2d_j^2d_k^2}\le\sqrt{6vw^3}$, since missing triples have eighth-level coefficients. Divide by $w$.

Test $0\le\mathbb E[D_2(H-t)^2]$ at $t=16/5$. Since $\mathbb E F_{10}H=\sqrt w$, the preceding bounds imply
$$
0\le5z(10/3+t)^2+32(v+\sqrt{(11/3)vs})+
80((1+s)w+\sqrt{6vw})+(32v+80w)t^2-160t\sqrt w.\tag{3}
$$

## Three vertices on each of 32 intervals

The two linear inequalities give
$$
 0\le z,\quad (1-r/2)w\ge w_0+3z/26,\quad
 0\le v\le d/2-z/4-(2+r/2)w,
 \qquad w_0=1/13-d/2.
$$
Use the upper bound on $v$, then replace the two positive radicals in (3) by their upper bounds $(As+11v/(3A))/2$ and $(Cw+6v/C)/2$ with $A=39/100,C=6$. Put $a=\lfloor10^4\sqrt{w_0/(1-r/2)}\rfloor/10^4$ and $b=19/100$. Since $a^2\le w\le b^2$, replace $\sqrt w$ in the negative term by its lower bound $(w+ab)/(a+b)$. This affine majorant is strictly negative at all three vertices of each indicated $(z,w)$ triangle. The accompanying rational check proves negativity, completing the proof. Compactness gives the strict upper bound on the maximum.

## Replay and scope

Run Python 3.10+ with assertions enabled, using only the standard library. The command is **python3 packing.py** and the reference output is **packing.out**. No sampling or random seed. The proof is analytic with a finite rational check. The script also checks the distance multipliers and realizations of both local packing numbers. The initial exploratory relaxation allowing arbitrary consistent triple-distance distributions admitted the old endpoint $V_5=6$ numerically. The lesson was to compare two observed neighborhoods via the same local ordering, instead of assigning an unconstrained conditional histogram to each pair.
