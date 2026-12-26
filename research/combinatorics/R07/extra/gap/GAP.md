# Small face moves for the triple-corrected gap

The full matching count and the corrected lower bound have different curvature. A move on three rows makes the count concave, but makes the gap strictly convex. Two-row moves can have either sign. In a sparse range, inspecting only four occupied words gives a reduction unless all other rows are close. Finally, even on a fixed pair fiber, strict convexity along single three-row moves can coexist with negative curvature along a combined move. This first happens at fourteen colors.

## 1. Counts, normalization and a local identity

Take $s$ labeled balanced cuts on $2m$ distinct colors, $4\le s\le m$. The column of signs on a color is its word. For $J\subseteq I=[s]$, $F_J$ counts disjoint choices, one positive and one negative color for each row in $J$. Set $\delta_{ij}$ to the number of colors positive at $i$ and negative at $j$. With falling factorials, the R6 gap is

$$
H_J=\frac{\sum_{\{i,j\}\subseteq J}2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
 -(m-|J|+1)\left(1-\frac{F_J}{(m)_{|J|}^2}\right),
\qquad G=H_I-\sum_{|J|=3}H_J.
$$

Write $M=m^2(m-1)^2(m-2)$. Use the same $m$ in every $H_J$. Let $C_{ij}$ be half the sum of the sign products on rows $i,j$, and $z_J$ half the sum of the products on the three rows of $J$. The triple formula is

$$
M H_J=\tfrac12\det C_{J,J}-z_J^2. \tag{1}
$$

Here $C_{ii}=m$, $C_{ij}=m-2\delta_{ij}$. A quick way to verify (1) is to use square-zero commuting variables for the six slots. For a subset $A$ of slots, write $q(A)$ for the number of colors compatible with every slot in $A$. When a row is used twice $q=0$, and otherwise it is the sum of the products of $(1+\sigma a_i(c))/2$ over the colors, with $\sigma$ the requested sign. The coefficient counting distinct colors for the slots in $B$ satisfies

$$
U(\varnothing)=1,\qquad U(B)=\sum_{j\in A\subseteq B}
 (-1)^{|A|-1}(|A|-1)!\,q(A)\,U(B\setminus A)
$$

for a fixed $j\in B$. This follows by summing permutation signs over permutations preserving each assignment and taking the cycle through $j$. Using the three one-row sums zero, the pair sums $2C_{ij}$, and the triple sum $2z_J$, substitution gives $F_J=(m)_3^2-(m-1)(m-2)\sum_{i<j\in J}2\delta_{ij}(m-\delta_{ij})+\det C_{J,J}/2-z_J^2$, as claimed.

Fix $t$ varying rows $T$ and one outside word $y$ on $R=I\setminus T$, $r=s-t$. If all $2^t$ words on the face occur, change their multiplicities by $\pm\chi_T(w)$, where $\chi_T$ is the product of signs on $T$. Write $\Delta^2$ for the plus value plus the minus value minus twice the center. Both moves preserve balance for $t\ge2$. Let $B$ be the projected outside table with $2t$ copies of $y$ removed, and put

$$
 f_R=\frac{F_R(B)}{(m-t)_r^2},\qquad 0\le f_R\le1.
$$

Indeed, at step $j$ after $j$ completed rows the two remaining sizes have sum $2(m-t-j)$ and their product is at most $(m-t-j)^2$. The R6 face formula gives

$$
\Delta^2 F_I=(-2)^t((t-1)!)^2 F_R(B). \tag{2}
$$

To see it, give each row two commuting square-zero slot variables $x_{i,\pm}$. The selection polynomial is the product of one plus the sum of compatible slot variables for each color. The signed difference of the two face parity halves is
$(-1)^{t-1}(t-1)!\,(1+\sum_{i\in R} x_{i,y_i})^{2^{t-1}-t}\prod_{i\in T}(x_{i,+}-x_{i,-})$.
Factor the outside term from each color. Alternation forces a single variable per varying row. The coefficient of all positives in the logarithmic difference is $(-1)^{t-1}t!/t$ from just the all-positive word, and exponentiation retains it. Squaring fills the varying slots, giving (2) when multiplied by the common background. All second differences below are constant along the given integer face line because its outside table stays fixed.

### Three rows

All pairs stay fixed. Only $z_T$ changes, by $\pm4$. From (1) and (2),

$$
 \frac{M}{32}\Delta^2 G=1-\frac{m-s+1}{m-2}\,f_R
 \ \ge\ \frac{s-3}{m-2}>0. \tag{3}
$$

Thus an endpoint rule based solely on three-row concavity of $F_I$ is invalid for $G$. The minimum along a complete integer line is attained at the feasible integer or integers closest to the vertex of this strictly convex quadratic.

### Two rows

One pair distance changes by one in each direction. For each of $r$ affected triples, $C_{ij}$ changes by two and $z_J$ changes by two up to sign. The change of the determinant term in (1) has second difference $-4m$, and the term $-z_J^2$ contributes $-8$. With $b=m-2$, $d=b-r=m-s$, it follows that

$$
 \boxed{L=\frac{M}{4}\Delta^2G=4r-b(d+1)(1-f_R).} \tag{4}
$$

Here $B$ is the outside table after **four** copies of $y$ are removed. Orient every outside row so that $y$ is all positive. Each row of $B$ then has $b-2$ positive and $b+2$ negative colors. Its directed distances $\delta_{ij}$ are unchanged by removing the four copies.

**Pair-only corollary.** The same calculation before subtracting triples gives
$$
 \frac M4\Delta^2H_I=-(m-1)(m-2)+(m-s+1)(m-2)f_R
 \le -(s-2)(m-2).
$$
Thus for $s\ge3$ every global minimizer of the pair-only expression has no occupied full two-dimensional coordinate face. Starting from any counterexample one can move to a minimizing endpoint, deleting a word without filling old holes. Repetition terminates. The qualification about coordinate faces matters. For four rows take two copies each of $++++$ and $----$ as background and add $++++,----,++--,--++$. Replacing these last four words by two copies each of the first pair or two copies each of the second gives $H_I$ values $0$ and $1/6$ with central value zero. This repeated-coordinate move has positive second difference. Direct counts in these three cases are respectively 576, 288 and 288.

For $r=2$, put $\delta=\delta_{12}$ in the outside rows. With $U=b^2-4$, there are $U$ first crossing edges. The average of the two signs on that edge in row two, denoted $\beta$, has $\sum\beta=-4\delta$ and $\sum\beta^2=2\delta(b-\delta)$. The second row has $(b-1)^2-(2+\beta)^2$ choices. Therefore

$$
 F_R(B)=U((b-1)^2-4)-2\delta(b-8-\delta),
 \qquad L=\frac{12-2\delta(b-8-\delta)}{b(b-1)}. \tag{5}
$$

The first negative case in this two-outside-row family occurs at $m=16$, for example $\delta=2$. At $m=15,\delta=2$ it is zero. At $m=16,\delta=5$ it is positive. These configurations are realized by the explicit balanced inputs of gap.py.

See SPARSE.md for a general criterion using (4), and THRESHOLD.md for a sharp obstruction to joint convexity. None of these reductions proves the unrestricted nonnegativity of $G$.
