# Two auxiliary results from R1

The main note fixes equal populations and studies the full cap distribution. The two results below change hypotheses. Neither one follows from the eight-color theorem, and neither is needed for its proof. These are paper arguments with finite computations, without Lean certificates.

## A. Four colors with unrestricted populations

Take a perfect binary tree of height $H\ge 2$ with leaf colors in $\{0,1,2,3\}$. Count transversals with cover at most $T$. Set $e=T+3-H$. Without prescribing color frequencies the maximum is zero for $e<1$. For $1\le e\le\min(7,H-1)$ the exact maximum is
$$
2^{H-e-1}a_{e+1},\quad (a_2,\ldots,a_8)=(1,4,32,176,992,5312,27392).
$$
The cyclic layout attains it, so the same result holds for equal populations. The file cap4_h8.cpp contains the integer certificate, including an independent direct recurrence for the cyclic witness.

### Clipping

The internal path union size is $d=C+3$. Four distinct leaves need at least $H+1$ internal vertices since a single root path can contain at most two sibling leaves at its bottom. If their least common ancestor has height $h$, then at least $(H-h)+1+2(h-1)=H+h-1$ vertices are needed. Hence all selected leaves lie in one height-$(e+1)$ block. Removing $H-e-1$ common ancestors leaves local cap $2e-2$. Disjoint blocks add. It remains to solve heights $2,\ldots,8$ at the cap $2H-4$.

### Small block certificates

Use $p_P(I,d)$ for the number of selections of exactly the nonempty color set $I$ once each in a block $P$, with $d$ touched internal vertices. At a branch split the colors between the children in all ways, counting one extra internal vertex even for an empty child (empty state has $d=0$). Write $A_t(P)=\sum_{d\le t+3}p_P([4],d)$. For a height-$h$ block let $x(P)$ be the six entries $p_P(I,h)$ for $|I|=2$, counting sibling pairs. The permutation $J$ takes each pair to its complementary pair.

At the root, a crossing transversal has $d\le 2H-1$, hence exactly $H-1$ internal vertices on each side. Only complementary sibling pairs work. This argument applies for $H\ge3$. For children $P,Q$ the count is
$$
A_{2H-5}(P)+A_{2H-5}(Q)+x(P)^T Jx(Q)
\le \tfrac12(B(P)+B(Q)),
\quad B(P)=2A_{2H-5}(P)+\|x(P)\|^2.
$$
Represent unordered child pairs with repetition by canonical indices. Starting with four leaf types gives 10, 55, 1540 and 1186570 types at heights 1 through 4. Compute the direct maxima for $H=2,3,4$ and the bound for $H=3,4,5$. The independent cyclic counts meet each upper bound.

### Propagating a bound down to height four

At depth $j\ge1$ replace the local expression $2A_{2H-4-j}+\|x\|^2$ by its two child expressions and a crossing term. Each child has height $l=H-j-1$. Cross selections must have $d_L+d_R\le2l+j$. Since $d_L,d_R\ge l$, each child selection is contained in a single height-$(j+1)$ block by the clipping argument, also valid for a singleton. Stripping $l-j-1$ ancestors per side leaves $d'_L+d'_R\le3j+2$. This step is used only for $j\le H-5$, $H\le8$, so $l\ge j+1$. The extra term from the squared norm is included in
$$
D_j(U,V)=x(U)\cdot x(V)+
\sum_{\varnothing\ne I\subsetneq[4]}\sum_{a+b\le3j+2}p_U(I,a)p_V(I^c,b).
$$
Thus the crossing term is $2\sum_{U,V}D_j(U,V)$ over the two sides. For a height-four block $P$, let $S_j(P)=\max_V\sum_{U\subset P}D_j(U,V)$ using aligned blocks of height $j+1$ in that sum. At $j=1,2$ the maximum ranges over 55 and 1540 types. Bound the crossing sum first by rows and then by columns and add the two estimates. This charges each height-four block $2^{H-2j-2} S_j(P)$, the factor being the number of height-$(j+1)$ blocks in the opposite child.

For $H=6$, maximize $2A_6+\|x\|^2+4S_1$ over all height-four types. The result 496 is multiplied by 2 blocks per root half. For $H=7$, the maximum of $2A_7+\|x\|^2+8S_1+2S_2$ is 1328, multiplied by 4. In both cases this meets the cyclic witness.

### Last coupled pair at height eight

Set $w(P)=2A_8(P)+\|x(P)\|^2+16S_1(P)+4S_2(P)$. At depth three the children are height-four blocks. We need
$$
w(P)+w(Q)+2D_3(P,Q)\le6848.
$$
There are four such pairs per root half. For a block define $x,y,z$ as the pair vectors at $d=4,5,6$, $s$ as the vector for all pairs, $c$ as the four color counts and $t$ as the triple counts at $d\le7$ indexed by missing color. Primes denote the other block. Directly splitting at $a+b\le11$ gives
$$
D_3=x^T(I-J)x'+x^TJs'+s^TJx'
 +(y+z)^TJ(y'+z')-z^TJz'+c^Tt'+t^Tc'.
$$
For fixed populations $b$ write $s(b)_{ij}=b_i b_j$. As $I-J$ is positive semidefinite and $J$ is orthogonal, applying the quadratic mean inequality and centering the negative term at $4\mathbf1$ bounds the pair score by $U(P;c')+U(Q;c)$, where
$$
U(P;b)=w(P)+x^T(I-J)x+\|y+z\|^2-8\sum_i z_i+96+
\|z-4\mathbf1\|^2+2x^TJs(b)+2t^Tb.
$$
The centered terms give $-8\sum z_i$ per block and the constant $2\cdot16\cdot6$ per pair. Maximize $U$ separately within each population bucket, sorting one population by a simultaneous color permutation. The largest separated bound is 7424, insufficient. Among the 257 remaining population pairs, discard block pairs safely covered by the sum of their individual bounds, then evaluate all 1081 residual pair scores directly. None exceed 6848, and $4\cdot6848=27392$ is attained. Run the C++ program with assertions enabled. The caps $e\ge8$ are outside this certificate.

## B. A weighted pruning bound for standard heaps with dyadic populations

Take a full heap with leaves at positions $L,\dots,2L-1$ using one-based breadth-first numbering. Its shape is fixed by $L$. The arbitrary color classes have sizes $2^{K_i}$. Use the unmerged cost and necessary count of the earlier note
$$
B=52+r(w+49)+16T,\qquad A_T\ge2^{103+r}.
$$
These are assumptions of this design model. The result below does not concern arbitrary tree shapes or all possible color sizes.

### Keeping track of a heavy group

Keep each internal vertex independently with probability $z\in[1/2,1]$. A leaf survives if its path is kept. Write $N_i$ for surviving populations, $W=\sum N_i$ and $m=\mathbb E W^r$. Every passing transversal survives with probability at least $z^{T+r-1}$. Thus
$$
 A_T z^{T+r-1}\le\mathbb E\prod N_i\le m/r^r.
$$
For $k$ specified colors $B_0$, $1\le k<r$, put $X=\sum_{i\in B_0}N_i$. Applying AM–GM separately to the two groups and maximizing $u^k(1-u)^{r-k-1}$ at $u=k/(r-1)$ yields
$$
\prod N_i\le C_{r,k}W^{r-1}(W-X),\qquad
 C_{r,k}=\frac{(r-k-1)^{r-k-1}}{(r-k)^{r-k}(r-1)^{r-1}}.
$$
Use $0^0=1$ and take zero when $W=0$. Relative to the ordinary bound the multiplier is $r^r C_{r,k}(1-f)$ for any lower bound $f$ on $\mathbb E[XW^{r-1}]/m$.

One can also complete the heap to height $H$, cloning colors. Expanding one leaf replaces a surviving count of one by zero or two with expectation $2z\ge1$. Both $W^r$ and $W^{r-1}(W-X)$ are increasing and convex in each color count with the other counts fixed, as their polynomials have nonnegative coefficients. Conditional Jensen therefore gives an upper bound after expansion. On the perfect tree transitivity makes the influence fraction equal the group fraction of completed leaves. With $N=2^H$ and group population $b$, it is at least $b/N$. When $L>N/2$, the complement can occupy at most $2(L-b)$ completed leaves. Thus $f=\max(b,N-2(L-b))/N$ is also valid in that case, using the **perfect-tree moment**. For a smaller upper limit on $L$, the ordinary moment of the canonical heap is monotone as each extra leaf expands a shallow leaf.

### The new height-20 exclusion

For $r=7$, $T=95$, $z=3/5$, either some population has size at least $N/4$ or all are at most $N/8$ by dyadicity. The first case uses the perfect moment with $k=1,f=1/4$ and the second the actual heap moment at $L=7N/8$. Log base two of the ratio to the required count is respectively about $-0.028504$ and $-0.240904$. Both strict signs are checked rationally. Hence $T\ge96$.

For $r\le6$ use $(N/r)^r<2^{103+r}$. For $r=8$ use $z=8/15$ to exclude $T=90$. For each $r\ge9$ with $52+r(w+49)<F$, test $T=\lfloor(F-53-r(w+49))/16\rfloor$ against $r!21^{r-1}2^T/r^r$. This last upper bound follows from the moment recurrence at $z=1/2$ by induction, $m_h(j)\le j!((h+1)/2)^{j-1}$ for $j\ge1$. The two end terms reproduce the previous bound and each of the $j-1$ inner terms is at most $j!((h+1)/2)^{j-2}/2$. Larger $r$ already cost at least $F$. The dyadic.py script checks all these strict comparisons.
For $w=21$ the new floor $F$ is 2068 bytes, and for $w=16$ it is 2028. Larger $w$ inherit the corresponding inequalities by monotonicity. The previous unrestricted bounds were 2062 and 2027. The uniform witnesses remain 2142 and 2107. The improved gaps in this narrower model are 74 and 79 bytes. The bounds alone imply no attainable saving.

### Height 24 and the remaining triples of profiles

For $r=5$ exclude $T=103$ using the perfect tree with $z=21/25$ and either a half-size color or three quarter-size colors. Otherwise $L\le7N/8$ and the ordinary heap moment at $z=91/100$ suffices. This does not yet raise the overall floor.

For $r=6,T=94$, list all sorted exponents $K_i\ge1$ with $\sum K_i\ge109$, $\sum 2^{K_i}\le2^{24}$. A singleton would imply at most $(2^{24}/5)^5<2^{109}$ choices. The list has 4003 profiles. The script uses the half-color and three-quarter tests at $z=11/20$, the small-heap test at $L\le11N/16,z=557/1000$, then the completed group fractions above at $11/20$.

For a final refinement on the actual heap let $I_\ell$ indicate leaf survival and $D_\ell(j)=\mathbb E[I_\ell W^{j-1}]$. At a leaf $D_\ell(j)=1$ for $j\ge1$. If $\ell$ is on the left, expand to obtain
$$
D_\ell(j)=z\sum_{i=1}^j\binom{j-1}{i-1}D_{\ell,L}(i)m_R(j-i).
$$
Sum the $b$ smallest values of $D_\ell(r)$ and divide by the actual moment $m$. This lower-bounds the influence of any group of $b$ leaves. The script checks $\sum_\ell D_\ell(r)=m$, uses all groups of the $k$ largest classes for $k=1,\ldots,5$, and minimizes over a recorded grid of rational $z$. It scales moments by the denominator to the power height times order, with a correction for children of unequal heights.

The exclusions by stage are 1491, 337, 1917, 247 and 8. The three unexcluded profiles are $(22,22,21,21,21,21)$, $(22,21,21,21,21,21)$ and $(21,21,21,21,21,21)$. Their bound margins are about $+0.118207,+0.103074,+0.036265$ bits. Positive margins are failures of this test. They give no feasibility witness. These are exponents of class sizes, not layouts.
