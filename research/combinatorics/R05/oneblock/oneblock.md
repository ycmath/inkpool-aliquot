# Full retention of triple slack with one exceptional four-set

## Statement and scope

Let $I$ contain $s$ labelled cuts of $2m$ colours into equal parts, $2\le s\le m$. Let $F_I$ count lists of one unordered crossing edge per label with all endpoints distinct. Write $(m)_s=m!/(m-s)!$, let $h_{ij}$ count edges crossing $i$ but missing $j$, and put
$$
 H_I=\frac{\sum_{i<j}h_{ij}}{m^2(m-1)}
       -(m-s+1)\left(1-\frac{F_I}{(m)_s^2}\right).
$$

**Theorem.** Suppose $m-2$ disjoint pairs each cross every cut. The remaining four colours necessarily split two against two on every cut. Then
$$
 H_I\ \ge\ \sum_{J\subseteq I,\ |J|=3}H_J
                +\frac{m-s+1}{6}J_2\ \ge\ 0 .
$$
The sum includes $I$ when $s=3$. Here $J_2$ is the expected number of unordered pairs of failed transpositions in the experiment below. There is no restriction on the number of distinct cuts or repetitions. The proof uses finite integer checks at orders four and six. It needs no compatibility between the three possible splits of the four-set. The new step is the treatment of a local kernel that can have a negative eigenvalue.

## 1. The counting experiment and its marginal laws

Call the four remaining colours the block. Reserve two of $m$ positions for it, one position for each ordinary pair. Choose independent uniform injections $\alpha,\beta:I\to[m]$. Draw labelled arrows $\alpha(i)\to\beta(i)$. Each vertex has at most one incoming and one outgoing edge. Record for each label the unordered pair of groups at its ends, treating the block as a single group and each ordinary position as a group. This is the profile.

A cut has one of three **types** on the block, up to exchanging halves. Choose one sign orientation for each of the three types and complement whole cuts to attain these orientations. On each ordinary pair fix one representative and let $B_{iv}$ be its sign at cut $i$. The other member has opposite sign.

The profile has at most four block endpoints, counting an internal edge twice. Each endpoint prohibits one pairing of the four colours, the pairing into like signs at its own cut. Choose the least prohibited of the three pairings, breaking ties in a fixed order. Thus at most one endpoint has two equal signs in its assigned pair. Randomly order the chosen pairs on the two reserved positions with equal probabilities.

For completeness, give each vertex a binary state $a$ that assigns member $a$ to its outgoing edge and member $1-a$ to its incoming edge. An arrow $i:u\to v$ has matrix
$$
 M_i(a,b)=[\text{sign}_i(u_a)\ne\text{sign}_i(v_{1-b})].
$$
Multiply along a nonempty component. Its weight is the sum of all four entries divided by two for a path, or half the trace for a cycle. Their product $W$ satisfies
$$
 \mathbb EW=F_I/(m)_s^2.
$$
Indeed, for a fixed pairing and a fixed undirected labelled graph, the state count is exactly the number of realisations per orientation. Each nonloop component has two orientations, including two parallel edges. A loop has one orientation but two choices of state when its crossing edge exists. Dividing by two per component therefore recovers the actual count after summing over orientations. Isolated positions are omitted. Summing over graphs of any one profile gives the actual number with that profile for every pairing chosen inside its groups. This justifies the adaptive choice and the independent random ordering. It does not justify conditioning the pairing on a finer assignment.

All matrices are permutations except possibly one with a single full row or column of ones. Paths have weight one. A cycle of permutations has weight one exactly when the product of its representative endpoint signs is $+1$, and zero otherwise. A cycle with the exceptional endpoint has weight $1/2$. Give this cycle a fair independent sign. Thus $W$ is the conditional probability that every cycle sign is positive. Loops always pass. Write $N$ for the number of negative cycles and $N_2$ for the number of negative transpositions. Put $J_2=\mathbb E\binom{N_2}{2}$.

**Marginal identity.** Fix a union of completely specified cycles, including the assignment of their vertices and edge labels. The expected product of their signs is the product of ordinary endpoint signs multiplied by the following factor. Write $a,b$ for the types of the two incident labels at one reserved position, $c,d$ at the other, in outgoing and incoming order.

| Reserved positions in the selected cycles | Factor |
|---|---|
| None | $1$ |
| One | $[a=b]$ |
| Two | $K(a,b;c,d)=[a=b][c=d]-[a=c][b=d]-[a=d][b=c]+2[a=b=c=d]$ |

For one position with different incident types, either the fair sign applies or the two distinct splits give opposite products on the two possible positions. Averaging their order gives zero. Equal incident types cannot have the exceptional endpoint since an exception occurs at most once. For two positions with all three types present, the unique exception is inside the union, giving zero. Otherwise both positions are separated at every incident label. Two equal incident types at each position give one. Two positions with mixed incident types give minus one because the two splits disagree in their sign ratio between positions. Exactly one mixed pair gives zero on averaging the order. These are precisely the displayed values.

The argument holds for *each subset* of the specified cycles and for every exterior completion of the graph. In particular all joint failure probabilities are determined by the chosen cycles alone, by expanding the product of their negative-sign indicators. This justifies later conditioning on simultaneous failures. The kernel also deletes an inactive position since $K(a,b;c,c)=[a=b]$.

## 2. Reduction to a local inequality

Extend the injections to two independent uniform permutations. The permutation $\pi=\alpha^{-1}\beta$ on the labels is uniform and independent of $\alpha$. Its cycles contained in $I$ give exactly the cycles above. The expected number at length $j$ is $(s)_j/[j(m)_j]$.

Choose any $k$ rows and $k$ positions, $k\ge3$. Assign their rows uniformly to positions by a permutation $\sigma$, with $\sigma(i)$ the outgoing row at position $i$. The incoming assignment $\tau$ is obtained by applying an independent uniform $j$-cycle to the positions. Put
$$
 f(\sigma)=\prod_{i\ {\rm ordinary}} B_{\sigma(i),i}.
$$
Let $G(\sigma,\tau)$ be $f(\sigma)f(\tau)$ times the marginal factor of section 1, including inactive positions, which cancel. Denote its average by $c_j$. Then $p_j=(1-c_j)/2$ is the sign failure probability of a uniform $j$-cycle. Similarly at $k=4$ two disjoint transpositions give $c_{22}$ and joint failure probability $w=(1-2c_2+c_{22})/4$. At other orders set $w=0$.

We will prove
$$
 \Delta=\frac{k}{3}(1-c_3)-(1-c_k)\ \ge\ -\frac23 w. \tag{1}
$$
This is exactly $p_k\le(k/3)p_3+w/3$. Restricting a uniform assignment to fewer rows and positions gives the uniform experiment there, by the marginal identity. Thus (1) survives averaging the $k$ rows and positions inside the full rectangle.

Write $\bar p_2,\bar p_3$ for the averages over all applicable rows and positions. Two specified cuts admit a common separated pairing by choosing one that avoids both prohibitions. The crossing count for two labels is $m^2(m-1)^2-h_{ij}$, obtained by counting available second edges after each first edge. The two-label experiment therefore gives
$$
 \bar p_2=\frac{\sum_{i<j} h_{ij}}{\binom{s}2 m(m-1)}.
$$
No two nontrivial cycles fit on a triple of labels. Consequently the average triple slack equals $(3\bar p_2-2\bar p_3)/[m(m-1)]$. Its nonnegativity here is proved in section 6.

There are twice as many four-cycles as pairs of disjoint transpositions on each four-set, each prescribed permutation having probability $1/(m)_4$ there. Counting all failed cycles using (1) therefore gives
$$
 \mathbb EN\le
 \frac{\bar p_2}{2}\frac{(s)_2}{(m)_2}
 +\frac{\bar p_3}{3}\sum_{k=3}^s\frac{(s)_k}{(m)_k}
 +\frac23 J_2 .
$$
Conditionally on two specified failed transpositions with fixed assigned positions, the remaining permutation is uniform by the marginal identity. Its expected number of further transpositions is at most $1/2$, even before checking activity and signs. Thus $\mathbb E\binom{N_2}3\le J_2/6$, counting three marked pairs per triple. As $(r-1)_+\ge\binom r2-\binom r3$,
$$
 1-\frac{F_I}{(m)_s^2}=\Pr(N\ge1)\le\mathbb EN-\frac56J_2.
$$
Use $\sum_{k=3}^s(s)_k/(m)_k=(s)_3/[(m)_2(m-s+1)]$, from the hockey-stick identity, and substitute the preceding two and three row formulas. This proves the theorem for $s\ge3$ subject to (1). At $s=2$ it is an equality.

## 3. A spectral estimate for ordinary functions

Use the real inner product given by the uniform average on permutations of $k$ objects. Write $C_j$ for averaging composition with a uniform $j$-cycle, $T=C_2$, and
$$
 D=\frac{k}{3}(1-C_3)-(1-C_k).
$$
These class averages are self-adjoint and commute. Let $U_j$ be the span of functions of at most $j$ positions, $V_j=U_j+\mathrm{sgn}\,U_j$. For $k\ge5$,
$$
 D|_{V_1^\perp}\ \ge\ d_k\,1,\qquad d_k=1-\frac{6}{(k-1)(k-2)}.
 \tag{2}
$$
On constants and centered one-position functions $D=0$. On their sign twists the eigenvalues are $0,0$ for odd $k$ and $-2,2/(k-1)$ for even $k$, by counting the images of one point.

Here are details of (2). First $1-C_3\ge b_k=6(k-3)/[(k-1)(k-2)]$ on $V_1^\perp$ for $k\ge4$. Within $U_2$ remove row and column effects from functions $h(x,y)$ of two assigned values, taking zero diagonal and zero row and column sums, then split into symmetric and skew parts. The sum of outputs of all three-cycles is
$$
 [2\binom{k-2}3-2(k-3)]h(x,y)-2h(y,x).
$$
This follows by summing over cycles moving neither, one, or both values and using the zero sums. Division by $2\binom{k}3$ gives eigenvalues of $1-C_3$ equal to $6/k$ and $b_k$ respectively, unchanged by sign twisting. At four, orthogonality to $U_2$ forces the sign change on every swap of the two free positions, leaving only the sign. For $g\perp V_2$, freeze one position and its image. The restriction on the remaining positions is orthogonal to $V_1$ there, by multiplying tests with the frozen indicator. The two permutation signs differ only by a fixed factor. Induct and average the frozen choice. Each three-cycle occurs uniformly and $b_{k-1}\ge b_k$.

Next $\|C_k\|$ on $V_1^\perp$ is at most $2/[(k-1)(k-2)]$. We recall the elementary character argument to specify exactly which spectral input is needed. Let $P_\pi$ be the permutation representation, $L$ its sum-zero part, and $\chi_r$ the character of the $r$-th exterior power of $L$. Then
$$
 k[\pi\text{ a full cycle}]=\det(1-P_\pi|_L)=\sum_{r=0}^{k-1}(-1)^r\chi_r(\pi).
$$
The determinant is zero unless there is just one cycle, and then equals $k$ by the factorisation of $x^k-1$. To check orthogonality, each length-$j$ cycle contributes $1-(-t)^j$ to $\det(1+tP_\pi)$. Counting permutations by cycle lengths gives
$$
 \sum_{k\ge0}z^k\mathbb E_\pi[\det(1+tP_\pi)\det(1+uP_\pi)]
 =\exp\!\left(\sum_{j\ge1}\frac{z^j}{j}(1-(-t)^j)(1-(-u)^j)\right)
 =\frac{(1+tz)(1+uz)}{(1-z)(1-tuz)} .
$$
For $k\ge1$ the coefficient of $z^k$ divided by $(1+t)(1+u)$ is $\sum_{r=0}^{k-1}(tu)^r$. Thus the exterior characters are orthonormal. By finite-group character orthogonality these representations are irreducible and distinct, and convolution with a character acts as the projection onto its coefficient space divided by the dimension. Equivalently this last statement follows by averaging a matrix unit over the group, giving the scalar trace divided by dimension between identical unitary irreducibles, and zero between inequivalent ones. The eigenvalues of $C_k$ on the indicated spaces are $(-1)^r/\binom{k-1}r$, and it vanishes on the remaining space. The cases $r=0,1,k-2,k-1$ lie in $V_1$ by the definition of $L$ and exterior duality. Combining the two estimates proves (2).

For a sign product on an ordinary square sign matrix $X$, $g(\sigma)=\prod_i X_{\sigma(i),i}$, one has
$$
 \langle g,Dg\rangle\ge0\qquad(k\ge5).
 \tag{3}
$$
Only even $k$ needs explanation. Let $P$ average the orthogonal projections alternating on a triple of positions. Counting the six permutations gives $P=(1-3T+2C_3)/6$. It kills $U_1$, equals one on the sign and $(k-3)/(k-1)$ on sign times a centered one-position function. By (2), $D\ge\lambda(P-P_-)-2P_-$ with $P_-$ the projection on the sign and $\lambda=2/(k-3)$, since $d_k\ge\lambda$ for even $k\ge6$.

The sign mass is $\det(X)^2/(k!)^2$. The alternating mass $\langle g,P g\rangle$ is the average squared three-row three-column minor divided by $36$, by fixing the remaining positions. For nonzero determinant, Cauchy–Binet and the arithmetic–geometric mean on the triple products of eigenvalues of $XX^{\mathsf T}$ bound the ratio of sign mass to alternating mass by
$$
 \frac{36\binom k3}{(k!)^2}|\det X|^{2-6/k}.
$$
For $k\ge8$ Hadamard's bound gives at most $6k^{k-3}/[k!(k-3)!]\le1/(k-2)$, by checking $k=8$ and bounding the ratio of consecutive terms by $3/(k-2)$. At six choose three rows with identical parity of their number of minus signs and then two remaining rows with identical parity. Absolute inner products within each such group are at least two. The triple Gram determinant is at most $160$ if all have magnitude two by expansion and at most $120$ otherwise by using a pair of magnitude at least four first. The pair Gram determinant is at most $32$. Orthogonal projection away from preceding groups gives $|\det X|\le\sqrt{160\cdot32\cdot6}<180$, so the ratio is below $1/4$. Thus it never exceeds $1/(k-2)=\lambda/(2+\lambda)$, proving (3), which also holds for determinant zero.

## 4. The indefinite kernel with two reserved positions

For $k\ge5$, one reserved position is covered by averaging (3) with an extra column of independent fair signs indexed by the three types. This gives exactly the one-position kernel. With two reserved positions and at most two types, use the two sign columns representing the types by $(+,+)$ and $(+,-)$ and average over swapping the two columns. The resulting kernel is $K$, so (3) again applies. With no reserved position use (3) directly.

Now take two reserved positions and all three types. Number the reserved positions first. Write $x,y$ for the two assigned labels. For distinct types $i,j$ let
$$
 g_{ij}=f\big([x\in i,y\in j]-[x\in j,y\in i]\big),\qquad
 g_i=f[x,y\in i].
$$
Here $f$ is the product at the other positions. For any function $g$ write $D[g]=\langle g,Dg\rangle$. In the kernel $K$, the ordered pairs of distinct types give the exterior products above. Equal-type pairs give the matrix $2I-\mathbf 1\mathbf 1^{\mathsf T}$. Therefore
$$
 \Delta=\sum_{i<j}D[g_{ij}]
    +\sum_i D[g_i]-2\sum_{i<j}\langle g_i,Dg_j\rangle .
 \tag{4}
$$

Sort the three types as $A,B,C$ with sizes $a\ge b\ge c\ge1$. The last two sums of (4) equal
$$
 D[g_A-g_B-g_C]-4\langle g_B,Dg_C\rangle .
$$
The square term is nonnegative since its function is invariant under exchanging the first two slots and thus has zero sign projection. No three-cycle carries two $B$ labels out of both slots and inserts two $C$ labels there. For a full cycle, specifying two images disjoint from the two original positions leaves $(k-3)!$ cycles by contraction. Hence
$$
 \left|\langle g_B,Dg_C\rangle\right|
 =\left|\langle g_B,C_k g_C\rangle\right|
 \le\frac{(b)_2(c)_2}{k(k-1)^2(k-2)}.
 \tag{5}
$$
If $c=1$ this vanishes. The case $k=5$ thus follows immediately from odd-order positivity. The case $k=6$ is checked in section 5.

### A support estimate

Take two types of sizes $u,v$, leaving $w=k-u-v\ge1$ labels of the third type. Let $E$ be the event that the first two slots contain these two types in either order. Set $p=2uv/[k(k-1)]$. For $g=g_{ij}$ one has $\|g\|^2=p$. For $k\ge7$,
$$
 \|(1-P_{V_1})g\|^2\ge p\,\eta,\qquad
 \eta=\begin{cases}
 w/k & u,v\ge2,\\
 (k-3)/[(k-1)(k-2)] & \text{otherwise}.
 \end{cases}
 \tag{6}
$$

It suffices to bound the fraction of squared norm on $E$ for a vector of $V_1$ antisymmetric in the first two slots by $1-\eta$. Indeed $P_{V_1}g$ has this symmetry, and Cauchy–Schwarz on $E$ then gives (6). The untwisted and twisted terms remain orthogonal after restriction to $E$, since with $x,y$ fixed the sign averages to zero against products involving at most two remaining slots.

An untwisted antisymmetric vector is $q(x)-q(y)$. Its fraction on $E$ is at most $(u+v)/k$, by the largest Laplacian eigenvalue $u+v$ of the complete bipartite graph on the two groups, compared with $k$ on the complete graph. This follows also by splitting into within-group contrasts and group constants.

After removing the sign, a twisted vector is symmetric and has the form $q(x)+q(y)+\sum_{i=3}^k h_i(\sigma(i))$, with each $h_i$ centered and $\sum_{i=3}^k h_i=0$ as functions. Subtract the mean of the last $k-2$ functions and absorb it into $q$ to obtain this form. The last sum has conditional mean zero given $x,y$, so the two parts can be bounded separately. For that last sum, permutation sampling gives squared norm $\sum_{i,t}h_i(t)^2/(k-1)$. Conditional on $x,y$ the same formula after removing two labels and recentering gives at most $\sum_{i,t}h_i(t)^2/(k-3)$. Its fraction on $E$ is therefore at most $2uv/[k(k-3)]\le(u+v)/k$.

For $q(x)+q(y)$ the ratio is
$$
 \frac{\sum_{x\in i,y\in j}(q(x)+q(y))^2}
      {(k-2)\sum_t q(t)^2+(\sum_t q(t))^2}.
$$
The within-group contrasts give $v/(k-2)$ if $u\ge2$, and $u/(k-2)$ if $v\ge2$. The group-constant part has maximum
$$
 \frac{u+v-2uv/(k-1)}{k-2}.
$$
Indeed invert $(k-2)I+\mathbf1\mathbf1^{\mathsf T}$ against the vector taking values $1/u,1/v,0$ on the three groups and multiply by $uv$. With both sizes at least two these bounds are at most $(u+v)/k$. If one group is a singleton, its own contrast is absent, and the constant bound is largest at sizes $1,k-2$, giving exactly $1-(k-3)/[(k-1)(k-2)]$. This proves (6).

### Paying for the negative direction

For odd $k$ no sign penalty occurs. For even $k\ge8$ condition on $x,y$ and apply the determinant bound to the ordinary product on the remaining $k-2$ positions. This gives
$$
 |\langle g,\mathrm{sgn}\rangle|^2\le p^2 h_{k-2},\qquad h_n=\frac{n^n}{(n!)^2}.
$$
We have $h_6=0.09$ and $h_{n+1}/h_n\le3/(n+1)$, so $k h_{k-2}\le0.72$ for $k\ge8$. Also $2p\le1$ when $u+v\le k-1$. By (2) and (6),
$$
 D[g]\ge p\left(d_k\eta-2p h_{k-2}\right)
$$
for even $k$, and $D[g]\ge p d_k\eta$ for odd $k$. Since $d_k\ge4/5$ for $k\ge7$ and $k(k-3)/[(k-1)(k-2)]\ge40/42$ for $k\ge8$, each term is nonnegative. When every type has at least two labels, $w\ge2$ gives the stronger $D[g]\ge(2/9)p w/k$. Their sum is then at least
$$
 \frac29\frac{6abc}{k^2(k-1)}\ \ge\
 \frac{4(b)_2(c)_2}{k(k-1)^2(k-2)} .
$$
The last inequality uses $3k(b-1)(c-1)\le a(k-1)(k-2)$, since $b-1\le a$ and $3(c-1)\le k-3$. Together with (5) this proves (1) at all indicated orders.

## 5. Finite checks at four and six

At three, (1) is an identity. At four, use all ordinary sign matrices, normalising the first row and first column to be positive. If one reserved position occurs then averaging an independent sign per type gives the same correlation for each of $C_2,C_3,C_4,C_{22}$. If there are two reserved positions but at most two types, the common separated representation gives these correlations as well. For three types and two reserved positions it suffices to test type multiplicities $2,1,1$. At six with both reserved positions and three types the possibilities are $4,1,1$, $3,2,1$ and $2,2,2$.

Run the deterministic verifier in this directory with Python 3.12 and NumPy.

~~~sh
python3 local.py > check.json
cmp check.json local.json
~~~

For each permutation $\sigma$ record the bit mask of ordinary sign entries used in $f(\sigma)$, removing a fixed row of each ordinary column since column sign flips cancel. With no reserved slots a fixed column can also be removed by row flips. For each tested class average, enumerate $\sigma$ and the class permutation, adding the integer factor of section 1 at the exclusive-or of the two masks. A Walsh transform evaluates this multilinear sign polynomial on every ordinary sign matrix. Each output is scaled by $k!$ times the least common multiple of the class sizes. Every intermediate sum is bounded by this scale since the transform sums disjoint groups of coefficients with signs. The script reports $6$ times this scale times $\Delta$ and times $\Delta+2w/3$ where applicable. The largest final scale is $518400$, well inside signed 64-bit arithmetic.

| Order | Reserved slots | Type counts | Ordinary choices | Minimum raw numerator | Minimum repaired numerator | Scale |
|---|---:|---|---:|---:|---:|---:|
| 4 | 0 | unrestricted | 512 | −1536 | 0 | 3456 |
| 4 | 1 | 2,1,1 | 512 | 0 | 0 | 3456 |
| 4 | 2 | 2,1,1 | 64 | 0 | 1024 | 3456 |
| 6 | 2 | 4,1,1 | 1,048,576 | 82,944 | 82,944 | 518,400 |
| 6 | 2 | 3,2,1 | 1,048,576 | 124,416 | 124,416 | 518,400 |
| 6 | 2 | 2,2,2 | 1,048,576 | 165,888 | 165,888 | 518,400 |

The second row is redundant and provides a check of the averaging convention. Six ordinary four-by-four matrices fail the raw test before the overlap correction. No corrected test fails.

## 6. Triple nonnegativity and boundary

At three rows the marginal kernel $G$ is positive semidefinite. In the two-reserved case, the exterior-product terms of (4) are positive semidefinite as kernels, and at most one type can occur twice, so the equal-type part is also positive semidefinite. With one reserved slot the independent signs realise the kernel, and with none it is rank one. On three slots, averaging against the alternating projection $(1-3C_2+2C_3)/6$ gives $(1-3c_2+2c_3)/6=(3p_2-2p_3)/3\ge0$. This proves the required nonnegativity after averaging position choices. In all formulas the three-row sum ranges over label subsets, retaining repetitions of the same cut as distinct labels.

The result applies to any number of ordinary pairs but only one exceptional four-set. For several such sets, the signs of separate exceptional endpoints on the same path can interact. Multiplying the one-block marginal kernels in section 1 would discard these interactions, so this argument by itself makes no claim in that range.
