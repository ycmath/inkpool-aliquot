# A spectral bound in every degree

The new step is a comparison between two ways of sampling a Young diagram. To control a signed sum over its prefixes, only the locations of the first three cells outside its top row and the first two outside its left column are needed. The same comparison gives the sharp upper eigenvalue.

## Result

Take $n\ge5$. With uniform inner product on $S_n$, a permutation $\pi$ acts by $g(\sigma)\mapsto g(\sigma\pi)$. Let $S_U$ fix all positions outside $U$ and let $c_U$ count cycles on $U$, including singletons. Form
$$
Z_n=\sum_{U\subseteq[n]}(-3/2)^{\overline{n-|U|}}
             \sum_{\pi\in S_U}2^{-c_U(\pi)}\pi,\qquad
v^{\overline j}=\prod_{i=0}^{j-1}(v+i).
$$
Write $b_j=\binom{2j}j/(4^j(2j-1))$ for $j\ge1$.

**Theorem.** The largest eigenvalue of $Z_n/n!$ is
$$
 B_n=\begin{cases}
 b_{(n-1)/2}& n\text{ odd},\\
 3/(4n(n-3))& n\text{ even}.
 \end{cases}
$$
All eigenvalues are nonnegative except for $-b_{n/2}$ on the sign representation when $n$ is even. For every real sign matrix $X$ of size $n$, set $f(\sigma)=\prod_i X_{\sigma(i),i}$. Then
$$
                0\le \langle f,Z_nf\rangle\le n!B_n .
$$
Sharpness on the full unit sphere does not imply sharpness on products. The proof has two finite parts checked with integers by verify.py.

## 1. Prefix formula

Use Young's orthogonal form for the symmetric group. We specify the standard representation facts used here. An irreducible of shape $\lambda\vdash n$ has an orthonormal basis of standard tableaux $T$ (entries increasing across rows and down columns), and dimension $d_\lambda$ equal to their number. Restriction to $S_k$ fixes the cells of labels above $k$, leaving copies of the irreducible of the prefix shape. The operator $J_i=\sum_{h<i}(h\,i)$ acts diagonally by the content $c_i$ of cell $i$, its column minus its row. In this basis the adjacent swap of $i,i+1$ has diagonal entry $1/(c_{i+1}-c_i)$ and off-diagonal entry $\sqrt{1-1/(c_{i+1}-c_i)^2}$ at the exchanged tableau when legal. These are the usual Young orthogonal representation and branching theorems.

Let $a_j=[x^j](1-x)^{3/2}$. Thus $a_0=1$, $a_1=-3/2$, and $a_j=3b_j/(2j-3)>0$ for $j\ge2$. Let $e_\lambda$ be the eigenvalue of $Z_n/n!$. The identity
$$
\sum_{\pi\in S_k}2^{-c_{[k]}(\pi)}\pi=\prod_{i=1}^k(1/2+J_i)
$$
follows by either starting a singleton cycle or inserting each successive letter after a previous one. Conjugate subsets have equal traces. Taking traces of this central sum yields
$$
e_\lambda=\mathbb E_T\sum_{k=0}^n a_{n-k}q_k(T),\qquad
q_k(T)=\frac1{k!}\prod_{i=1}^k(1/2+c_i).
\tag{1}
$$
Here $T$ is uniform on the given shape. In particular $q_0=1$ and $q_1=1/2$.

### Exceptional shapes

For a single row $q_k=[x^k](1-x)^{-1/2}$, giving $e_{(n)}=0$. For a single column the generating function for $q_k$ is $(1+x)^{1/2}$. The convolution in (1) gives $(1-x)\sqrt{1-x^2}$, hence $e_{(1^n)}=(-1)^{n+1} b_{\lfloor n/2\rfloor}$.

The remaining exceptional values are
$$
\begin{aligned}
 e_{(n-1,1)}&=0,\\
 (n-1)e_{(2,1^{n-2})}&=\begin{cases}0&n\text{ odd},\\
 b_{n/2}+b_{n/2-1}/2&n\text{ even},\end{cases}\\
 d_\lambda e_\lambda&=3/8\quad
 (\lambda=(n-2,2),(n-2,1,1)).
\end{aligned}
\tag{2}
$$

For a derivation, record cycles by formal variables $p_i$. Summing the coefficients of $Z_n/n!$ with these marks over all orders gives
$$
 F=(1-p_1)^{3/2}\exp\left(\sum_{i\ge1}\frac{p_i}{2i}\right).
$$
The first factor marks fixed positions outside $U$. Inside $U$, each $i$-cycle contributes $1/2$ and carries the cycle enumeration factor $1/i$. Evaluating at $p_i=x^i$ gives $1-x$. At $p_i=(-1)^{i-1}x^i$ the result is $(1-x)\sqrt{1-x^2}$, incorporating the permutation sign.

Write $X_i$ for the number of $i$-cycles. The characters of the standard, second-row pair and third-row hook shapes in (2) are respectively
$$
 X_1-1,\quad \binom{X_1}2+X_2-X_1,\quad
 \binom{X_1}2-X_2-X_1+1 .
$$
Indeed the action on single letters decomposes by branching from the row of length $n-1$. For unordered pairs, the ordinary and oriented actions have characters $\binom{X_1}2\pm X_2$. Their multiplicities are the two eigenspace dimensions of the last adjacent swap on tableaux starting with a row of length $n-2$, by restriction to $S_{n-2}\times S_2$ and reciprocity. The whole row and the added pair in the second row give $+1$, the added vertical pair gives $-1$, and the standard shape gives one of each. This also gives dimensions $n(n-3)/2$ and $(n-1)(n-2)/2$ for the last two shapes. Transposition twists by sign, directly from the adjacent-swap matrices after reversing basis signs on alternate tableaux.

Multiplying the trace weights by $X_1$, $X_1(X_1-1)$, or $X_2$ amounts to applying $p_1\partial_1$, $p_1^2\partial_1^2$, or $p_2\partial_2$ to $F$. The resulting multipliers at $p_i=x^i$ are
$$
 M=x\left(\tfrac12-\tfrac3{2(1-x)}\right),\quad
 N=x^2\left(\tfrac14-\tfrac3{2(1-x)}+\tfrac3{4(1-x)^2}\right),
 \quad x^2/4 .
$$
Thus $(1-x)(M-1)=-1-x^2/2$, yielding both standard cases after the optional sign twist. In the other two cases the only term surviving above degree three is $3x^2/(8(1-x))$ from $(1-x)N/2$. This proves (2).

## 2. The comparison for all other shapes

Assume $n\ge42$, $n-\lambda_1\ge3$, and $n-\lambda'_1\ge2$, where the prime denotes transposition. For a prefix of size $k$, let $\delta$ and $\epsilon$ count its cells outside its first row and outside its first column, respectively.

**Product estimate.** For $k\ge2$, any non-row prefix gives $|q_k|\le b_k$. For $k\ge6$ there are stronger bounds
$$
 |q_k|\le
 \begin{cases}
 a_k& \delta\ge2,\ \epsilon\ge1,\\
 h_k=5a_k/(2k-5)&\delta\ge3,\ \epsilon\ge2 .
 \end{cases}
$$
Indeed split the prefix around each diagonal cell into its right arm including the diagonal and its lower leg excluding the diagonal. Each segment of length $\ell$ contributes $(1/2)^{\overline\ell}$ in absolute value. Their largest length is $\max(k-\delta,k-\epsilon-1)$. If all lengths are at most $k-r$, $2r\le k$, the product is bounded by that of lengths $k-r,r$. Moving a unit from a shorter segment to a longer one increases the product until the cap is reached, and the remaining lengths can be merged. Division by $k!$ for $r=1,2,3$ gives exactly the three bounds.

**Location estimate.** For $R=3$ take the first $R$ positions $x_1<\cdots<x_R$ of letters outside the first row. Their vector is stochastically at most a uniform $R$-subset $y$ of $[n]$ conditioned by $y_i\ge 2i$ for each $i$. The same assertion holds for $R=2$ outside the first column by transposition.

To prove it, fix the relative order of all exterior cells. The full increasing vector of exterior positions is uniform subject to $x_i\ge i+g_i$, where $g_i$ is the column of exterior cell $i$. This guarantees that the top cell of its column has appeared. The row order in the exterior implies $g_i\le i$. Ignoring extensions initially, take uniform increasing $R$-tuples with the first $R$ lower bounds. Restoring the extensions weights each tuple by a nonincreasing function of $x_R$, since a larger final position only removes completions. Thus its last coordinate becomes stochastically smaller. Given that coordinate the earlier ones remain uniform with their previous bounds.

For clarity, uniform increasing tuples are monotone in each lower bound and in their common upper limit. Resample a uniformly chosen coordinate uniformly between the maximum of its lower bound and its predecessor plus one, and its successor minus one, using the end limits at the boundary. Using the same coordinate and uniform quantile preserves coordinatewise order in two such chains started at their minimal tuples. Each finite chain has the uniform stationary law, has self-loops, and can reach its minimum by lowering coordinates from left to right. Reversibility then gives convergence. This proves the monotonicity, justifies the comparison conditional on the final coordinate, and allows the lower bounds to be increased to $2i$. Mixing the exterior orders preserves the comparison.

For $R=2,3$ the number of admissible subsets is $D_R=\binom nR-\binom n{R-1}$ by reflecting the prefix up to the first excess of selected over unselected positions. Write $u=n-k$ and put
$$
 r=\frac{\binom u3+k\binom u2}{D_3}+\frac{\binom u2}{D_2},
 \qquad
 s=\frac{\binom k2u}{D_3}+\frac{ku}{D_2}.
$$
The event $\delta\le1$ or $\epsilon=0$ has probability at most $r$, and $\delta\le2$ or $\epsilon\le1$ has probability at most $r+s$. These follow by counting subsets with too few positions among the first $k$, dropping the ballot constraints in each numerator. Also $\Pr(\delta=0)\le\binom u3/D_3$.

It follows that $\mathbb E[|q_k|\mathbf1_{\delta>0}]\le M_{k,n}$ with
$$
 M_{k,n}=
 \begin{cases}
 b_k&2\le k<6,\\
 \min(b_k,h_k+a_ks+b_kr)& k\ge6.
 \end{cases}
$$
Indeed the bound from the nested events is $h_k+(a_k-h_k)(r+s)+(b_k-a_k)r$. A pure row prefix needs $u\ge3$, so its contribution is nonnegative. Set
$$
 A_n=a_n+a_{n-1}/2,\qquad
 L_n=\sum_{k=2}^n |a_{n-k}| M_{k,n}.
$$
The two sides of (1) satisfy
$$
 A_n-L_n\le e_\lambda\le A_n+L_n+\frac{n-2}{16D_3}.
\tag{3}
$$
Indeed the pure-row upper contribution is bounded by the convolution of $[x^k](1-x)^{-1/2}$ with $a_u\binom u3/D_3$. Differentiating $(1-x)^{3/2}$ three times gives the product $x^3/(16D_3(1-x)^2)$.

## 3. Bounding the loss

We claim
$$
             A_n-L_n\ge a_n/250\qquad(n\ge42).
\tag{4}
$$

For $42\le n<4096$ the routine middle in verify.py checks this scalar inequality with integers. It computes floors of $2^{90}$ times $|a_j|,b_j,h_j$ from the central binomial coefficients. For positive terms of $A_n$ it uses floors, for each factor in $L_n$ it uses floors plus one, and for the positive denominator $a_n$ it uses the upper endpoint when the numerator is positive. The two subset denominators are cleared by $D_2D_3$. The smallest certified ratio $(A_n-L_n)/a_n$ over these orders, rounded down to millionths, is $5081/10^6$.

For $n\ge4096$ split at $k=n/2$. In the first half, telescoping
$$
 \frac{a_{j-1}}{a_j}=\frac{j}{j-5/2}\le
 \left(\frac{j-1}{j-2}\right)^3\qquad(j\ge4)
$$
gives $a_{n-k}/a_n\le(1-k/(n-1))^{-3}\le1+16k/n$. The last estimate is the chord bound on $0\le k\le n/2$, using $(2(n-1)/(n-2))^3\le9$. Write $C_j=4^{-j}\binom{2j}j\le1/\sqrt{j+1}$ by induction. Since $k b_k=C_{k-1}/2$, $\sum_{k\le K}k b_k\le\sqrt K$. Also $\sum_{k\ge2} b_k=1/2$. The first half thus costs at most
$$
            1/2+16\sqrt{n/2}/n
$$
in units of $a_n$.

For $k>n/2$, $b_{j-1}/b_j=j/(j-3/2)\le((j-1)/(j-2))^2$ for $j\ge3$, hence $b_k/b_n\le((n-1)/(k-1))^2\le 41/10$. Consequently
$$
 b_k/a_n\le4n,\qquad a_k/a_n\le10,\qquad h_k/a_n\le60/n.
$$
The formulas for $r,s$ give $r\le6u^2/n^2$ and $s\le6u/n$. In the first term of $r$, for example, the numerator after multiplication by six is at most $(u+3k)u^2\le3nu^2$, and $6D_3=n(n-1)(n-5)$. We get
$$
 M_{k,n}/a_n\le (60+60u+24u^2)/n .
$$
The binomial series and its first derivative at $1$ give $\sum |a_u|=3$ and $\sum u|a_u|=3$. From the second derivative $u(u-1)a_u=3C_{u-2}/4$ for $u\ge2$, so $\sum_{u\le K}u^2|a_u|\le3+(3/2)\sqrt K$. The second half costs at most $(432+36\sqrt{n/2})/n$. Together these give
$$
 L_n/a_n\le1/2+39/\sqrt n+432/n
 \le1/2+39/64+432/4096<3/2-1/250 .
$$
As $A_n/a_n\ge3/2$, (4) follows.

For the upper bound in (3), $n^2(2a_n+a_{n-1})<1/4$ and
$n^2(n-2)/(16D_3)=3n(n-2)/(8(n-1)(n-5))<1/2$. Both left sides decrease from $n=42$, by the recurrence for $a_n$ and the two decreasing factors $n/(n-1)$ and $(n-2)/(n-5)$. Therefore every shape in Section 2 has eigenvalue at most $3/(4n^2)$.

For even $n\ge42$, (2) gives $e_{(2,1^{n-2})}\ge b_n/(n-1)\ge a_n/2$ and $n^2e_{(2,1^{n-2})}<3/4$. For the latter, check $42$ and use that $n^2 b_{n/2}/(n-1)$ decreases in steps of two by the ratio $(n+2)(n-1)^2/(n^2(n+1))$, and $b_{n/2-1}$ decays faster. Thus among the exceptional shapes with two cells off the top row, $(n-2,2)$ attains the even maximum. For odd $n=m+1\ge43$, $(m+1)(m-2)b_{m/2}>3/4$, since it holds at $m=42$ and the step ratio is $(m+3)m(m-1)/((m+1)(m-2)(m+2))>1$. The sign attains the odd maximum.

## 4. The negative direction and sign products

Let $P_-$ be the sign projector and $P$ the average over triples of the orthogonal projector alternating their positions. Both are central. The latter is zero on the single row and standard representations by restriction to three positions. It has eigenvalue one on sign and lies between zero and one elsewhere. Thus for even $n\ge42$ the preceding bounds give, with $\alpha=a_n/250$,
$$
 Z_n/n!\ \ge\ \alpha P-(\alpha+b_{n/2})P_- .
\tag{5}
$$
For sign products the squared sign mass is $(\det X)^2/(n!)^2$. The mean alternating triple mass is
$$
 \langle f,Pf\rangle=\frac{\sum_{|I|=|J|=3}(\det X_{I,J})^2}{36\binom n3^2}.
$$
Indeed, after fixing all assignments outside the triple the alternating average equals a minor divided by six up to sign. If $X$ is singular the negative term vanishes. Otherwise Cauchy–Binet identifies the sum with the third elementary symmetric polynomial in the eigenvalues of $XX^\mathsf{T}$. The arithmetic–geometric mean inequality on the triple products and the determinant bound by the product of row norms give
$$
 \frac{\langle f,P_-f\rangle}{\langle f,Pf\rangle}
 \le\frac{36\binom n3}{(n!)^2}|\det X|^{2-6/n}
 \le R_n=\frac{36\binom n3 n^{n-3}}{(n!)^2}.
$$
At $42$, $R_n<a_n/500$ and this persists since $R_{n+1}/R_n=(1+1/n)^{n-3}/(n-2)<3/(n-2)<a_{n+1}/a_n$. As $\alpha+b_{n/2}<2$, this suffices in (5).

## 5. The finite certificate and its limits

The routine small enumerates every partition for $5\le n\le41$ (259,879 shapes). It stores the trace vector $v_k$ of $\prod_{i=1}^k(1+2J_i)$, summed over predecessor shapes when $k<n$, with $v_n=d_\lambda\prod_{c\in\lambda}(1+2\operatorname{content}(c))$. Hence
$$
 2^n n! d_\lambda e_\lambda=\sum_{k=0}^n\binom nk v_k\prod_{j=0}^{n-k-1}(2j-3).
$$
The sign multiplicity on restriction to three letters is $h=(v_3-9v_2+12d_\lambda)/24$, since the trace triples $(d,v_2,v_3)$ for the three shapes at size three are $(1,3,15),(2,2,-6),(1,-1,3)$. Consequently the scalar of $P$ is $h/d_\lambda$. The code checks the sign classification and peak, the dimension and trace sums, and (5) using the exact minimum of $e_\lambda d_\lambda/h$ over nonsign shapes with $h>0$ instead of $a_n/250$. It checks the required mass comparison for each even order.

At $n=6$ the row norm bound needs sharpening. Pick three rows with equal parity of the count of negative entries, then two of the remaining three with equal parity. Within each group pairwise inner products have magnitude at least two since Hamming distances are even. The triple Gram determinant is at most $160$ when all have magnitude two by expansion, and at most $(36-16)6=120$ if any has magnitude at least four by starting with that pair. The pair Gram determinant is at most $32$. Projection away from earlier row groups cannot increase successive volumes, so $|\det X|^2\le160\cdot32\cdot6<180^2$. The code uses $180$ in place of $6^3$ in $R_6$, giving $1/4$ as required.

### Failed approaches and what replaced them

| Attempt | Obstruction | Effect on the proof |
|---|---|---|
| Positive semidefiniteness on all functions | The sign eigenvalue is negative in every even degree. | Compare its mass with alternating triples for products. |
| Uniform absolute bound using $b_k$ alone | At $k=n$ the cost $b_n/a_n=(2n-3)/3$ diverges. | Separate row and column defects, then count their prefix locations. |
| Extending the scalar bound down to 41 | Its normalized lower estimate rounds down to $-16523/10^6$ there. | Direct trace enumeration covers 41 and all smaller orders of the theorem. |
| Row norm bound at six | It gives $3/10$ against a ceiling of $1/4$. | Use parity and grouped Gram determinants. |

Run the following from this directory with Python 3.10 or later. The run is deterministic and uses no seed, external package or network access. The finite computations certify inequalities in the proof. They make no claim about any cryptographic security assumption.

~~~bash
out=$(mktemp -d)
python3 verify.py > "$out/results.json"
cmp results.json "$out/results.json"
~~~

## 6. Exact equality on products

**Corollary.** For every $n\ge5$ and every sign matrix $X$, the following are equivalent.

1. $\langle f,Z_nf\rangle=0$.
2. No two nonsingular $2\times2$ minors have both disjoint row sets and disjoint column sets.
3. Deleting at most one row or at most one column leaves a rank-one matrix.

First, (3) implies (1). Multiplying rows or columns by signs changes $f$ by a constant sign at most. Up to those operations and transposition only one column may differ from the all-ones column. Thus $f$ depends on a single assignment and belongs to the sum of the trivial and standard representations. Both eigenvalues vanish.

To see that (2) implies (3), call two rows equivalent if they are equal up to sign. For two inequivalent rows the nonsingular minors on them are exactly the edges of a complete bipartite graph on columns, cut by the coordinatewise ratio of the two rows. For two disjoint inequivalent row pairs their two cuts must be stars with the same center. Indeed, a cut with both sides of size at least two has two disjoint edges. Any edge of the other cut must then hit both, impossible since every vertex, including a fifth one, belongs to some edge. Distinct stars admit disjoint edges as well.

If there are at least three row classes, a repeated class would give rows $x,x',y,z$ with $x,x'$ equivalent and $x,y,z$ pairwise inequivalent. The pairs $(x,y),(x',z)$ would have the same star, forcing $y,z$ equivalent. If every class is a singleton, every pair must cut a star since another disjoint pair exists. Three pairwise inequivalent rows cannot have this property. The product of two distinct star ratios cuts off two columns, and equal stars give equivalent rows. Thus there are at most two classes. With two singleton-free classes any two disjoint mixed pairs force the common cut to be a star, so deleting the center column suffices. With a singleton class delete its row.

For (1) implies (2), suppose two disjoint nonsingular minors exist. Let $\tau_1,\tau_2$ exchange their respective column pairs. The operator $D=(1-\tau_1)(1-\tau_2)$ annihilates the trivial and standard representations, since their sum is the permutation representation on single letters. Yet $Df$ is nonzero. Assigning the specified row pairs to the two column pairs yields the product of the two determinants times signs on the remaining positions.

For even $n\ge6$, the mass comparison of Sections 4–5 is strict when the sign mass is nonzero. At six this follows from the strict determinant bound, and at larger finite orders the recorded ratios are strictly below their ceilings. With zero sign mass, every component outside the trivial and standard representations that can occur has positive eigenvalue by (2), (4) and the checks in small. Thus $Df\ne0$ excludes equality.

For odd $n\ge7$ the only further zero shape is the sign twist of the standard representation, again by (2), (4) and small. Symmetrize on three positions disjoint from the two column pairs. This annihilates the sign twist because the ordinary permutation representation on single letters has no alternating component on a triple. The symmetrization of $Df$ is still nonzero. Its value at the chosen assignment includes the permanent of the remaining $3\times3$ submatrix on those positions divided by six. Every such sign permanent is $2\bmod4$, since changing one entry's sign changes two terms by $\pm2$ each, starting from six. This proves strictness.

At five another zero shape, $(2,2,1)$, prevents the last argument. The separate integer check equality.py normalizes the first row and column to $+1$ and exhausts the remaining $2^{16}$ possibilities. For a permutation with $c$ cycles and $s$ fixed points its coefficient in $2^n Z_n$ is
$$
 2^{n-c}\sum_{r=0}^s\binom sr\prod_{j=0}^{r-1}(2j-3),
$$
by choosing the $r$ fixed positions outside $U$. If $m(\sigma)$ is the bit mask of the assignment on the free entries and $x$ the mask of negative entries, then $f(\sigma)=(-1)^{x\cdot m(\sigma)}$. Accumulating each coefficient at $m(\sigma)\mathbin{\mathrm{xor}}m(\sigma\pi)$ over $\sigma,\pi$ and applying the Walsh transform gives exactly $2^n n!\langle f,Z_nf\rangle$ at every $x$. A minor is nonsingular precisely when its rectangle contains an odd number of negative entries.

| Two disjoint nonsingular minors | Zero energy | Positive energy |
|---|---:|---:|
| Absent | 126 | 0 |
| Present | 0 | 65,410 |

Replay with Python 3.10 or later and no random seed.

~~~bash
out=$(mktemp -d)
python3 equality.py > "$out/equality.json"
cmp equality.json "$out/equality.json"
~~~
