# A random permutation controls the last two support sizes

## Result

A permutation of a finite palette produces a random number of positive matches. Its variance and an elementary ratio of binomial coefficients explain the positivity of the last support coefficient in a balanced-cut counting problem. With one fewer label, a permutation has one spare color. Pairing this spare color with a selected label gives a second positivity result whenever the palette itself is balanced.

Let $n=b+c$, $2\le b\le c$, $c\ge3$. Each of $t$ labelled rows specifies a positive $b$-subset $X_i$ of an $n$-color palette. On adding $m-b$ fixed positive colors and $m-c$ fixed negative colors we obtain balanced cuts of $2m$ colors. Let $d$ be a nonnegative integer. In the subset inversion below, the ambient half-size changes with the number of rows, while $d$ stays fixed.

**Theorem.** For $t=n$, every Newton coefficient $\Delta^j W_T(0)$ of the support polynomial defined below is nonnegative. The polynomial is positive at every integer $d\ge0$ unless all but at most one row agree or exactly two types occur and differ by one exchange. In those exceptional cases it vanishes identically.

For $t=n-1$ the Newton coefficients are again nonnegative when $b=c$. More generally this holds when

$$
(c-b)\sum_{i<j<k}\big(b-|X_i\triangle X_j\triangle X_k|\big)\ge0.
$$

These assertions apply to arbitrary palette size. Lower support sizes are separate questions. The proof uses no finite enumeration.

## The support polynomial

Write $(x)_j=x(x-1)\cdots(x-j+1)$ and $f_j(d)=(d)_j$ for $j\ge0$, with $f_{-j}(d)=1/(d+j)_j$ for $j>0$. Each label has a positive and a negative slot. Let $U_T(p,q)$ count ways to choose $p$ positive and $q$ negative slots covering all labels of $T$ at least once, and inject the chosen slots into distinct palette colors compatible with their signs. Set

$$
V_T(d)=\sum_{p,q}U_T(p,q) f_{b-p}(d) f_{c-q}(d),\qquad
Z(d)=2(d+c)_c .
$$

For $\delta_{ij}=|X_i\setminus X_j|$ write $D_1=\sum_{i<j}\delta_{ij}$ and $D_2=\sum_{i<j}\delta_{ij}^2$. For a triple use $u=2\delta_{ij},v=2\delta_{ik},w=2\delta_{jk}$ and $z_{ijk}=b-|X_i\triangle X_j\triangle X_k|$. Let $C,D$ sum $2(uv+vw+wu)-u^2-v^2-w^2$ and $uvw+z_{ijk}^2$ respectively over triples. Define

$$
P(m)=(m)_b(m)_c,\quad A(m)=(m-1)_{b-1}(m-2)_{c-2},
\quad B(m)=(m-2)_{b-2}(m-3)_{c-3}.
$$

With $\Delta L(m)=L(m+1)-L(m)$, the support polynomial is

$$
\begin{aligned}
\frac{W_T(d)}{Z(d)}={}&(d+1)\big[V_T(d)-(\Delta^t P)(d)\big]\\
&+2\left.\Delta^{t-2}[(mD_1-D_2)A(m)]\right|_{m=d+2}\\
&-\left.\Delta^{t-3}[(mC/2-D)B(m)]\right|_{m=d+3}.
\end{aligned} \tag{1}
$$

The factor $Z$ clears denominators because at most one factorial index is negative and its magnitude is at most $c$. In the counting problem, define $F_I$ to count disjoint crossing edges for labels $I$ and put

$$
H_I=\frac{\sum_{i<j\in I}2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
-(m-|I|+1)\left(1-\frac{F_I}{(m)_{|I|}^2}\right).
$$

The identity established in CORE.md is $Z(d)P(m)(H_I-\sum_{|J|=3}H_J)=\sum_{T\subseteq I}W_T(d)$ at $d=m-|I|$, with $W_T=0$ for $t<4$ or $t>n$. Only the explicit expression (1) is needed here.

## Two elementary remainders

For $0\le k\le c$ put

$$
R_k=\frac{(d)_k}{(d+k)_k}=\frac{\binom{2d}{d+k}}{\binom{2d}d},
\qquad \Phi_k=k^2-(d+1)(1-R_k).
$$

The ratio vanishes for $k>d$. The exact expansion is

$$
\Phi_k=\sum_{j=1}^{k-1} 2j(k^2-j^2)\frac{(d)_{j-1}}{(d+j+1)_j}. \tag{2}
$$

Indeed, with $S_j=(d)_j/(d+j+1)_j$, we have $(d+1)(R_j-R_{j+1})=(2j+1)S_j$ and $S_{j-1}-S_j=2j(d)_{j-1}/(d+j+1)_j$. Telescoping twice gives (2). In particular $\Phi_k>0$ at every $d\ge0$ when $k\ge2$, already from $j=1$.

A second remainder, for $0\le r\le c-1$, is

$$
\begin{aligned}
Q_r&=\frac{(d-1)_r}{(d+r)_r},\qquad
\Psi_r=d\left[r(r+1)-(d+1)(1-Q_r)\right]\\
&=\sum_{j=1}^{r-1}(2j+1)\big[r(r+1)-j(j+1)\big]
\frac{(d)_j}{(d+j+1)_j}. \tag{3}
\end{aligned}
$$

Here $Q_0=1$. For $j\ge1$ let $T_j=(d-1)_{j-1}/(d+j)_{j-1}$. Now $(d+1)(Q_{j-1}-Q_j)=2j T_j$ and $d(T_j-T_{j+1})=(2j+1)(d)_j/(d+j+1)_j$. The same summation proves (3), also at $d=0$.

Each denominator in (2) and (3) divides $Z$, leaving a product of factors $d+a$ with positive integer $a$. Multiplication by any such factor preserves nonnegative expansion in falling factorials by $(d+a)(d)_j=(d)_{j+1}+(a+j)(d)_j$. Thus $Z\Phi_k$ and $Z\Psi_r$ have nonnegative Newton coefficients.

## All colors used once, with $t=n$

Assign a uniform permutation of the colors to the labels, one each. Write $K$ for the number of positive assignments minus $b$. Its mean is zero. Two labels are both positive with probability $(b^2-b+\delta_{ij})/(n)_2$, so

$$
\mathbb E K^2=\frac{2D_1}{(n)_2}.
$$

One way to see the cancellation is to subtract the variance in the case of identical rows, which is zero. Every single-label marginal is unchanged and the pair probabilities increase by $\delta_{ij}/(n)_2$.

Every label must use precisely one color in $V_T$, hence $V_T/n!=\mathbb E R_{|K|}$. The three differences in (1) use the leading coefficients of $P$ and $mA$, and the last difference vanishes by degree. Therefore

$$
\boxed{\frac{W_T(d)}{Z(d)n!}=\mathbb E\Phi_{|K|}.} \tag{4}
$$

Equality is equivalent to $|K|\le1$ on every permutation. The maximum number of positive assignments equals the matching number of the bipartite graph of positive incidences, since a partial assignment extends to a permutation. The maximum number of negative assignments has the analogous description.

By König's theorem a vertex cover of size $b+1$ or smaller exists for positive incidences in the equality case. There are $n>b+1$ rows, so at least one uncovered row forces at least $b$ color vertices into the cover. If a row vertex is used then all other rows must be the same $b$-subset. Otherwise the union of all positive sets has size at most $b+1$. The negative graph gives the same dichotomy with $c$ in place of $b$. Unless all but at most one row agree, the positive intersection has size at least $b-1$ and the union size at most $b+1$. Thus there are at most two types and they differ by one exchange. The converse follows by changing at most one row of a constant family or by bounding both unions.

## One spare color, with $t=n-1$

Assign a uniform permutation to the $n-1$ labels and one spare position. Write $h$ for the number of positive assignments on the labels, $l=h-b$, and $r=\max(l,-l-1)$, so $r(r+1)=l(l+1)$. For each label $i$ define

* $I_i$ as the indicator that the assigned and spare colors have opposite signs in row $i$.
* $L_i=h+\mathbf 1_{\text{spare}\in X_i}-b$.

Every injection in $V_T$ has either one slot per label, or a single doubled label. For the first case the weight is $f_{-l}f_{1+l}=d Q_r$. In the second, swapping the spare color with the assigned color at the doubled label produces the same injection into signed slots. This accounts for the factor $1/2$ in

$$
\frac{V_T}{n!}= d\mathbb E Q_r+\frac12\sum_i\mathbb E[I_i R_{|L_i|}].
$$

As before, subtracting the common-row case in the second factorial moment gives $\mathbb E[r(r+1)]=2D_1/(n)_2$. Also $\frac12\sum_i\mathbb E I_i=bc/n$.

Evaluation of (1) by its leading two powers gives

$$
\frac{W_T}{Zn!}=(d+1)\left(\frac{V_T}{n!}-d-\frac{bc}{n}\right)
+\frac{2dD_1}{(n)_2}+\frac{2bcD_1-2D_2}{(n)_3}-\frac{C}{2(n)_4}. \tag{5}
$$

In detail, $P$ is monic of degree $n$ with next coefficient $-\binom b2-\binom c2$. The corresponding coefficient of the monic degree $n-3$ polynomial $A$ is $1-\binom b2-\binom c2$. For $B$ only the leading coefficient one is needed. Use $\Delta^{q-1}x^q=q!(x+(q-1)/2)$.

We claim the exact identity

$$
\boxed{
\frac{W_T}{Zn!}=\mathbb E\Psi_r
+\frac12\sum_i\mathbb E[I_i\Phi_{|L_i|}]
+\frac{3(c-b)}{(n)_4}\sum_{i<j<k} z_{ijk}.} \tag{6}
$$

It remains to justify the quadratic terms in $L_i$. Fix $i$ and write $x_i(a)=\mathbf 1_{a\in X_i}$, $g_j=x_j-x_i$, $j\ne i$. For the permutation $\pi$, $L_i=\sum_{j\ne i}g_j(\pi_j)$, since assigning all positions according to row $i$ would give exactly $b$ positives. We have

$$
\sum_a g_j(a)=0,\quad \sum_a g_j(a)^2=2\delta_{ij},\quad
\sum_a g_j(a)g_k(a)=\delta_{ij}+\delta_{ik}-\delta_{jk}=:A_{ijk}.
$$

In $\mathbb E[I_i L_i^2]/2$ a single squared term contributes $(2bc-n)\delta_{ij}/(n)_3$. Indeed, after assigning color $a$ to label $j$, the number of unordered opposite pairs left at row $i$ is $(b-x_i(a))(c-1+x_i(a))$. Exactly $\delta_{ij}$ colors of each sign have $g_j(a)^2=1$.

For a cross term on $j<k$ assign distinct colors $a,e$ to these labels. The remaining number of opposite pairs is

$$
bc-n+(b-c)(x_i(a)+x_i(e)-1)+\mathbf 1_{x_i(a)\ne x_i(e)}.
$$

Multiply by $g_j(a)g_k(e)$ and sum over $a\ne e$. The constant gives $-(bc-n) A_{ijk}$. The linear part has zero sum before removing the diagonal. Its diagonal uses

$$
\sum_a(2x_i(a)-1)g_j(a)g_k(a)
=b-\sum_{p<q\in\{i,j,k\}}|X_p\cap X_q|+2|X_i\cap X_j\cap X_k|=-z_{ijk}/2 .
$$

The opposite-sign indicator gives $-2\delta_{ij}\delta_{ik}$ by separating the two signs, since $\sum_{a\in X_i}g_j(a)=-\delta_{ij}$. Thus the cross term contributes

$$
\frac{2}{(n)_4}\left[-(bc-n)A_{ijk}+\frac{b-c}{2}z_{ijk}-2\delta_{ij}\delta_{ik}\right].
$$

Sum over distinguished $i$ and unordered $j,k$ disjoint from $i$. The sum of $A_{ijk}$ is $(n-3)D_1$, each $z$ occurs three times, and the sum of $\delta_{ij}\delta_{ik}$ is $(C+4(n-3)D_2)/8$. Including the squared terms gives

$$
\frac12\sum_i\mathbb E[I_i L_i^2]
=\frac{2bcD_1-2D_2}{(n)_3}-\frac{C}{2(n)_4}
+\frac{3(b-c)}{(n)_4}\sum_{i<j<k}z_{ijk}.
$$

Substituting into (5) proves (6). Equations (2) and (3) prove the claimed Newton positivity whenever the last term in (6) is nonnegative.

## Why the third moment matters

With $n=5$, $b=2$ and rows $\{3,5\},\{1,4\},\{4,5\},\{2,3\}$, the four $z$ values sum to $-4$. The last term of (6) equals $-1/10$. Dropping it would overstate the coefficient. This example concerns the decomposition. The negativity of one summand gives no counterexample to the total inequality. For $b=c$ the summand vanishes on every family, including families with nonzero third moments.

## Reproducing the examples

Run `python3 top_audit.py` and compare standard output to `top_checks.json`. The script checks fourteen explicit families by computing (1) directly from slot injections and comparing with (4) and (6) by permutation enumeration, at every integer from zero through the degree bound $1+c+n-t$. The file records the masks, support sizes, correction signs and scaled Newton coefficients. These deterministic examples illustrate the identities. The proofs above apply to all sizes without using the examples.
