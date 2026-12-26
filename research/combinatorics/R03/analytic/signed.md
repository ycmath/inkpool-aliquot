# A stronger four-cut inequality and the all-order question

This supplement uses the notation of analytic.md. It considers the highest signed moment alone. For each set of $t$ cut labels define $N_L$ and its aligned value $N_L^0$ as in the signed-moment proof, and write $S_L=\sum_{i<j\in L} h_{ij}$.

**Signed-moment conjecture.** For $2\le t\le m$ and arbitrary balanced cuts on $2m$ colors,

$$
1-\frac{N_L}{N_L^0}\le \frac{4 S_L}{m(m-1)(2t-1)}.
$$

**Theorem.** This holds for all $t\le 4$. In particular it need not be combined with lower-order corrections in order four.

For $t=2$ the inequality is exact. For $t=3$, the signed-moment expansion gives slack before normalization $4n^2(nG_L-4y^2)$, with $y$ the mean product of the three cuts. It is nonnegative by the four-class bound $G_L\ge y^2$ for $n=2m\ge6$.

Take $t=4$. From the signed expansion the raw slack is $4n^2$ times

$$
T=n^2(R+4P)+n(n-18)G-4(n-24)Y-16nX-24(nZ-B).
$$

The estimates (3) and (5) of analytic.md imply

$$
T\ge (5n^2/2-18n)G-(28n-192)Y.
$$

For $n\ge12$, $G\ge Y$ yields $T\ge (n-12)(5n-32)G/2\ge0$. At $n=10$ each triple has an odd number of negative products because every sign has five negatives. Thus $|y_i|\le4/5$ and $G\ge7Y/5$, giving $T\ge70G-88Y\ge0$. At $n=8$, if all $|y_i|<1$ then $G\ge2Y$ and $T\ge16G-32Y\ge0$. Otherwise the star or repeated-cut estimate $X\le Y/2$ gives $T\ge16G+64Y-128X\ge0$. This proves the theorem.

## Why the conjecture would give the original inequality in every order

For $s$ cut labels let $F_s$ count pairwise disjoint crossing choices and write $S=\sum_{i<j}h_{ij}$. The expansion of crossing indicators gives

$$
4^s F_s=\sum_{L\subseteq [s]}(n-2|L|)_{2s-2|L|} N_L.
$$

All outer weights are positive. A fixed pair occurs in $\binom{s-2}{t-2}$ subsets of size $t$, so applying the conjecture through order $s$ provides a bound on $(m)_s^2-F_s$ of the form $C(m,s)S$. The coefficient can be evaluated using a common equality example for every subset.

Take $t-1$ copies of cut $A$ and one distinct cut $B$. For a uniform ordered choice of $2t$ distinct colors, first condition on the two colors given to $B$. The signed mean of the remaining $t-1$ products in $A$ depends only on whether those two colors lie across $A$ or on the same side. The two values are

$$
u=\frac{\binom{m-1}{t-1}}{\binom{n-2}{2t-2}},
\qquad
v=\frac{\binom{m-2}{t-1}-\binom{m-2}{t-2}}{\binom{n-2}{2t-2}},
$$

by extracting coefficients from $(1-w^2)^{m-1}$ or $(1-w^2)^{m-2}(1\pm w)^2$. With $h=h_{AB}$ there are $h$ unordered edges lost and $h$ gained in replacing the last $A$ by $B$. The signed mean drops by $4h(u-v)/[n(n-1)]$. Dividing by the aligned signed mean $\binom{m}{t}/\binom{n}{2t}$ gives exactly $4(t-1)h/[m(m-1)(2t-1)]$, so the conjectured equality holds for an outlier. Subsets excluding the outlier are already aligned.

For the full crossing count with $s-1$ copies of $A$ and one $B$, the first $s-1$ choices use two independent uniform $(s-1)$-subsets of the two $A$ halves. Let $Z$ be the deviation of their total in one $B$ half from $s-1$. If the cuts exchange $d$ colors in each direction, the sum of the two hypergeometric variances is

$$
\mathbb E Z^2=\frac{(s-1)(m-s+1)h}{m^2(m-1)},\qquad h=2d(m-d).
$$

The number of final edges available in $B$ is $(m-s+1)^2-Z^2$. Consequently the normalized deficit is exactly $S/[m^2(m-1)(m-s+1)]$ with $S=(s-1)h$. This determines the coefficient in the subset sum, proving the claimed implication.

The higher-order signed inequality is only a sufficient condition. Its failure at an order $t\ge5$ would leave the original crossing-count conjecture open there.
