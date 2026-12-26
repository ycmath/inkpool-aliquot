# A three-cut induction for all orders up to 42 colors

**Theorem.** On $2m$ colors let $s$ balanced, labeled, possibly repeated cuts prescribe one crossing edge each. Count lists of pairwise disjoint edges, unordered within each edge, by $F_s$. For all $2\le s\le m\le21$,
$$
  1-\frac{F_s}{(m)_s^2}
  \ \le\ \frac{\sum_{i<j}h_{ij}}{m^2(m-1)(m-s+1)},
$$
where $h_{ij}$ counts edges crossing cut $i$ but missing cut $j$. Here $(m)_s=m!/(m-s)!$. The coefficient is attained when all but one cut agree, as follows from the single-outlier calculation in the two-type argument. The proof below combines a symbolic induction with integer inequalities on bounded profiles. The upper bound on $m$ belongs to this certificate.

## 1. Remove any edge, and keep the imbalances

Fix an integer horizon $M$. A state has $2n$ remaining colors and $1\le k\le n\le M$ remaining cuts. Write each cut as signs $a_i$ on the remaining colors, let $x_i=\sum a_i/2$ and $z_{ij}=\sum a_i a_j/2$, with summation over colors. Require $|x_i|\le M-n$. This class is closed under removing an edge and the cut receiving that edge, because a remaining imbalance changes by at most one. Write
$$
 Q=(n-k+1)\left(1-\frac{F}{(n)_k^2}\right)
$$
with $F$ the count for the current state. Define $K_i$ to sum over unordered edges crossing cut $i$, evaluate the argument on the residual state, and divide by $n^2$. The cut has $n^2-x_i^2$ such edges, hence for every $i$ and $k\ge2$,
$$
 Q=(n-k+1)x_i^2/n^2+K_i Q'.
$$

Seek the upper bound
$$
 Q\le L=\sum_i \frac{x_i^2}{n}
      +\frac{1}{n^2(n-1)}\sum_{i<j} W_n(x_i,x_j,z_{ij}).
$$
For $k=1$, omit the pair term and the bound is exact. On balanced states we will have $W_n(0,0,z)=(n^2-z^2)/2=h_{ij}$, giving the desired result.

## 2. A local sufficient condition independent of the order

Put $t=x^2+y^2,\ p=xyz,\ f=x^2y^2$, and write
$$
 E_n(x,y,z)=\frac{n^2-z^2}{2}-(n-\tfrac12)t+2p-f,
 \qquad W_n=E_n+D_n.
$$
The quantity $E_n$ gives the exact correction for two cuts. Indeed, taking $x=x_i,y=x_j,z=z_{ij}$, the imbalance after deletion is $y'=y-B$ where $B=(a_j(u)+a_j(v))/2$ on the edge $\{u,v\}$ crossing $i$. The two sides of $i$ have sizes $n\pm x$ and $a_j$ sums $y\pm z$. Hence
$$
 n^2K_i B=ny-xz,\qquad 2n^2K_i B^2=n^2-x^2+y^2-z^2.
$$
On substituting,
$$
 \frac{E_n(x,y,z)}{n^2(n-1)}
   =K_i\frac{(y')^2}{n-1}-\frac{y^2}{n}-\frac{x^2}{n^2}.
$$

It suffices to check two conditions.

1. For every admissible pair, $D_n\ge0$.
2. For every admissible triple $R$ at $n\ge3$,
$$
 \sum_{\{j,l\}\subset R}\big[(n-1)(n-2)E_n(j,l)+n(n-1)D_n(j,l)\big]
 \ \ge\
 \sum_{i\in R}\sum_{e\text{ crossing }i}W_{n-1}(R\setminus\{i\}\mid e).
 \tag{1}
$$
Here a pair argument abbreviates its current $(x,y,z)$ and the right side evaluates the two surviving cuts after deleting the endpoints of $e$.

**Proof of sufficiency.** For $k=2$, the exact correction formula and condition 1 give the result. For $k\ge3$, use the induction hypothesis on every residual state. Sum $L-(n-k+1)x_i^2/n^2-K_i L'$ over all $k$ choices of $i$ and multiply by $n^2(n-1)$. The exact correction formula gives
$$
 \sum_{j<l}(kW_n(j,l)-2E_n(j,l))
 -\frac{1}{(n-1)(n-2)}\sum_{|R|=3}\sum_{i\in R}\sum_{e\text{ crossing }i}
 W_{n-1}(R\setminus\{i\}\mid e).
$$
Each pair belongs to $k-2$ triples. Its share per triple in the first sum is
$$
 E_n+\frac{k}{k-2}D_n\ \ge\ E_n+\frac{n}{n-2}D_n
$$
by condition 1 and $k\le n$. Now (1) makes the sum nonnegative. Averaging the exact recursions for $Q$ proves $Q\le L$. The sign test uses all three possible first cuts together. It does not require a loss estimate for one prescribed prefix. $\square$

## 3. The finite certificate

Set $M=21$ and $D_2=0$. For $n\ge3$ take
$$
\begin{aligned}
300n^5D_n={}&3n^3(191n-273)(nf-p)\\
 &-(n-3)\big[753 n^2(t-2)p +50(3n-10)(nt-2p)f\big]\\
 &-7(n-13)_+n^4(t-2)p,
\end{aligned}
$$
where $(u)_+=\max(u,0)$. In particular $D_n(0,0,z)=0$. The coefficients were found by exploratory optimization and adjustment. Their validity on the claimed range is checked independently of that search.

The included program verify_potential.cpp tests condition 1 by the nonnegative integral intersection counts $(n\pm x\pm y\pm z)/2$, with the sign on $z$ the product of the other two signs. For condition 2 it enumerates nonnegative counts in eight joint sign classes summing to $2n$. For the class index $u\in\{0,\ldots,7\}$, bit $i$ equal to one means sign $-1$ at cut $i$. Flipping individual signs and permuting cuts preserves (1), so one can keep only $M-n\ge x_0\ge x_1\ge x_2\ge0$. The recursive enumeration first accumulates each imbalance starting at $-n$ and adding counts in its positive classes. It discards a prefix only when its imbalance already exceeds $M-n$, or the remaining positive counts cannot raise a negative imbalance to zero.

For each unordered pair of distinct sign classes the number of edges is the product of the two class counts. Same-class edges cross no cut. For every crossing cut the program subtracts the two endpoint contributions from the remaining two imbalances and their product sum, then looks up the exact residual weight. It multiplies (1) by the positive product $(300n^5)(300(n-1)^5)$. The arithmetic uses signed 128-bit integers. For $n\le21$ the magnitude of each scaled $E,D$ is below $10^{17}$ by the displayed formulas. Each side before its last scale factor is bounded by $3\cdot 21^2\cdot2\cdot10^{17}$, and the last factor is less than $2\cdot10^9$. All intermediates fit. Ordinary integer operations on class counts and indices are also within range.

The run in potential.tsv checks 21,362 pair profiles and 1,248,477 triple profiles. Of the triple checks 3,099 are equalities and none fail. Repeated equivalent profiles may occur. No random sampling is used. Together with the symbolic induction this proves the theorem, including every order in the displayed range.

## 4. What fails next

Raising the horizon to $22$ leaves a failed local test at $n=14$ with imbalances $(8,0,0)$ and sign-class counts $(1,0,7,6,13,0,1,0)$. The negative result concerns (1) for this explicit potential. It does not refute the original balanced-cut inequality. The reduction to triples works for every horizon, so a different nonnegative correction satisfying (1) would extend the theorem.
