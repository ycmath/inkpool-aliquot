# Choosing the observation with the smallest return

For a probability law on n signs with every four signs uniform, let $v_A$ be the moment of a product and $V_t=\sum_{|A|=t}v_A^2$. We obtain
$$
M_9<2.903,\qquad M_{10}<5.892.
$$
All inputs and the notation up to (7) are as in R11. Neither the cell lemma (8) of R11 nor its contraction estimate (5) is needed.

## The observation can be selected from one-step return data

Lift to $Y=(U,UX_1,\ldots,UX_n)$ with $U$ a fair independent sign, so $N=n+1$. This law is invariant under simultaneous reversal and uniform through strength five. Let $m_A$ denote moments of $Y$, $D$ its density against the uniform law, equal to the old density evaluated at $X$. The average under the lifted law of the sum of its neighbors' densities is
$$
0\le N+\sum_{t=6,8,\ldots}(N-2t)\sum_{|A|=t}m_A^2.
$$
The neighbor sum on a product of $t$ signs multiplies by $N-2t$. Thus choose a six-set with minimum $v=|m_A|$. Then
$$
 v^2\le \frac{N}{(12-N)\binom N6}=\frac1{42}.
$$
Here $N=10,11$. Access to the coefficient sign is unnecessary. Its square can be measured by the round trip (1) of R11, now with a six-set and two five-coordinate views. Weakest return is enough, and any observed return at most $(31/200)^2$ will work.

On the 64 cells of that six-set, probabilities are $(1\pm v)/64$, with 32 cells of each sign. Thus the sum of $y=D/C$ over each cell is $s_\pm=(8/3)(1\pm v)$, because $C=6,12$ respectively.

## A cost tailored to the observed return

Set $\ell=(20v-2)/9+3/200$ for nine signs and $(20v-2)/9$ for ten. Use $c=7/10-11v/5$ or $7/10-4v/5$, respectively. The unperturbed slope is
$$
(1-s_-/2)+(1-s_-/3).
$$
It assigns equal quadratic penalty $e^2-\ell e$ to the values associated with two and three equal positive entries in a smaller cell. The small perturbation and $c$ were chosen by exploration, then verified over the full interval.

Write $q_9=97/1000$, $q_{10}=27/250$, $\gamma=22-2n$. In R11 notation (6),(7), let
$$
 K=\max\left\{2cC,\max_{t\ge7}\gamma(u_t-\ell C b_t)/c_t\right\}.
$$
Here $(c_t),(b_t),(u_t)$ are exactly the three lists in R11 p. 8, indexed from 7 to $n$. Define $z=1-s_+/3$, $p=s_+z(z-\ell)$. For all nonnegative entries $y_i$ summing to $s_\pm$ and $e_i+h_i=1-y_i$ with $h_i\ge0$, we have
$$
 \sum_i y_i(e_i^2-\ell e_i+c h_i)\quad
 \begin{cases}
 \ge p & (+),\\
 > (16/3) q_n K/C^2-p & (-).
 \end{cases}
$$

To verify, minimize the summand in $e$ at $\min(1-y,b)$, $b=(c+\ell)/2$. The resulting function of $y$ is $y[c(1-y)-b^2]$ on $[0,1-b]$ and $y(1-y)(1-y-\ell)$ on $[1-b,\infty)$. The first is concave and the second strictly convex because its second derivative at the join is $2-3c-\ell>0$. Concentrate light entries to endpoints except possibly one, then equalize all heavy entries. At least one heavy entry is necessary since $s_\pm>1-b$. There are at most four because $5(1-b)>s_+$. All parameter inequalities follow by testing $v=0,31/200$.

The result reduces to one exceptional light $x=u(1-b)$ and $k$ equal heavy entries, $k=1,2,3,4$. An absent light is represented by $u=0$. Thus set $w=1-(s_\pm-x)/k$ and check
$$
 x[c(1-x)-b^2]+(s_\pm-x)w(w-\ell)
$$
against the two thresholds above. The differences, using each candidate for $K$ on the minus side, are polynomials of degree at most three in **each** of $v,u$. The exact verifier checks the whole rectangle $[0,31/200]\times[0,1]$, even if a nominal heavy entry would be outside its range. It uses tensor Bernstein coefficients and dyadic subdivision when needed. Four plus-side and five plus-side coefficients respectively vanish, every minus-side coefficient is strictly positive. There are 62 and 54 terminal rectangles, 1,856 coefficients in all.

## Return to the objective

Summing these two inequalities on the 32 pairs of cells and normalizing by the sum of all entries, $32(16/3)$, gives
$$
 q_nK<C^2\mathbb E_\nu(e^2-\ell e+c h)
 \le \sum_{t\ge7}(u_t-\ell C b_t)V_t+(2cC/\gamma)\mathbb E_\nu Z
 \le K\delta
$$
by (6),(7) and the R11 upper bound for $\mathbb E_\nu W^2$. Thus $\delta>q_n$. Compactness proves the strict bound on each maximum. This does not assert attainment of any new lower bound.

Run `python3 weak6.py` in this directory (Python 3.10+, no external package, no random seed, stdout). The certificate uses rational arithmetic independently of optimization. Earlier attempts using just the unobserved mean or a single cardinality per cell lost the improvement. One cannot assume two and three equal masses are the only minimizers. At small loads the concave light entry can improve on both.
