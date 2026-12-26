# An effective finite theorem for full occupancy

**Theorem.** For $s=m\ge28$ the pair and triple lower bound for arbitrary balanced cuts holds, with precisely the exceptional equality cases.

## 1. Setup

Each of $m$ labeled rows splits $2m$ colors into two halves. A row requires one edge across its halves. All selected colors must be distinct. Rows may be reversed, and $d_{ij}$ is the minimum number of exchanges to pass from row $i$ to row $j$ up to reversal. Write $F_J$ for the count on rows in $J$, $(m)_k$ for a falling factorial, and
$$
 f_J=F_J/(m)_{|J|}^2,\quad
 Q_J=\sum_{i<j\in J}\frac{2d_{ij}(m-d_{ij})}{m^2(m-1)},\qquad
 H_J=Q_J+(m-|J|+1)(f_J-1).
$$
Write $f,Q$ for the full list, $T=\sum_{i<j<k}H_{ijk}$, $G=Q+f-1-T$. We seek $G>0$ except when all but one cut agree or there are exactly two types at distance one. Both exceptions give $G=0$ by the count in Section 01 of the main note.

For row signs $a_i$ let $\rho$ be the Gram matrix of the unit vectors $a_i/\sqrt{2m}$. From (2) in the main note with three rows, or by the expansion in checks/identity.py, with $z_{ijk}=\mu_{\{i,j,k\}}$,
$$
 m^2(m-1)^2(m-2)H_{ijk}=m^3\det\rho_{ijk}/2-z_{ijk}^2 .
$$
Under uniform measure on colors the function $a_i a_j-\rho_{ij}$ is orthogonal to both $a_i,a_j$ and has squared norm $1-\rho_{ij}^2$. Its pairing with the part of $a_k$ perpendicular to both rows is $z_{ijk}/m$. Thus Cauchy–Schwarz gives $z_{ijk}^2/m^2\le\det\rho_{ijk}$, also in the dependent case. For any triple $J$,
$$
 \frac{\det\rho_J}{2(m-1)^2}
 \le H_J\le
 \frac{m\det\rho_J}{2(m-1)^2(m-2)}.
 \tag{1}
$$
Indeed the subtracted square in the numerator of that identity is at most $m^2\det\rho_J$.

Fix a nonexceptional list. Choose a balanced reference cut $O$ with halves $+,-$, and row orientations minimizing $R=\sum_i r_i$, with $r_i$ defect colors in each half of row $i$. A defect is a color with sign different from the reference. Write
$$
 g_i=m-r_i,\quad \tau=R/m,\quad U=\sum_i r_i^2/m^2,\quad
 A=\sum_i r_i g_i/m^2=\tau-U,\quad z=1-1/m .
$$
Let $d_c$ count defects in column $c$ and $e_L=\sum_{c\in L}d_c^2/m^2$ for each half $L$, $e=e_++e_-$. Then $r_i\le m/2$ and the two maximal column counts sum to at most $m$ by exchanging their colors in the reference. Consequently $e\le\tau$.

## 2. Restrict a possible failure

Suppose $G\le0$. Write $E_j$ for the sum of Gram principal minors of order $j$. Thus $E_2=2(m-1)Q$. First $E_3\le (m-2) E_2/3$ by projecting off a pair and summing. Hence $Q\le2$ from (1), $G\le0$ and $f\ge0$. A sharper estimate is
$$
 E_3\le 2E_2^2/(3m),\qquad T\le4Q^2/[3(m-2)].
$$
Indeed the derivative of $\det(I+t\rho)$ has only real negative roots, hence is log-concave for positive $t$, giving $(2E_2)^2\ge E_1\cdot6E_3$ at zero.

The incidence matrix of the two signed slots per row against all colors has every row and column sum $m$. The van der Waerden permanent theorem for a doubly stochastic $n$ by $n$ matrix gives a permanent at least $n!/n^n$. Applied after division by $m$ it gives $f\ge\binom{2m}m/4^m\ge1/(2\sqrt m)$, the last inequality following by induction. Since $q-4q^2/[3(m-2)]$ increases on $[0,2]$, and
$$
 \frac1{2\sqrt m}>\frac1{m-1}+\frac4{3(m-2)}\qquad(m\ge28),
$$
we must have $Q<1-1/(m-1)$. The displayed inequality holds at 28 and remains true on multiplying by $\sqrt m$ and increasing $m$.

Taking each row in turn as reference gives $\tau\le2zQ<2$ since $2d_{ij}(m-d_{ij})\ge m d_{ij}$. Let $c_{ij}$ count common defects. The directed exchange distance is $r_i+r_j-c_{ij}$, so direct summation gives
$$
 zQ=2A-e+\frac{4U-2\tau^2}{m}
      +\frac2{m^3}\sum_{i<j}c_{ij}(2r_i+2r_j-c_{ij}).             \tag{2}
$$
On each defect incidence $(i,c)$ in half $L$, use $d_c\le D_L(1-2r_i/m)+2r_i d_c/m$, where $D_L$ is the maximal degree in that half. Sum, using $D_++D_-\le m$, to get
$$
 e\le 2A-\tau+\frac2{m^3}\left(2\sum_i r_i^2+\sum_{i<j}c_{ij}(r_i+r_j)\right).
$$
Thus $Q\ge(\tau-2\tau^2/m)/z$. The numerator increases up to $\tau=2$, hence $\tau<1$ by the bound on $Q$. In particular
$$
 Q\ge q_0(\tau)=\tau-\frac{2\tau^2-\tau}{27}\quad\text{if }\tau\ge1/2,
 \qquad T\le\frac{4}{3\cdot26}.                                      \tag{3}
$$

## 3. Two defects on the same side pay for the third

A **mixed** edge has one color from each reference half. Choose independent uniform permutations of the halves, each assigning a color to every row. Let $B_i$ be the event that the mixed edge at row $i$ fails to cross its cut. Then exactly one assigned color is a defect. Let $W_{ij}$ denote the normalized count of choices of two disjoint crossing edges, one inside each reference half, at rows $i,j$ in either order. The denominator is $(m)_2^2$. Similarly $W_{ij}B_k$ denotes the normalized count of that pattern together with a bad mixed row $k$, with denominator $(m)_3^2$. Every partial pattern has equal numbers of used colors on either side, and unrestricted completion by mixed rows cancels in this normalization.

Keeping matchings with all edges mixed or exactly two edges within halves, and applying Bonferroni through degree three on all-mixed matchings and the union bound on the remaining rows of a within-half pair, yields
$$
 f\ge1-\sum_i\Pr(B_i)+\sum_{i<j}(\Pr(B_i B_j)+W_{ij})-\mathcal L,\qquad
 \mathcal L=\sum_{i<j<k}\Pr(B_i B_j B_k)+\sum_{i<j,\ k\notin\{i,j\}} W_{ij}B_k .
$$
Intersections are denoted by juxtaposition. Let $N_{ij}$ count ordered disjoint crossing edges for $i,j$ both contained in the same reference half, summed over the two halves. Then
$$
 G\ge\frac{3\sum_{i<j}N_{ij}}{(m)_2^2}+(m-2)\sum_{i<j} H_{ijO}-T-\mathcal L .       \tag{4}
$$
To see the coefficient, replace all rows except $i,j$ by $O$. The displayed Bonferroni estimate then holds with equality, $\Pr(B_i)=2r_i g_i/m^2$, and all single-row terms of $G$ vanish. For completeness, append $p$ copies of $O$ to rows $i,j$ and put $b=m-2$. For an initial matching using $2+h$ colors of one reference half, the normalized extension factor multiplied by $b-p+1$ is
$$
 (b-p+1)(b+h)_p(b-h)_p/(b)_p^2 .
$$
This is affine in $p$ for $|h|\le1$. For $|h|=2$ it equals $(b+1)(b+2)(b-p)(b-p-1)/[b(b-1)(b-p+2)]$. At $p=b$ it exceeds its affine extrapolation from $p=0,1$ by three. All other terms in $G$ are affine, and $G$ vanishes at $p=0,1$. Thus the two-row contribution is $3N_{ij}/(m)_2^2$, plus the $(m-2)H_{ijO}$ correction when assembling (4). The decomposition follows by linearity since the pair sum $Q$ is of degree at most two in the active row indicators.

Let $C_{ij}^L$ count choices of one defect of row $i$ and one of row $j$ in half $L$, at distinct colors. Put $M_{ij}=(C_{ij}^++C_{ij}^-)g_i g_j=(2r_i r_j-c_{ij})g_i g_j$, $M=\sum M_{ij}$. Nonexceptionality gives $M>0$. Otherwise there is at most one active row, or each active pair is forced to share both singleton defect sets, which also gives an exceptional list. After choosing the two defects we may choose the two good colors of the edges in that half in at least $(g_i-1)(g_j-2)$ ways. Consequently
$$
 N_{ij}\ge M_{ij}(1-1/g_i)(1-2/g_j).
$$
In each loss term of (4) every row uses one defect and one good color. If two defects are in $L$ and one is opposite, charge the two in $L$, say at rows $i,j$. The third row is $k$. There are three patterns, all mixed or a mixed row at $i$ or $j$ with the other two using within-half edges. Each costs at most $C_{ij}^L g_i g_j r_k g_k$ raw choices. If all three defects are in $L$, all edges must be mixed. Distribute this pattern equally over its three defect pairs. Thus
$$
 \mathcal L\le\frac{10}{3(m)_3^2}
   \sum_{i<j}M_{ij}(m^2 A-r_i g_i-r_j g_j).                      \tag{5}
$$

## 4. Control the triple correction and force a large value of A

Write $\rho=P+vv^T$ by orthogonally projecting all normalized rows off the reference unit vector. Then $E_2(P)=\sum_{i<j}\det\rho_{ijO}$. In an eigenbasis of $P$, each order-three minor of $P+vv^T$ is the product of the three eigenvalues plus three terms $v_i^2\lambda_j\lambda_k$. Hence $E_3(\rho)\le(\operatorname{tr}P/3+\|v\|^2)E_2(P)\le m E_2(P)$. Also $\det\rho_{ijO}\le16r_i g_i r_j g_j/m^4$ by projection. For $M_{ij}=0$ the determinant is zero, and otherwise $r_i r_j\le 2r_i r_j-c_{ij}$ by integrality and $c_{ij}\le2\min(r_i,r_j)$. From (1),
$$
 T-(m-2)\sum H_{ijO}\le\frac{2E_2(P)}{(m-1)(m-2)}
 \le\frac{M}{(m)_2^2}\frac{32(m-1)}{m^2(m-2)} .                    \tag{6}
$$

By (4)–(6), a failure requires $A\ge a_m$ where
$$
 a_m=\frac3{10}(1-2/m)^2\left[3(1-1/(m-1))(1-2/(m-1))
 -\frac{32(m-1)}{m^2(m-2)}\right]+\frac{2z}m .
$$
Indeed the per-pair threshold replaces each $m-1$ in the first product by $g_i,g_j$ and $2z/m$ by $(r_i g_i+r_j g_j)/m^2$. Relative to its value at $r_i=r_j=1$, increasing one $r$ costs at most $1.8(r-1)/[(m-1)(m-r)]$ in that product and gains $(r-1)(m-1-r)/m^2$ in the last term, which dominates for $m\ge28$.
We have $a_m\ge a_{28}>a=749/1000$. To check monotonicity put $u=1/m$. The leading positive term is
$0.9(1-2u)^2(1-u/(1-u))(1-2u/(1-u))$.
Its derivative is at most $-3.6(1-2/28)(1-1/27)(1-2/27)<-2$. The subtracted term $9.6u^2(1-u)(1-2u)$ is increasing on this interval and $2u(1-u)$ has derivative at most two.

## 5. A complementary lower bound on f

The inequality $A\ge a$ puts $\tau$ in $[a,1]$, with $U\le\tau-a$. For a uniform permutation of $n$ slots into $n$ colors, let $r$ be the number of forbidden cells and $u,v$ the sums of squares of row and column degrees. The number of ordered disjoint pairs of forbidden cells is $D=r^2+r-u-v$. At most $rD$ ordered triples are disjoint. Bonferroni gives
$$
 \Pr(\text{avoid})\ge1-\frac rn+\frac{D}{2n(n-1)}
               \left(1-\frac r{3(n-2)}\right).                         \tag{7}
$$

Retain the matchings using no defects, or exactly one defect in each reference half. The first count is the product of two ordinary avoidance probabilities. For half $L$, apply (7) with $n=m,\ r=R\le m$ to obtain the lower bound
$$
 h(e_L)=1-\tau+(\tau^2-\tau+a-e_L)/3 .
$$
Indeed the multiplier of $D$ in (7) is at least $(1-2/[(m-1)(m-2)])/(3m^2)$ for $m\ge6$. Here $D/m^2=\tau^2+\tau/m-U-e_L\le\tau^2\le\tau$. The loss $2D/[m^2(m-1)(m-2)]\le\tau/m$ is absorbed by the term $\tau/m$, and $U\le\tau-a$. A negative bound can be replaced by zero.

For the second count, choose the two defect incidences $(i,c)$ in the positive reference half and $(j,d)$ in the negative reference half. Color $c$ fills the negative slot of $i$ and $d$ fills the positive slot of $j$. All remaining positive slots must be filled from the positive reference half and likewise for the negatives. Writing $n=m-1$, the normalized contribution of these choices is the product of two residual avoidance probabilities divided by $m^2$. The positive-side board deletes column $c$ and row $j$, the other deletes column $d$ and row $i$.

For either side, denote its deleted color by $c$, write $\beta_c=d_c/m$, and note $r\le m(\tau-\beta_c)$, $u+v\le m^2(U+e_L-\beta_c^2)$. The multiplier of $D$ in (7) is at least $z/(3n^2)$ for $m\ge12$. The bound with this multiplier and the indicated upper estimate of $u+v$ decreases in $r\le m$ by differentiation. Thus the avoidance probability is bounded below by the positive part of
$$
 1-\frac{\tau-\beta_c}{z}+
 \frac{(\tau-\beta_c)^2+(\tau-\beta_c)/m-U-e_L+\beta_c^2}{3z}.
$$
This depends only on the deleted color in its own half. Sum over choices with weights $\beta_c$, using $\sum\beta_c=\tau$ and $\sum\beta_c^3\ge e_L^2/\tau$. The resulting lower bound is
$$
 \tau-\frac{\tau^2-e_L}{z}+
 \frac{\tau^3-\tau U-3\tau e_L+2 e_L^2/\tau+(\tau^2-e_L)/m}{3z}.
$$
The last term may be replaced by zero if negative, since the probability also satisfies the union bound before adding the correction in (7). As $e_L\le\tau^2$, $z\ge27/28$, $U\le\tau-a$, we may use the simpler bound
$$
 g(v)=\tau-\frac{28}{27}(\tau^2-v)
            +\frac{\tau^3-\tau(\tau-a)-3\tau v+2v^2/\tau}{3}.
$$
At most one $h(e_L)$ can be negative since $e\le1$ and $3(1-\tau)+\tau^2-\tau+a\ge a>1/2$. The function $g$ increases on $v\ge0$ and is positive at zero since $\tau^2-\tau+a\ge a-1/4$. This proves
$$
 f\ge h(e_+)h(e_-)+g(e_+)g(e_-).                                  \tag{8}
$$

## 6. Final scalar check

In (2), the overlap term is at least $(2e-4\tau/m)/m$ since $2r_i+2r_j-c_{ij}\ge2$ on overlaps and $\sum c_{ij}=(m^2 e-2m\tau)/2$. Thus
$$
 Q\ge 2A-e+\frac{4\tau-2A-2\tau^2+e-4\tau/m}{m-1}\ge 2a-e
$$
when $e\ge4/m$ as $A\le\tau\le1$. For $e<4/m$ the first bound already exceeds one, impossible.

By (3) and (8), a failure implies
$$
 P=\tau^2\left[h(e_+)h(e_-)+g(e_+)g(e_-)+\max\{2a-e,q_0(\tau)\}-1-\frac4{78}\right]\le0 .
$$
Use the cube $0\le X,Y,Z\le1$ with $\tau=a+(1-a)X$ and $L=2a-q_0(\tau)$, so $0<L<1$. Take $e=LY$ on the first cube and $e=L+(1-L)Y$ on the second. Use $e_+=eZ/2,\ e_-=e-e_+$ by symmetry. The maximum selects the first branch on the first cube and the second on the second cube. In both cases $P$ is a polynomial of coordinate degrees $(8,4,4)$, and all its Bernstein coefficients in those degrees exceed $1/1000$. The exact certificate below proves this finite arithmetic statement. Since the Bernstein basis functions are nonnegative and form a partition of unity on the cube, this contradicts $P\le0$ and proves the theorem.

## Certificate and limitations

For a monomial $x^k$ its coefficient at Bernstein index $j$ in degree $d$ is $\binom jk/\binom dk$ when $k\le j$ and zero otherwise, by expanding $(x+1-x)^{d-k}x^k$. Apply that formula in each coordinate. The program full_check.py expands both polynomials with rational arithmetic and verifies all 450 inequalities. Run with assertions enabled, Python 3.10 or later.

~~~sh
out=$(mktemp -d)
python3 full_check.py > "$out/full_check.json"
cmp full_check.json "$out/full_check.json"
~~~

The two counts in Section 5 are only a subset of the matchings, so a negative scalar certificate at a smaller size would not refute the desired sign. Equations (4)–(6) keep more detail for small sizes, and (7) can use actual degrees and the deleted row as well as the deleted column. The argument here applies only at full occupancy. Unused colors change the equality between the numbers of defects selected on the two sides.

