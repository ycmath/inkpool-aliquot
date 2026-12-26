# Adding a different cut increases the second difference on a two-row background

## Statement

Each row is a balanced cut of the same $2m$ distinguishable colors. Each labeled row requires an edge with one endpoint on each side of its cut. Write $F_J$ for the number of choices with all endpoints distinct, $f_J=F_J/(m)_s^2$ for $s=|J|$ and $(m)_s=m!/(m-s)!$. Let $\delta_{ij}$ count colors positive on row $i$ and negative on $j$. Use the same $m$ for all sublists. Define
$$
 H_J=\sum_{\{i,j\}\subseteq J}\frac{2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
       +(m-s+1)(f_J-1),\qquad G(J)=H_J-\sum_{T\subseteq J,\ |T|=3}H_T.
$$
The forward difference $\Delta_A G(J)=G(JA)-G(J)$ adds a fresh labeled copy. All lists in a difference must have at most $m$ rows. Rows may coincide.

**Theorem.** For all balanced cuts $A,B,C,D$ and $h\ge0$ with $h+5\le m$,
$$
                 \Delta_A\Delta_B^2G(B^hCD)\ge0.                   \tag{1}
$$
In particular $\Delta_A\Delta_B G(B^hCD)\ge G(ABCD)$ for $h+4\le m$. For $p,q\ge1$, $p+q+2\le m$,
$$
 G(A^pB^qCD)\ \ge\ pq\,G(ABCD)+\max\{G(A^pCD),G(B^qCD)\}.           \tag{2}
$$
These inequalities are analytic. Using the four-row theorem of *A lower bound for matchings across balanced cuts* (R8, Appendix A) gives $G(A^pB^qCD)\ge0$ at every density, with precisely the R8 equality cases. The four-row theorem is the only external input to that conclusion. No unrestricted sign of the mixed differences is asserted.

## Curvature weights

For $|J|=s$, $b=m-s$, let $j$ be the absolute difference between the number of used positive colors of $B$ and $s$ in a matching of $J$. The residual sides have sizes $b+j,b-j$. For one initial matching, the contribution to $(b-h+1)f_{JB^h}$, apart from the factor $(m)_s^{-2}$, is
$$
 K_j(b,h)=(b-h+1)\frac{(b+j)_h(b-j)_h}{(b)_h^2}.
$$
Falling factorials are zero past the size of a nonnegative integer set. The correction from pairs and triples in $G$ is affine in $h$. Indeed for a single initial row $i$, $j\in\{0,1\}$ and $K_j(b,h)=b+1-h(1+j^2/b)$, while $\mathbb E[j^2]=2\delta_{Bi}(m-\delta_{Bi})/m^2$. This gives $H_{iB^h}=0$, so any triple containing two new copies vanishes. Direct subtraction gives
$$
 L_j(b,h):=\Delta_h^2K_j(b,h)=
 \frac{(b+j)_h(b-j)_h}{(b)_h^2}\,
 \frac{j^2(j^2-1)}{(b-h)^2(b-h-1)}.                              \tag{3}
$$
Thus $\Delta_B^2 G(JB^h)$ is the sum of $L_j(b,h)/(m)_s^2$ over matchings of $J$. All weights are nonnegative, and $L_0=L_1=0$.

## Comparing the two sums

Set $b=m-3$, $M=m-4=b-1$ and $d=b-h-2\ge0$. For initial rows $CD$ only $j=2$ contributes, meaning the four endpoints lie together in one half of $B$. For $ACD$ the possible contributing indices are 2 and 3. Discard the nonnegative contributions of those $ACD$ matchings whose restriction to $CD$ did not have $j=2$. For each retained $CD$ matching let $n_i$ count $A$ extensions giving $j=i$. By (3), after dividing by the positive $L_2(b,h)/(m)_3^2$, the lower bound on the left side of (1) is the sum over $CD$ matchings with $j=2$ of
$$
 w=n_2+r n_3-T,\qquad
 r=\frac{L_3(b,h)}{L_2(b,h)}=\frac{6d(b+3)}{(b-2)(d+5)},\qquad
 T=(b+1)^2\frac{L_2(b+1,h)}{L_2(b,h)}
   =\frac{(b-1)(b+3)(d+2)}{d+5}.
$$
For $b=2$ index 3 is impossible, so set $r=6$. In all cases $0\le r\le6$ and
$$
                   T=M(M+1)-M(M-1)(6-r)/10.                   \tag{4}
$$

Fix the half of $B$ containing the four endpoints. In this half let $\ell$ be the number of used $A$ positives, and $y,z$ the numbers of unused $A$ positives and negatives. Thus $y+z=M$. The untouched half contains $z+4-\ell$ positives and $y+\ell$ negatives by balance. A crossing between the two halves of $B$ retains index 2. An edge in the depleted half increases it to 3. Hence
$$
 n_2=z(z+4-\ell)+y(y+\ell),\quad n_3=yz,\qquad
 w=(r-2)yz+(3-\ell)z+(\ell-1)y+M(M-1)(6-r)/10.
$$
The sum is affine in $r$, so it suffices to prove its sign at 0 and 6.

**At $r=6$.** If $1\le\ell\le3$ every summand is nonnegative. For $\ell=4$ we have $w=(4y-1)z+3y$, negative only if $y=0$. The reversed case is $\ell=0,z=0$. Each such bad matching has weight $-M$.

**At $r=0$.** With $u=\min(y,z)$,
$$
 w\ge -2u(M-u)-M+4u+3M(M-1)/5
    =2(u-M/2+1)^2+M^2/10+2M/5-2.
$$
This is nonnegative for $M\ge3$. For $M=1,2$ direct substitution leaves only the same two bad cases, each of weight at least $-M$.

**Switching.** Suppose $\ell=4,y=0$. Every unused color in this half is $A$ negative. Choose any such color and either of the two labeled edges. Replace the endpoint on the same side of that edge's required cut as the chosen color. These $2M$ new matchings still have $j=2$ for $CD$. They have $\ell=3,y=1,z=M-1$. Each image has a unique possible inverse since its sole used $A$ negative must be exchanged with its sole unused $A$ positive. Reversing signs yields a disjoint family with $\ell=1$. At $r=6$ the new weight is $4(M-1)+2$. At $r=0$ for $M=1,2$ it is $2-2(M-1)+3M(M-1)/5\ge1$. These distinct images cover every deficit. Summing within each half proves (1).

## Consequences and equality

For zero or one row $H=0$. For two rows exactly $2\delta_{ij}(m-\delta_{ij})$ first edges reduce the second count by one below $(m-1)^2$, so $H=0$ as well. Consequently $G$ vanishes through size three. Sum (1) first over $h$ to prove the mixed bound, then once more to get $\Delta_A G(B^q CD)\ge qG(ABCD)$. Convexity from (3) gives (2) after interchanging $A,B$ for the other bound. Also $G(B^qCD)\ge0$ by (3) and its zero initial values.

Call two cuts identical up to reversal. With three or more distinct cuts, or with two types represented twice each in $ABCD$ at distance $\min(\delta,m-\delta)\ge2$, strictness follows from R8 for $ABCD$. Otherwise, the only remaining nonexceptional possibility has a minority type in $ABCD$ repeated through $A^p$ or $B^q$ to multiplicity at least two, with its distance to the majority at least two. The corresponding term $G(A^p CD)$ or $G(B^q CD)$ is strictly positive by the four-row theorem at multiplicity two and (3).

Conversely, all but one row identical gives zero by $H_{iB^h}=0$. With two types at distance one, each edge of one type contained in a half of the other uses its sole exceptional color there. The net imbalance in every matching is therefore at most one in absolute value. Equation (3) and the zero values at multiplicities zero and one give zero throughout.

## Failure record and reproduction

| Attempt | Exact obstruction | Change |
|---|---|---|
| Use $w\ge0$ separately for each matching | $m=5,h=0,\ell=4,y=0,z=1$ gives $w=-1$ | Group matchings by swapping an endpoint in one labeled edge |
| Infer a result for all backgrounds by the same argument | With three starting rows, initial index 3 also contributes, so (4) alone no longer compares the sums | Retain two arbitrary starting rows and arbitrary repeated copies of $B$ |

The first row is realizable with $B^+=\{1,2,3,4,5\}$, $A^+=\{1,2,3,4,6\}$ and $C^+=D^+=\{1,3,6,7,8\}$ by choosing edges $12$ and $34$. Color 5 is negative on both rows, so the resulting pairs of edges are $(15,34)$ and $(12,35)$.

Run `python3 switch_check.py > /tmp/switch_check.new.json` from this directory and compare with `switch_check.json`. The exact arithmetic checks are deterministic, with no random seed. The checks illustrate the proof and do not establish the unrestricted conjecture.
