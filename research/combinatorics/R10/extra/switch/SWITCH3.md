# Switching between three levels of imbalance

R10 · Finite combinatorics supplement · Author review draft

## Statement

Each of the labeled rows on $2m$ colors has $m$ signs of each kind. A matching uses two colors of opposite signs per row, without reusing any color. For a list $I$ of $s\le m$ rows let $F_I$ count the matchings and $f_I=F_I/(m)_s^2$, where $(m)_s$ is a falling factorial. Write $\delta_{ij}$ for the number of colors positive in row $i$ and negative in row $j$. At fixed $m$ put

$$
 H_I=\sum_{i<j}\frac{2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
            +(m-s+1)(f_I-1),\qquad
 G(I)=H_I-\sum_{|T|=3,\ T\subseteq I}H_T .
$$

Let $\Delta_A$ adjoin one labeled copy of cut $A$ and subtract the old value. Row types can coincide and can be reversed. We prove, for arbitrary balanced $A,B,C,D,E$ and nonnegative $h$ with $h+6\le m$,

$$
                  \boxed{\Delta_A\Delta_B^2 G(B^h CDE)\ge0.} \tag{1}
$$

The arithmetic part checks finitely many inequalities on the smaller cases and nonnegative polynomial coefficients for an infinite range. No assumed sign of the five-row interaction enters (1).

For $p,q\ge1$, $p+q+3\le m$, (1) implies

$$
\begin{aligned}
 G(A^pB^q CDE)\ge{}& pG(ACDE)+qG(BCDE)\\
 &+pq\big(G(ABCDE)-G(ACDE)-G(BCDE)\big). \tag{2}
\end{aligned}
$$

If the four-row inequality and $K_5\ge0$ are available, the parenthesis is at least $G(ABCD)+G(ABCE)+G(ABDE)$, by subset inversion. These inputs therefore give the original inequality for lists that become a union of at most two types after removing at most three rows. The inequality for at most four rows or fewer than five total is handled directly by the four-row result. For lists of size at least five with fewer than three additional rows, place copies of the two types among $C,D,E$ as needed, retaining $p,q\ge1$ and allowing $A=B$.

## Curvature after a fixed matching

In an initial matching on $s$ rows let $b=m-s$, and let $j$ be the absolute difference between the number of used $B$ positives and $s$. The two remaining side sizes of $B$ are $b+j,b-j$. The contribution on appending $h$ copies of $B$ to $(b-h+1)f$ after removing a factor $(m)_s^{-2}$ is

$$
 R_j(b,h)=(b-h+1)\frac{(b+j)_h(b-j)_h}{(b)_h^2}.
$$

The pair and triple corrections in $G$ are affine in $h$. Indeed $H_{iB^k}=0$ for a single initial row $i$. Its $j$ is zero or one and $\mathbb E j^2=2\delta_{iB}(m-\delta_{iB})/m^2$, while $R_j(b,k)=b+1-k(1+j^2/b)$ for $j=0,1$. Thus each triple containing two new copies contributes zero. A direct subtraction for $h+2\le b$ gives

$$
 L_j(b,h)=\Delta_h^2 R_j(b,h)
  =\frac{(b+j)_h(b-j)_h}{(b)_h^2}
     \frac{j^2(j^2-1)}{(b-h)^2(b-h-1)}.                     \tag{3}
$$

The formula holds even at the vanishing factors by direct substitution. In particular $\Delta_B^2G\ge0$ on any background. Applying this convexity first to $A$, then using (1) on $\Delta_A G(B^h CDE)$ and (3) on $G(B^h CDE)$ proves (2), since $G(CDE)=0$.

## The raw weights

Set $M=m-5\ge1$, $b=M+1$ and $t=M-1-h$. Thus $0\le t\le M-1$. Divide (1) by the positive $L_2(b,h)/(m)_4^2$. For $j=0,1,2,3$ a matching of $CDE$ contributes the sum of $L_{j'}(b,h)/L_2(b,h)$ over its $A$ extensions of new imbalance $j'$, less $(b+1)^2 L_j(b+1,h)/L_2(b,h)$. Denote the ratios for $j'=3,4$ by $r,r_4$ and the subtractions for $j=2,3$ by $T_2,T_3$. Cancellation in (3) gives

$$
\begin{aligned}
 r&=\frac{6t(M+4)}{(M-1)(t+5)},&
 r_4&=\frac{20t(t-1)(M+4)(M+5)}{(M-1)(M-2)(t+5)(t+6)},\\
 T_2&=\frac{M(M+4)(t+2)}{t+5},&
 T_3&=T_2\,\frac{6(t+1)(M+5)}{M(t+6)} .
\end{aligned}
$$

Set $r=0$ when $M=1$, and $r_4=0$ when $M\le2$, since then the associated extensions are impossible. We always have $0\le r\le6$.

Orient $A$ so the number $d$ of disagreements on each side of $B$ satisfies $d\le m/2$. Call those colors marked. For each matching with $j>0$, call the side used more often the depleted side. Simultaneously reversing $A$ and $B$ if necessary identifies the depleted side with $B^+$. Membership among the marked colors is unchanged.

* At level zero the weight is zero.
* At level one let $u$ be the number of unused marks on the depleted side. To reach level two, take an edge inside that side. The weight is $g(u)=u(M+1-u)$.
* At level two there are two edges inside the depleted side and one crossing between sides. Of the five used colors in the depleted side let $a$ be marked. Write $c\in\{0,1\}$ for the mark indicator of the sixth used color. Put $u=d-a$, $v=d-c$. The weight is
$$
 w_2(a,c)=(M-u)(M+4-v)+uv+r\,u(M-u)-T_2.                    \tag{4}
$$
* At level three all six endpoints lie in the depleted side. With $a$ of them marked and $u=d-a$, the weight is
$$
 w_3(a)=d(m-d)+r\big((M-1-u)(m-d)+ud\big)
                         +r_4 u(M-1-u)-T_3.                 \tag{5}
$$

These expressions count $A$ edges crossing between the two sides or contained in either one. Both (4) and (5) can be negative.


## Transfer from level one to level two

For each level-two matching choose either of the two edges inside the depleted side and any unused color in the other side. Replace the endpoint on the same side of the edge's own required cut as the chosen color. The resulting level-one matching is valid. There are $2(M+4)$ choices. Conversely a resulting matching has two crossing edges. To undo the move, choose one of those edges and one of $M+1$ unused colors of the depleted side. Thus each level-one matching is used at most $2(M+1)$ times. Transfer $1/[2(M+1)]$ of its weight along each such move.

At least $\ell=\max(0,a-3)$ of the two eligible edges have two marks, and at least $q=\max(0,2-a)$ have none. An endpoint with a mark leaves $u+1$ unused marks after it is removed, and an unmarked one leaves $u$. A lower bound on the new weight is

$$
 U(a,c)=w_2(a,c)+\frac{M+4}{2(M+1)}
 \left(\ell g(u+1)+qg(u)+(2-\ell-q)\min(g(u),g(u+1))\right).       \tag{6}
$$

The label with larger use is unchanged during this transfer. The same is true for the transfers below.

## A repair inside level two

Whenever $U<0$ it has one of two forms. Either $u=0,a\ge4$ or $u=M,a\le1$. For $M\le7$ this is verified in the small certificate below, which also checks that $U\ge0$ at $M=1$. To see it for $M\ge8$, put $z=a-c$, so $-1\le z\le5$. Equation (4) becomes

$$
 w_2=(r-2)u(M-u)+(3-z)(M-u)+(z-1)u+M(M-1)(6-r)/10 .
$$

At $r=0$, writing $j=\min(u,M-u)$ gives $w_2\ge 2(j-M/2+3/2)^2+M^2/10+2M/5-9/2>2$. At $r=6$, for $1\le u\le M-1$ the minimum over $z$ is bounded below by $4j(M-j)-2M+6j\ge2M+2$. The extreme cases $u=0,M$ follow by direct substitution and affinity in $r$.

Suppose first $u=0$, $a\ge4$, $U<0$. There are at least $a-3$ edges inside the depleted side having two marks. Choose exactly $a-3$ of those edges by label order. For each edge use any of the $M$ unused unmarked colors of this side to replace the endpoint of the same required sign. The new level-two matching has $a-1$ marked endpoints and $u'=1$. Transfer the deficit $-U$ to these $(a-3)M$ neighbors in equal parts, leaving weight zero at the original matching. A receiving matching has at most $6-a$ such inverses since it has $6-a$ used unmarked colors on that side and just one unused marked color. Thus we can deduct $(6-a)(-U)/[(a-3)M]$ at every such neighbor.

For $u=M$, $a\le1$, $U<0$, interchange marked and unmarked inside this switch. The targets have $a+1$ marks and $u'=M-1$. Charge at most $(a+1)(-U)/[(2-a)M]$ at each. When a neighbor may receive both charges we subtract both. This defines a level-two lower bound $V(a,c)$ from the values $U$ by setting each negative value to zero and making these deductions at the corresponding neighbors. In particular the actual total after repair is at least the sum of $V$.

When $M\ge8$, $d\le(M+5)/2<M$ excludes $u=M$. At $u=0$ a negative $U$ has magnitude at most $(a-3)M$, so each charge is at most two. The interior bounds just proved show $V\ge0$, and $V\ge U-2$ everywhere. Nonnegativity for $1\le M\le7$ is checked exactly below.

## Transfer from level two to level three

From a level-three matching choose one of its three edges and any color in the other side. Replace the endpoint of the same required sign, reaching level two. There are $3m$ moves. A resulting level-two matching has exactly one crossing edge and at most $M$ inverses, indexed by the unused colors in the depleted side. It can therefore transfer $1/M$ of its available nonnegative weight along each move.

For a fixed incoming color of mark status $c$, let $j_c$ count which of the three edges would drop a marked endpoint. It lies between $\max(0,a-3)$ and $\min(3,a)$ by counting edges with both endpoints marked or with neither marked. Use the average $j_c$ over the $m_c$ possible incoming colors of that status, where $m_0=m-d$, $m_1=d$. A lower bound on the final level-three weight is

$$
 w_3(a)+\frac1M\sum_{c=0}^1 m_c
             \big(j_c V(a-1,c)+(3-j_c)V(a,c)\big).              \tag{7}
$$

A zero multiplier suppresses any undefined argument. The expression is affine in $j_0,j_1$, so only their interval endpoints need to be tested. We prove (7) nonnegative apart from one instance where the transfer from level one used too little of the available weight.

## Small cases and the failed coarse bound

For $1\le M\le7$ the function small_cases in switch3.py exhausts $t,d$ in their stated ranges. For level two it uses $0\le a\le5$, $0\le d-a\le M$ and $0\le c\le\min(1,d)$. For level three it uses $0\le a\le6$ and $0\le d-a\le M-1$. The 1,066 level-two states include 17 negative values before repair. All pass after repair. There are 1,687 level-three endpoint tests. All give at least six except $(M,t,d,a,j_0,j_1)=(1,0,3,3,0,3)$ which gives $-3$.

Here $m=6$, $d=3$. At level three the raw weight is $-3$ and every raw level-two weight is $\mathbf1_{u\ne c}$. Each level-two child has at most one inverse and no repair is needed. Keep the actual transfer from level one in this case. If some initial level-three edge has two endpoints of the same mark status, three choices of the incoming color give a level-two weight one, already enough.

Otherwise each of the three edges has one marked endpoint. For each such edge $i$ let $p_i$ be the number of colors on the other side whose insertion would remove its unmarked endpoint. Since the edge's own cut is balanced and both its signs occur on the depleted side, $1\le p_i\le5$. For an ordered pair of different edges $i,j$, switch the first edge to level two then the second to level one. The resulting level-one weight is one precisely when opposite mark statuses were removed. There are at least
$$
                 p_i(6-p_j)+(6-p_i)p_j-6\ \ge4
$$
such paths, since at most six choices reuse the same incoming color. Over six ordered pairs this gives at least 24 paths. Each contributes $1/4$ by the level-one transfer and the unique inverse at level two. This covers the deficit even without using any raw level-two credit. Thus the coarse failure causes no exception to (1).


## A polynomial certificate for every $M\ge8$

In (7) use $V\ge U-2$. In (6), $g(u+1)-g(u)=M-2u\ge2a-5$ since $d\le(M+5)/2$. Thus a polynomial lower bound, apart from a common denominator, is obtained by replacing $V(p,c)$ for a level-two child by
$$
 W(p,c)=w_2(p,c)-2+
 \frac{M+4}{2(M+1)}
 \big(2g(y)+\ell(M-2y)-(2-\ell-q)\max(5-2p,0)\big),
$$
where $y=d-p$, $\ell=\max(0,p-3)$, $q=\max(0,2-p)$. A negative value of $W$ is allowed here, since the actual allocation was from nonnegative $V$.

Fix $a\in\{0,\ldots,6\}$ for the level-three parent and either endpoint of each interval for $j_0,j_1$. This gives 22 choices in total. Replace $d$ by $a+u$. Multiply (7) with $V$ replaced by $W$ by the positive quantity
$$
            2M(M+1)(M-1)(M-2)(t+5)(t+6).
$$
The function polynomial in switch3.py returns this polynomial $P(M,t,u)$. The degree in $u$ is at most three and that in $t$ is at most two. We prove nonnegativity on the full rectangle $0\le u\le (M+5-2a)/2$, $0\le t\le M-1$ via
$$
 R(M,V_1,V_2)=48(1+V_1)^3(1+V_2)^2
 P\left(M,\frac{(M-1)V_2}{1+V_2},\frac{(M+5-2a)V_1}{2(1+V_1)}\right).
$$
Here $V_1,V_2\ge0$, and closed endpoints follow by continuity for $P$. After substitution the degree in $M$ is at most eight. Indeed the unnormalized numerator of each $w_2$ or $w_3$ after multiplication by $(M-1)(M-2)(t+5)(t+6)$ has total degree at most six. The $g$ terms have degree two, and the remaining denominator clearance adds at most two degrees in either part of (7).

The function transformed evaluates all twelve coefficients in $V_1,V_2$. It uses cubic interpolation at $u=0,1,2,3$ and quadratic interpolation at $t=0,1,M-1$. For example, for a quadratic $Q$ the middle coefficient after substitution for $t$ and multiplication by $(1+V_2)^2$ is
$$
 2Q(0)+\big((M-1)^2(Q(1)-Q(0))-(Q(M-1)-Q(0))\big)/(M-2).
$$
Each coefficient $c(M)$ has the exact expansion
$$
                 c(M)=\sum_{j=0}^8 \binom{M-8}{j}\Delta^j c(8).
$$
All $22\cdot12\cdot9=2{,}376$ forward differences are nonnegative by the integer certificate large_cases in switch3.py. The extra ninth differences are zero as a consistency check. Thus (7) is nonnegative throughout the remaining range. Summing over matchings and using the transfer bounds proves (1).

## Equality and reproduction

Assume the four-row inequality with its equality classification and $K_5\ge0$. A nonexceptional five-row seed has at least one nonexceptional four-set. In that case the lower bound after (2) is strictly positive. A seed which is exceptional can cease to be so under repetition only by repeating its sole minority type at distance at least two. For two types with both multiplicities at least two, convexity (3) and vanishing with one minority row imply strict positivity from the four-row case by separately increasing each multiplicity. The two exceptional families still have zero gap as follows from the direct count for one minority row and from (3) with $j\le1$ for two types at distance one.

All computations are deterministic with exact fractions or integers. The ratio checks are supplemental consistency tests. The small state verification and forward difference signs are used in the proof.

~~~bash
out=$(mktemp -d)
python3 switch3.py > "$out/switch3.json"
cmp switch3.json "$out/switch3.json"
~~~

