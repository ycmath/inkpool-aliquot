# Diameter one at every order

Let $2\le s\le m$. A Johnson star consists of cuts admitting positive sides $G\cup\{z_i\}$, with $|G|=m-1$ and $z_i\in U$ for a pool of $m+1$ other colors. Let $n_v$ be the number of labels with $z_i=v$. Write $e_j$ for the elementary symmetric polynomial of degree $j$ in these multiplicities, so $e_1=s$. Put $d=m-s$.

**Theorem.** For every such star with arbitrary multiplicities,
$$
 \frac{F}{(m)_s^2}
 \ \ge\ 1-\frac{2 e_2}{m^2(d+1)}
        +\frac{e_3}{m^2(m-1)(d+1)(d+2)}.
$$
Since $S=2(m-1)e_2$, this strengthens the desired bound. Equality in the original upper bound on the deficit occurs exactly with at most two types. The improvement shown is one sixth of the cubic term in the calculation below.

## The exact expansion

A crossing edge has one positive endpoint and one negative endpoint, so there is no extra factor of two. Choose a set $T$ of $t$ labels that use their exceptional color $z_i$ at the positive endpoint. The other $s-t$ positive endpoints use distinct elements of $G$. The negative endpoints use distinct pool elements and must avoid their own exceptional colors. Apply inclusion and exclusion to these forbidden events, imposing them at a set $J$ of $j$ labels. A nonzero contribution needs disjoint $T,J$ and distinct exceptional colors on $T\cup J$. For $r=t+j$, the choice of this union has $e_r$ possibilities and the allocation to $T$ has $\binom rt$ possibilities. The remaining positive and negative injections contribute
$$
 (m-1)_{s-t}(m+1-r)_{s-j}=
 \frac{(m-1)!(m+1-r)!}{(2d)!}
 \binom{2d}{d+1-t}.
$$
This includes impossible choices by taking binomial coefficients outside the allowed range to be zero. Thus
$$
 F=\frac{(m-1)!}{(2d)!}\sum_{r=0}^s
       (m+1-r)!\, e_r\, c_r,\qquad
 c_r=[x^{d+1}](x-1)^r(1+x)^{2d}.
$$
With $B=(2d)!/[d!(d+1)!]$ the first four coefficients are $dB,B,-2B,6B/(d+2)$. In units of $(m)_s^2$, the terms through degree two add to $1-2e_2/[m^2(d+1)]$. The degree-three term is $6e_3/[m^2(m-1)(d+1)(d+2)]$ if present.

## The third coefficient controls the full tail

Coefficient extraction on the unit circle, substituting $x=\exp(2i\theta)$ and taking the real part, gives
$$
 c_r=\frac1\pi\int_0^\pi (2\cos\theta)^{2d}
 \operatorname{Re}\!\left((2i\sin\theta)^r e^{i(r-2)\theta}\right)d\theta .
$$
At $r=3$ the real part is exactly $8\sin^4\theta$. Consequently $c_3>0$ and $|c_r|\le2^{r-3}c_3$ for every $r\ge4$ since $|\sin\theta|^r\le\sin^4\theta$.

Write $w_r=(m+1-r)!\,e_r$. Each product in $e_r$ that is nonzero uses $r$ positive integer multiplicities and therefore leaves total weight at most $s-r$ for a new type. Hence $(r+1)e_{r+1}\le(s-r)e_r$ and $w_{r+1}\le w_r/(r+1)$. The absolute sum from $r=4$ onward is at most
$$
 w_3 c_3\sum_{r=4}^\infty\frac{6\cdot 2^{r-3}}{r!}
 \ \le\ w_3 c_3\frac{1/2}{1-2/5}
 =\frac56 w_3 c_3 .
$$
This proves the result, with exact equality in the original bound when $e_3=0$.

## Which cut families does this cover?

For $m\ge4$ every family of unoriented balanced cuts with exchange diameter at most one has this form. Fix a representative $A$. Orient every other distinct type toward $A$ and write it as $A-\{a_i\}+\{b_i\}$. Their oriented pair distances are at most two. A pair at distance two would also have unoriented distance at least two because $m\ge4$. Thus the ordered pairs $(a_i,b_i)$ share a coordinate pairwise. If two have different first coordinates they share a second coordinate, and all the others must share that second coordinate too. Otherwise all first coordinates agree. The common first-coordinate case gives the star directly and the common second-coordinate case gives it by complementing all sides. A repeated center label is allowed. For $m=3$, the oriented star result still holds, while the classification by unoriented diameter need not hold.

The companion script verify_star.py checks exact counts against a mask recurrence on small stars and also runs the coefficient formula in larger examples.

## Keeping all the normalized triple slack

For $r=3$ the weight-ratio estimate actually gives $w_4/w_3\le(s-3)/[4(m-2)]$ when $w_3>0$ and $s\ge4$. Include this improvement once and bound the subsequent ratios of the tail majorants by $2/(r+1)$. For $m\ge6$ the entire tail relative to $w_3c_3$ is at most
$$
 \frac{s-3}{m-2}
 \left(\frac12+\frac15+\frac{1/15}{1-2/7}\right)
 =\frac{s-3}{m-2}\frac{119}{150}
 <\frac{s-3}{m-1}.
$$
The bracket is bounded by $1/2$ when $m=4$ and by $7/10$ when $m=5$ since the series terminates. This gives the same strict inequality in these cases. Thus the surviving fraction is at least $(d+2)/(m-1)$ for $s\ge3$. Equivalently,
$$
 \frac{F}{(m)_s^2}-1+\frac{2e_2}{m^2(d+1)}
 \ \ge\ \frac{6e_3}{m^2(m-1)^2(d+1)}.
$$
The cases $s\le3$ or $e_3=0$ follow directly. The inequality is strict when $s\ge4$ and $e_3>0$. In the normalization $g_R$ of the multiplicity note a triple from three different star types contributes $6/(m-1)$, and all other triples contribute zero. Hence this last lower bound retains their entire sum.
