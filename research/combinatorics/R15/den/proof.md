# First open denominator, N = 192

For four-wise uniform signs let $V_j$ be the sum over $j$-subsets of squared product means. At common denominator $192$ the following statements hold.

* With nine signs, vanishing of both seventh and eighth levels forces $V_5\le77/36<9/4$.
* With ten signs, vanishing of both seventh and eighth levels is impossible.
* On ten signs without a vanishing hypothesis, $V_5\le176/36$. This is a denominator-specific bound. Attaining or improving on $4$ precludes all triple entries.

These statements are partial. No assertion here settles the unrestricted optima.

## Coordinates and neighbors

Lift to $m=n+1$ signs $Y=(U,UX)$ using a fair independent sign $U$. Fold antipodal words together, with the originally adjoined index denoted by $r$. The multiplicity $p$ is the integer count at a folded point. Write $\pi=\prod_iY_i$. Each even lifted character of size $j$ becomes either an original size-$j$ character or a size-$(j-1)$ character according to whether $r$ is absent or present. All nonconstant lifted characters of degree at most five have zero mean. For any original set $S$, its sum over the 192 entries is divisible by 32. This follows by expanding signs as $1-2b_i$. The low-order terms are multiples of 192, the terms of order five or more are multiples of 32. Hence each even lifted coefficient is a multiple of $1/6$.

Write $D=2^n p/192=1+F_6+F_8+F_{10}$ for the density with $F_j$ its level-$j$ Fourier component. For the neighbor sum operator $A$, the multiplier of level $j$ is $m-2j$. Therefore, writing $H=6F_8+12F_{10}$,
$$
 m=10:\quad (A+2I)p=(18-H)/4,\qquad
 m=11:\quad (A+I)p=(18-H)/8.
$$
Both left sides are nonnegative integers at every folded point.

## Nine signs with $F_8=0$

Flip a coordinate if necessary to put $F_{10}=c\pi/6$ with $c\ge0$ integral. Then $(A+2I)p=(9-c\pi)/2$ so $c$ is 1, 3 or 5. On the two parity halves the total counts are $96\pm16c$ and $p\le\lfloor(9\mp c)/4\rfloor$. At $c=3,5$ this gives $T=\sum p^2\le288$. On the original nine signs the odd-level identity is
$$
 V_5+V_7+V_9=(T-\sum_x p(x)p(-x))/144.
$$
This suffices when $c\ge3$.

At $c=1$ all $p\le2$. The coefficient of $\pi$ in $D^2$ is $1/3$, because all terms except the two products of the constant with level ten would require complementary nonzero levels. Equivalently $\sum\pi p^2=24$. If $R_+,R_-$ count singles on each parity half, then $R_+-R_-=40$ and $R_++R_-=384-T$.

The binary function $f=p\bmod2$ has multilinear degree at most four on nine binary coordinates. Indeed the coefficient indexed by $S$ equals the sum of $p$ over the subcube fixing the $9-|S|$ outside coordinates to zero, reduced modulo two. This is even whenever $|S|\ge5$. A nonzero binary polynomial of degree at most $d$ in $l$ bits has weight at least $2^{l-d}$: splitting along a variable appearing in a highest-degree monomial, the difference has degree $d-1$, and the sum of the two weights is at least the weight of the difference. The constant case starts the induction.

If $R_->0$, restriction to the eight-dimensional odd affine hyperplane gives $R_-\ge16$ and $T\le312$. Otherwise $f$ is supported on the even half and its restriction there has degree at most three. This follows by taking parity as one independent coordinate and factoring out the affine indicator of the even half. Its weight would be 40. Every directional binary difference is quadratic, of weight at most 80. Quadratic Boolean functions on eight bits have weight either 128 or $128\pm 2^{7-j}$ for some integer $0\le j\le4$. To see this, square the signed sum and group ordered pairs by their difference $h$. The inner sum vanishes unless $h$ is in the radical of the polar form. On the radical the residual sign is a character, so the squared sum is zero or $256$ times the radical size. As the signed sum is an integer, the nonzero square forces the radical dimension to be even. Thus every such difference has weight at most 64. But summing the weights over directions counts $2\cdot40\cdot216>255\cdot64$ ordered mismatches. This excludes $R_-=0$. Consequently $V_5\le(312-4)/144=77/36$.

## Ten signs with $F_8=0$

Write $6F_{10}=\pi\sum c_iY_i$. The integer $(9-\pi\sum c_iY_i)/4$ is nonnegative everywhere. Comparing a point with its one-coordinate flip modulo 4 forces all $c_i$ odd. The product of their signs must be negative, since otherwise $Y_i=\operatorname{sgn} c_i$ would give $\sum |c_i|\le9$ with eleven odd terms. With negative product we can flip just a smallest term and obtain
$$
 \sum |c_i|-2\min|c_i|\le9.
$$
This forces all magnitudes to be 1. At $Y_i=-\operatorname{sgn} c_i$, the integer $(A+I)p$ equals 5, and at all eleven neighbors it equals zero. Each zero forces both its center and every neighbor to have zero count. The union includes the original center and every one of its neighbors, a contradiction.

## Ten signs with arbitrary eighth level

Put $6F_8=\pi\sum b_T\chi_T$ for triples $T$, and $6F_{10}=\pi\sum c_iY_i$. Put $V=\sum b_T^2$, $C=\sum c_i^2$, $V_i=\sum_{T\ni i} b_T^2$, $C'=C-c_r^2$, $s=V-V_r$. Thus $s=36V_7$ and $C'=36V_9$. Put $Q_r=\sum_xp(x)p(-x)$ on the original cube. With $Z=\sum_x p(x)Ap(x)$ on the folded cube, the neighbor and odd-level identities give
$$
 36 V_5=216-2V-4C-s-C'-(Z+Q_r)/2 .
$$
For each deleted lifted coordinate $i$ consider the remaining ten-coordinate marginal. It is a lift of a nine-sign law with denominator 192, using any surviving index as reference. Its analogue of $H$ is $H_i=\pi(\sum_{T\ni i} b_T\chi_T+2c_iY_i)$, where the formula on the right uses the original eleven signs. The nine-sign neighbor congruence gives $H_i\equiv2\pmod4$. Taking its square under the uniform measure gives $V_i+4c_i^2\ge4$. Summing over $i\ne r$ yields $2V+s+4C'\ge40$ and hence $36V_5\le176$.

For the triple exclusion assume $V_5\ge4$ and $p(x)\ge3$. Set $W=6F_8(x)$, $L=6F_{10}(x)$ and $h=W+2L$. Then $h\le-6$. The multiplier formula gives
$$
 (I+A)^2p(x)=27+h/2+L\ge12p(x)\ge36.
$$
It follows that $L\ge12$, $W\le-30$. Therefore $C\ge L^2/11\ge144/11$ and $V\ge|W|\ge30$ by integrality, contradicting $2V+4C\le72$.
