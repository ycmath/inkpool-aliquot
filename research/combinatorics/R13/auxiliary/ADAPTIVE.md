# Choosing signed five-products from their moments

Let $X$ be a law on $n=9,10$ signs, uniform on each four coordinates. Write $\chi_A=\prod_{i\in A}X_i$, $v_A=E\chi_A$, $V_5=\sum_{|A|=5}v_A^2$. A signed family is compatible when some four-wise uniform law fixes all its signs. The chosen signs below are $\operatorname{sgn}v_A$ and the data used are exact moments.

**Theorem.** All five-products with $|v_A|>2/3$ are compatible. The cutoff is sharp, including the strict inequality. If the family with $|v_A|\ge13/20$ is incompatible, then
$$
V_5\le
\begin{cases}
3189/1600 & n=9,\\
3189/800 & n=10.
\end{cases}
$$
Thus on a candidate reaching $2$ or $4$, respectively, selection can include every five-product of magnitude at least $13/20$. This second cutoff is sufficient. Its optimality remains open. The theorem does not guarantee a nonempty selection, or monotonicity of $V_5$ after repair.

## Why exactly three rules are responsible

Compatibility holds precisely when the binary span has no nonzero word of weight at most four, and the requested signs respect all binary dependencies. Indeed, the latter gives a nonempty affine solution set and the uniform law on it has zero moments outside the span by character cancellation. Necessity follows by multiplying the fixed products.

For any chosen family at magnitude $\ge13/20$, each sign fails with probability at most $a=7/40$. A nonempty low-weight product fails either sign with probability $1/2$. This precludes a low-weight sum of two chosen masks, since $2a<1/2$.

If there is no low-weight sum of three chosen masks either, the rank is at most three. To see this, lift each mask by appending its parity bit, making the four hypothetical independent generators even and of weight six. Every nonempty proper subset sum has even weight at least six. In each of the four three-generator subspaces the sum of the seven nonzero weights is divisible by four, since each used coordinate contributes four. The excess over $7\cdot6$ is therefore at least two in each. No nonzero sum occurs in more than three such subspaces, so the total excess among all fourteen proper sums is at least $8/3$. The full sum has weight at least two, giving total greater than $88$. Yet each used coordinate contributes eight in rank four, at most $8(n+1)\le88$. This is impossible. With rank at most three every span element is a sum of at most three generators. Also every extra sign agrees with its basis expression because $4a<1$ and the corresponding at most four rules pass simultaneously with positive probability.

Consequently every incompatible family in this range contains three masks whose XOR is a nonzero low mask. Their pairwise overlaps are at most two. The XOR weight is $15-2\sum_{i<j}|A_i\cap A_j|+4|A_1\cap A_2\cap A_3|$, so all three overlaps equal two, the triple intersection is empty, the union has nine coordinates, and the XOR has weight three. Each mask has a private coordinate. By sign changes there, take all target signs to be positive. With failure rates strictly below $1/6$ the union bound contradicts the unbiased XOR, proving the universal cutoff.

## Concentration around a forbidden triangle

Index private signs by $x_1,x_2,x_3$ and the pair of coordinates outside rule $i$ but shared by the other two rules by $(r_i,r_it_i)$. The three products are $U_i=x_i t_jt_k$ with $\{i,j,k\}=\{1,2,3\}$. The first nine signs are in bijection with $(h,t,r)$, where the three-bit mask $h$ lists failed rules. Use
$$
G=(0,1,2,4),\quad B=(3,5,6,7),\quad
p_h(t,r)=64\,\Pr(h,t,r),\quad d_h=E_0 p_h.
$$
Here $E_0$ averages uniformly over all 64 hidden sign vectors $(t,r)$. Write $\beta_2=d_3+d_5+d_6$, $\beta_3=d_7$, $\beta=\beta_2+\beta_3$. The XOR is unbiased, so odd and even syndromes each have mass $1/2$. Thus
$$
d_0=1/2-\beta_2,\qquad
\sum_i E U_i=2-4\beta,\qquad
\beta\le (2-3\cdot13/20)/4=1/80 .
$$
Below $d_{e_i}$ denotes a singleton mass, where $e_i=2^{i-1}$. Its bound is $d_{e_i}\le a-\delta_i$, with $\delta_i=\beta-d_{7\oplus e_i}$ the mass of bad syndromes containing $i$. Since $0\le\delta_i\le\beta$ and $\sum\delta_i\ge2\beta$,
$$
\sum_i d_{e_i}^2\le3a^2-4a\beta+2\beta^2.
$$
Indeed $(a-\delta_i)^2\le a^2-(2a-\beta)\delta_i$.

The common target for both sizes is the collision expression $L=\sum_h E_0p_h^2$. For nine signs, the squared density against the uniform law has mean $8L$. Its odd Fourier energy is at most half this, by nonnegativity of the inner product with its simultaneous reversal. Adding one sign at most doubles the second moment of the density since $u^2+v^2\le(u+v)^2$ for the two nonnegative masses above each word. Hence
$$
V_5\le4L\quad(n=9),\qquad V_5\le8L\quad(n=10).
$$

## A finite calculation splits the good slices into pair transfers and an error

Take the Walsh transform in $(t,r)$ with coefficients $E_0[p_h(t,r)t^br^c]$ indexed by $\ell=b+8c$. Masks are three-bit and superscripts indicate products over the mask. For $\ell\ne0$, the product $U^I t^br^c$ has degree
$$
D(I,b,c)=|I|+|c|+2|(b\oplus I\oplus (7\cdot(|I|\bmod 2)))\setminus c|
$$
in the original signs. This follows by substituting $U_i=x_i t_jt_k$ and using the coordinates $(r_i,r_it_i)$. Keep rows $I$ with $D\le4$ in $W_{I,h}=(-1)^{|I\cap h|}$. Its $G,B$ columns give $Z,J$ and four-wise uniformity gives $Z\widehat p_G+J\widehat p_B=0$.

Let $P$ be projection onto $\ker Z$ and $T_\ell=(Z^\top Z+P)^{-1}Z^\top J$. Then
$$
\widehat p_G=P\widehat p_G-T_\ell\widehat p_B
$$
orthogonally. The following finite identities are checked using rational arithmetic in adaptive.py by inverting 63 matrices of size four.

* In 48 modes $P=0$. Each pair $i,j$ has five other modes, one with $c=0,b=\{i,j\}$ and four with $c=\{i,j\},b\subseteq c$. For them $\ker Z$ is spanned by the difference of the two singleton coordinate vectors.
* For each bad column $h$ in order $3,5,6,7$, the sums $\sum_{\ell\ne0}\|T_\ell[:,h]\|^2$ are $1459/9,1459/9,1459/9,191$.
* For every singleton row $e_i$ the kernel $\sum_{\ell\ne0,\ |c|\text{ even}} t^br^c T_\ell[e_i,h]$ has minimum $-6,-6,-6,-7$ respectively, over the 64 hidden vectors.

The projected terms thus give singleton transfers $\sum_{j\ne i}F_{ij}$ with
$$
F_{ij}=\alpha_{ij}t_it_j+r_ir_j B_{ij}(t_i,t_j),\qquad F_{ji}=-F_{ij}.
$$
Write $A=\sum_{i<j} E_0 F_{ij}^2$. Their squared norm is $2A$ by disjoint modes. For the error use $|\widehat p_h(\ell)|\le d_h$ and the triangle inequality on the stacked columns to bound its squared norm by $191\beta^2$. Bad slices themselves contribute at most $64\beta^2$ by Parseval. We have obtained
$$
L\le 1/4+\sum_i d_{e_i}^2+2A+255\beta^2 .
$$
For positivity, average $p_{e_i}(t,r)$ at $r,-r$. This preserves every transfer and retains only even $|c|$ in the error. The latter is the negative of the displayed kernel convolved against the nonnegative bad slices with normalized averaging. Hence
$$
D_i+\sum_{j\ne i}F_{ij}\ge0,\qquad
D_i=d_{e_i}+6\beta_2+7\beta_3\le a+6\beta.
$$
The last step uses $\delta_i\ge\beta_3$.

## A matching inequality closes the estimate

For fixed $t_i=s$ define
$$
u_{ij}(s)=\max_{z=\pm1}\bigl(|B_{ij}(s,z)|-\alpha_{ij}sz\bigr)\ge0 .
$$
Holding $r_i$ fixed, each neighbor's $r_j,t_j$ can be chosen separately, giving $\sum_j u_{ij}(s)\le D_i$. Moreover
$$
B_{ij}(s,z)^2\le (u_{ij}(s)+\alpha_{ij}sz)(u_{ji}(z)-\alpha_{ij}sz).
$$
Averaging independently in $s,z$ cancels the terms linear in $\alpha_{ij}$, and $-\alpha_{ij}^2$ cancels its contribution to $E_0 F_{ij}^2$. Thus $E_0 F_{ij}^2\le\overline u_{ij}\overline u_{ji}$. Let each vertex point independently toward $j$ with probability $\overline u_{ij}/D_i$ and abstain with remaining probability, always abstaining for zero budget. Mutual choices form a matching. Its expected total edge weight with weights $D_iD_j$ is at least $A$. On a triangle at most one edge occurs, giving $A\le\max_{i<j}D_iD_j$. This argument works on any simple graph with the same pairwise form, with the maximum weight matching on the right.

Therefore
$$
L\le 1/4+3a^2-4a\beta+257\beta^2+2(a+6\beta)^2
\le 3189/6400
$$
by monotonicity on $[0,1/80]$. The theorem follows.

## What happens at the sharp cutoff

For any such triple with $\sum_i EU_i=2$, one has $\beta=0$ and $\sum_i d_{e_i}=1/2$. Writing $m=\min d_{e_i}$, the matching bound gives
$$
L\le 1/4+(1/2-m)^2+m^2.
$$
Thus when the three moments all equal $2/3$, $V_5\le14/9$ for nine and $\le28/9$ for ten. The nine-sign bound is attained. In the coordinates above take
$$
(p_0,p_1,p_2,p_4)=\tfrac16(3,1+r_1r_2,1-r_1r_2,1),
\qquad p_B=0.
$$
This is nonnegative. The constant mode kills the required degree-three XOR and the only nonconstant mode is the allowed edge transfer $r_1r_2$ for the first two rules. All three moments are $2/3$, so the family is incompatible at equality. The checker evaluates every low moment and $V_5$ directly. With a tenth sign $Y=r_3$ on $h=0$ and $Y=-r_3$ elsewhere it checks four-wise uniformity and $V_5=3$. The interval $[3,28/9]$ for the ten-sign endpoint remains unresolved here.

## Audit and rejected steps

Run python3 adaptive.py, compare stdout to adaptive.json. Only Python 3.10+ standard library and exact fractions are used. There is no random seed. The finite checks certify the matrix identities and witnesses. The analytical arguments remain subject to human review.

| Attempt | Failure | Consequence |
|---|---|---|
| Admit every rule of magnitude at least $2/3$ unconditionally | The exact triangle witness violates compatibility | Retain its entire extremal face and measure the mass outside it |
| Budget each pair transfer independently | Three separate maxima can consume the same singleton twice | Mutual choices produce a matching |
| Prove the robust estimate by accounting for every degree-five mode individually | Residual cross terms obscure the common estimate for nine and ten | Bound both through the collision expression on nine signs |
| Claim sharpness for ten from the nine-sign witness | Explicit extension gives $3$, short of $28/9$ | Leave equality in the simultaneous reversal bound open |
