# Parallel faces and the inertia of the exterior matching matrix

## The quadratic family

Use $t\ge2$ rows $T$ and $r\ge1$ further rows $R$, with $s=t+r$. Each color has a sign word $(a,y)$ on these rows. A database $N$ is a histogram on those words, with all color copies distinguished. A matching fills one positive and one negative slot of each row using distinct colors. Its count is $F(N)$. The exterior histogram is $P(y)=\sum_a N(a,y)$, with total $n$. Write $[y]$ for a unit histogram. We vary several parallel faces at once,

$$
 N_\alpha(a,y)=N(a,y)+\alpha_y\prod_{i\in T}a_i.
$$

An integer move is feasible in both directions when $N(a,y)\ge|\alpha_y|$ for all $a,y$. It preserves every margin that omits any row in $T$, hence all margins through size $t-1$. If $\sum_y\alpha_y=0$ it also preserves all size-$t$ margins. More generally the first changed moment lies at order $t+k$ where $k$ is the lowest weight of a nonzero Walsh coefficient of $\alpha$.

The central result here concerns the matrix indexed by exterior words,

$$
 K_{yz}=F_R\big(P-t[y]-t[z]\big).
$$

We use the polynomial continuation below when a multiplicity would be negative. For feasible directions every entry used is an ordinary nonnegative matching count, since $2^t\ge2t$. The entire family $F(N_\alpha)$ is quadratic or lower in $\alpha$. Its centered difference is

$$
 \boxed{F(N_\alpha)-2F(N)+F(N_{-\alpha})
       =(-2)^t((t-1)!)^2\alpha^{\mathsf T} K\alpha.} \tag{1}
$$

Thus every collection of moves with the same sign contributes to curvature of the same weak sign as one face. The sign for mixed moves requires additional work.

**Complementation theorem.** Suppose each exterior row is balanced and
$$
                  n\ge\min\{10r(t+r),2^{t+r}\}.                 \tag{2}
$$
Then $K$ is positive definite on the subspace $\alpha_y=\alpha_{-y}$ and negative definite on $\alpha_y=-\alpha_{-y}$. The inertia of $K$ is $(2^{r-1},2^{r-1},0)$. No invariance of $P$ under reversal is assumed. The two subspaces need not be invariant under $K$. Their restricted quadratic forms have the stated signs.

The polynomial threshold $10r(t+r)$ has a direct analytic proof. The exponential threshold, which includes every histogram containing all words, uses the same analytic proof and a finite certificate in the remaining small dimensions. Both thresholds are sufficient.

**Consequence.** In even dimension $t$, any two complete parallel faces whose outside words are opposite permit a strict descent by taking opposite exchanges. This preserves all margins through size $t$. In odd dimension $t$, two equal exchanges on these faces give strict descent, preserving all margins through size $t-1$. Any nonzero feasible integer combination of the same complement parity works. For example, opposite *coefficients between pairs* of equal exchanges also preserve size-$t$ and size-$(t+1)$ margins, since the constant and all linear Walsh coefficients then vanish. In particular three varying rows and two complementary pairs of exterior words suffice to preserve four orders. The outside words may differ arbitrarily between pairs.

## Proof of the quadratic identity

Use commuting slot variables with every variable squared equal to zero. Write $X_A=\prod_{i\in A} x_{i,+}x_{i,-}$, $D_T=\prod_{i\in T}(x_{i,+}-x_{i,-})$, and $h_y=1+\sum_{i\in R}x_{i,y_i}$. The polynomial for the exterior matching is $L(P)=\prod_y h_y^{P(y)}$. Its coefficient of $X_R$ gives $F_R(P)$, with generalized binomial powers supplying the polynomial continuation. On all rows the corresponding polynomial is the product of $(h_y+\sum_{i\in T}x_{i,a_i})^{N(a,y)}$.

Its logarithm is affine in the multiplicities. The derivative in the $y$-face direction is $(-1)^{t-1}(t-1)!\,D_T h_y^{-t}$, by summing the logarithm against $\prod_i a_i$. The only surviving term uses one variable from each of the $t$ rows. In exponentiating the change, all powers beyond two vanish since $D_T^3=0$. The square $D_T^2=(-2)^t X_T$ leaves only the exterior slots to fill. Reading the corresponding coefficient gives (1).

## Walsh normalization

For $S\subseteq R$ let $\chi_S(y)=\prod_{i\in S} y_i$, $p_i=(x_{i,+}+x_{i,-})/2$, $d_i=(x_{i,+}-x_{i,-})/2$, and use set subscripts for products. Then $p_i d_i=0$ and $p_i^2=-d_i^2=X_{\{i\}}/2$. Let $a^{\overline j}=a(a+1)\cdots(a+j-1)$. On writing $h=|S|$ one has

$$
 2^{-r}\sum_y \chi_S(y) h_y^{-t}
   =(-1)^h t^{\overline h}d_S
      \sum_{A\subseteq R\setminus S}(-1)^{|A|}(t+h)^{\overline{|A|}}p_A.
$$

Indeed each single signed slot can occur at most once in a power of the slot sum for $y$. The sum on the right uses each $p_i$ at most once, which matters since its square is nonzero.

Write $m=n/2$. Delete the nonzero scalar $(-1)^h t^{\overline h}$ on the right and multiply what remains by $(\sqrt2\,m)^h$, naming the result $B_S$. Thus

$$
 M_{S,U}=m^{-2r}[X_R]\,L(P)\,B_S B_U
$$

is obtained from $K$ by a real congruence. Reversal-even and reversal-odd amplitudes correspond to the two parity classes of $|S|$. We show that within either parity class $(-1)^{|S|}M$ is strictly diagonally dominant with positive diagonal, allowing a positive diagonal rescaling in one small case. Definiteness on the two complementary subspaces then gives the stated inertia.

## Off-diagonal estimate

Write $u=|U|$, $i=|S\cap U|$, $q=h+u-2i$, $b=2(r-h-u+i)$ and $\ell=2t+h+u$. Within a parity class, off-diagonal entries have even $q\ge2$. The common rows are filled at magnitude one by the normalization. The $q$ singly occurring $d$ factors leave a signed draw each, scaled by $\sqrt2$, with weight $\pm1/n$ on every color and total zero. Indeed multiplication by $p$ at the same row would give zero. There are $b$ other slots. Unless filled by a $p$ factor these give ordinary draws with weights $1/m$ on a half and zero elsewhere.

Bound the absolute sum over distinct colors for $q$ signed draws and $b$ further draws (allowing arbitrary weights of absolute sum at most one) by $C(q,b)$. Valid bounds are

$$
 C(0,b)=1,\quad C(1,b)=b/n,\quad
 C(q,b)=\frac{(q-1)C(q-2,b+1)+b\,C(q-1,b)}n\quad(q\ge2).
$$

To see this, condition on all assignments except one signed draw. Its sum on the remaining colors is minus the sum over the already used colors. In each term it merges with another draw. The product of their weights has absolute sum at most $1/n$. After factoring this out, the merged weight becomes an ordinary draw. This argument works even if the ordinary weights have signs.

Each slot filled by a $p$ contributes $1/n$ relative to the normalization. The positive coefficient for any $j$ specified slots in the product of the two sums defining $B$ is bounded by $\ell^{\overline j}$. Ignoring the restriction on repeated row indices allows all allocations of the $j$ slots between the factors and gives exactly that upper bound by the rising factorial convolution. Consequently

$$
 |M_{S,U}|\le 2^{q/2}\sum_{j=0}^{b}
          \binom bj \ell^{\overline j} n^{-j} C(q,b-j).             \tag{3}
$$

## Analytic estimate

Put $z=4rs/n$ and $v=r^2/n$. The sum of the coefficients before $C$ in (3), excluding $2^{q/2}$, is at most $e^z$ since $b\le2r$ and $\ell+b\le2s$. For $q+b\le2r$, the coefficients $A_q$ of

$$
 \exp(2rx/n+x^2/(2n))=\sum_{q\ge0} A_q x^q/q!
$$

dominate $C(q,b)$ by induction. Differentiation gives $A_q=(2r/n)A_{q-1}+(q-1)A_{q-2}/n$. There are $\binom rq$ sets differing in $q$ positions. Hence the off-diagonal sum in one parity class is at most

$$
  e^z\sum_{\substack{q\ge2\\q\ {\rm even}}}
         (\sqrt2\,r)^q A_q/q!
   =e^z\big(e^v\cosh(2\sqrt2\,v)-1\big).
$$

For $S=U$ the sign of the product of $d$ factors is $(-1)^h$. In the term using no $p$ factors there remain $k=r-h$ pairs of opposite slots. After $2j$ colors have been used, the two remaining halves have product at least $m(m-2j)$. Thus the normalized contribution is at least $\prod_{j=0}^{k-1}(1-4j/n)\ge1-2v$. Terms using an odd number of $p$ factors are subtracted, and their total is bounded by $\sinh z$ using the same coefficient estimate. Even terms are nonnegative. Therefore the signed diagonal is at least $1-2v-\sinh z$.

For $n\ge10rs$ one has $v\le1/10$ and $z\le2/5$. Using the power series bounds $\cosh x\le e^{x^2/2}$, $e^x\le(1-x)^{-1}$ for $0\le x<1$ and $\sinh z\le z/(1-z^2/6)$ gives

$$
 2v+\sinh z+e^z(e^v\cosh(2\sqrt2\,v)-1)
 \le\frac15+\frac{30}{73}+\frac{35}{129}<1 .
$$

This proves strict diagonal dominance and the analytic assertion.

## Finite extension of the threshold

Only $3\le s\le9$ need consideration when $2^s\le n<10rs$. Indeed $2^{10}\ge 10\cdot10^2$ and doubling thereafter dominates the increase in $s^2$. In this range the diagonal is estimated more closely. For $k=r-h$ classify the remaining row pairs after the $p$ factors are assigned. Suppose $p$ full pairs still need colors, $a$ single slots need colors, and $c=k-p-a$ pairs have both slots filled by $p$ factors. Here the integer $p$ counts pairs and carries no subscript. There are $\binom{k}{p}\binom{k-p}{a}2^a$ choices. Put $j=2c+a$. The unsigned coefficient of those $j$ slots, after extracting the $n^{-j}$ factor, is

$$
 D=2^c\sum_{v=0}^{a}\binom av
            (t+h)^{\overline{c+v}}(t+h)^{\overline{c+a-v}} .
$$

Both factors must participate in each fully occupied pair, with two ways to order their contributions. Single slots may be allocated arbitrarily. Assign the $a$ single draws first and then the $p$ pairs. If $j$ is even, use the lower bound

$$
 U=\prod_{i=0}^{a-1}(1-2i/n)\prod_{i=0}^{p-1}(1-2(a+2i)/n).
$$

This uses at most $i$ prior exclusions in a single half and the same product bound for pairs as above. The factors are nonnegative in the checked range. For odd $j$ use the upper bound $U=\prod_{i=0}^{p-1}(1-(a+2i)/n)^2$, by balancing the remaining halves optimally. A lower bound for the signed diagonal is therefore the sum of
$\binom{k}{p}\binom{k-p}{a}2^a (-1)^j D U/n^j$ over $p,a$.

The script inertia.py subtracts the sum of (3) over all neighbors in the parity class. For fixed $h,u,i$ their multiplicity is $\binom hi\binom{r-h}{u-i}$, omitting $q=0$. In the sole case $(t,r)=(2,3)$ the row weights are $w_0=3/2$ and all others one. Multiply each off-diagonal bound by $w_u/w_h$, equivalent to a positive diagonal congruence followed by dividing row $h$ by $w_h^2$. All 4,428 lower bounds on gaps are strictly positive across the 854 triples $(t,r,n)$. The calculation is over rational numbers. The file inertia.json gives the smallest certified gap and its location for every $(t,r)$ in the computation. These are checks of inequalities covering all balanced tables, with no enumeration of color arrangements.

## Another property valid at every size

For arbitrary nonnegative histogram $X$ on the exterior rows, any two words $y,z$ and $k\ge1$ put
$$
 q_j=F_R(X+j[y]+(k-j)[z]),\qquad 0\le j\le k.
$$
Then $\sum_j\binom kj q_j u^j$ is zero or real-rooted with nonpositive roots. In particular $q_j^2\ge q_{j-1}q_{j+1}$. With $X=P-2t[y]-2t[z]$ and $k=2t$, provided $y,z$ are distinct and all the deletions exist, this implies $K_{yz}^2\ge K_{yy}K_{zz}$. The geometric-mean bound alone would not justify a claim about the sign of $K_{yy}+K_{zz}-2K_{yz}$.

**Proof.** For this argument only, use ordinary polynomial variables, with one variable $x_i$ per exterior slot. Write $d=2r$, let $a_c$ be the vector indicating the slots compatible with color $c$, and $D_a$ the corresponding directional derivative. Form

$$
 H(x,w)=\prod_{c\in X}(1+wD_{a_c})\prod_{i=1}^d x_i .
$$

It is homogeneous and nonvanishing when all variables have positive imaginary part. For the induction, at any such point fix $w$ and put $g(\tau)=f(x+\tau a_c,w)$ for the previous product $f$. The zeros of $g$ lie in the strict lower half-plane, so $g'(0)/g(0)$ has nonpositive imaginary part. It cannot be $-1/w$, which has positive imaginary part.

We record the required preservation facts. A coefficientwise limit of polynomials with the nonvanishing property has that property or vanishes identically, by restricting to a complex line from a proposed zero to a nonzero point and using continuity of univariate roots on a small disk. This also allows specialization at real constants by limits from above. Differentiation preserves the property or gives zero. Indeed, in the homogeneous polynomials here with nonnegative coefficients, a strictly positive directional derivative uses a univariate restriction of full degree whose roots all lie in the lower half-plane, so the logarithmic derivative cannot be zero. Pass to coordinate derivatives by a limit.

Substitute $x=u a_y+v a_z$ and write $H=\sum c_{ab}u^a v^b w^{d-a-b}$. Variables set to zero are covered by specialization. The coefficients count selections of colors from $X$ for some slots, with the remaining slots provisionally assigned to types $y,z$. Distinct assignments to the new labeled colors give $q_j=\sum c_{ab}(j)_a(k-j)_b$, with falling factorials. For integers $M\ge k$ take

$$
 [w^{d+M-k}] H(u a_y+v a_z,w)\left(w+\frac{u+v}{M}\right)^M .
$$

This is nonvanishing on the product of upper half-planes or zero, by differentiation and specialization. As $M$ grows its limit is
$$
 \sum_{a+b\le k} c_{ab}u^av^b\frac{(u+v)^{k-a-b}}{(k-a-b)!}
 =\sum_j\frac{q_j}{j!(k-j)!}u^jv^{k-j}.
$$
Set $v=1$. Reality of the coefficients and their nonnegativity give the root assertion. For the inequality, differentiate $j-1$ times, reverse the resulting polynomial with respect to degree $k-j+1$, and differentiate $k-j-1$ more times. The resulting quadratic is a positive constant times $q_{j-1}u^2+2q_j u+q_{j+1}$, so its discriminant is nonnegative. Vanishing endpoint terms give the inequality directly. This completes the proof.

## Exact examples and reproduction

For the uniform six-row cube, let the four varying coordinates be the first four. Taking $\alpha$ to be the sign of one exterior row gives second difference $-52{,}826{,}112$. Taking $\alpha$ to be the product of the two exterior signs instead gives $921{,}600$. Both changes preserve all margins through size four.

The independent script parallel.py counts by a used-slot array on eight explicit tables. It checks 25 centered second differences against (1), tests the two parity restrictions by exact positive pivots, and checks 686 adjacent inequalities for $q_j$. Its extra colors include nonuniform examples without reversal symmetry. The detection of real roots uses the proof above, not a numerical root finder. No random sampling is used in either script.

~~~sh
set -eu
out=$(mktemp -d)
printf '%s\n' "$out"
python3 inertia.py > "$out/inertia.json"
cmp inertia.json "$out/inertia.json"
python3 parallel.py > "$out/parallel.json"
cmp parallel.json "$out/parallel.json"
~~~
