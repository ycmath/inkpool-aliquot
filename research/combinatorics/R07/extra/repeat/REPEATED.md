# Repeated coordinates and a signed recurrence

## 1. A capacity bound that is sharp at the top order

A table consists of distinct colors, each with a sign in every row. Write $F$ for the number of injective assignments to slots $(i,+),(i,-)$ with the indicated signs. A row may be reversed throughout, since this just exchanges its slots.

Let $r\ge1$ groups of rows have exactly $d$ rows each. On the moving part of the table, every row of group $i$ reads a common bit $w_i=\pm1$ after possible fixed row reversals. Other rows $R$ have joint word $u(e)$, depending only on $q\ge0$ additional signs $e$ and independent of $w$. The function $u$ can be arbitrary, including repeated values. Write $\chi(e)=\prod_j e_j$, $h=2^{r-1}$, and split the $2^{r+q}$ moving colors by the product $\chi(e)\prod_i w_i$ into $E,O$. The background $X$ is arbitrary, with no requirement that it repeat the moving bits. Define
$$
 \Delta^k F(X)=\sum_{a=0}^k(-1)^{k-a}\binom ka F(X+aE+(k-a)O).
$$

**Theorem.** The restriction along integer exchanges has polynomial degree at most $2d$. The top difference is
$$
\begin{aligned}
 \Delta^{2d}F(X)
 &=(-1)^{rd}((2d)!)^r ((r-1)!)^{2d}\\
 &\quad \times \sum_{e_1,\ldots,e_{2d}}\left(\prod_\ell\chi(e_\ell)\right)
 F_R\left(X_R+\sum_e (2dh-rm_e)\,u(e)\right), \tag{1}
\end{aligned}
$$
where $m_e$ counts occurrences of $e$ in the ordered tuple. All displayed multiplicities are nonnegative since $h\ge r$.

If all latent bits have multiplicity $d$ and the remaining rows have fixed word $y$ on the moving colors, take $q=0$ and $r$ equal to the number of bits. The sum is then just
$$
                   F_R\big(X_R+d(2^r-2r)y\big).
$$
If this count is positive, the degree bound is attained. In particular, doubling every moving row gives a nonzero fourth difference when there are no other rows. For odd $r$ this difference is positive even though the second difference for single rows is negative. A top difference alone does not settle the sign of a lower one.

If each moving coordinate is repeated some number of times, take $d$ equal to the smallest multiplicity and put every group of that size among the $r$ displayed groups. In contrast to a bound from total degree, a single small group limits the whole line. For ordinary duplicates or complements of all the latent bits, all margins on fewer than $r+q$ rows are preserved. For arbitrary $u$ one must check preservation separately.

### Proof

Use commuting slot variables of square zero and
$$
 L(Y)=\prod_{c\in Y}\left(1+\sum_i x_{i,a_i(c)}\right).
$$
The full coefficient counts assignments. The polynomial for the $k$th difference is $L(X)(L(E)-L(O))^k$. Swapping both slots of every row in any one group reverses the difference $L(E)-L(O)$. Every surviving monomial therefore touches every group, and a group has only $2d$ slots. This proves vanishing above $2d$. Equivalently the degree claim follows by finite differences on a feasible interval. It also holds for the formal exponential extension because $\log L(E)-\log L(O)$ touches every group for the same reason.

At power $2d$ it suffices to keep the part of $L(E)-L(O)$ of degree one in each displayed group. Write
$$
 D_i=\sum_{j\in i}(x_{j,+}-x_{j,-}),\qquad
 U_e=1+\sum_{i\in R}x_{i,u_i(e)} .
$$
For fixed $e$ the factors on the displayed groups split by ordinary parity. In the log difference, the part of multidegree $(1,\ldots,1)$ with this $e$ is
$$
 (-1)^{r-1}(r-1)!\ \chi(e) U_e^{-r} \prod_i D_i.
$$
Indeed the $r$th power in the logarithmic series selects one slot from each group in $r!$ orders. Each nonleading term of the log difference uses some group at least twice. The common constant in the displayed groups of $L(E)$ and $L(O)$ is $\prod_e U_e^h$. Exponentiation therefore multiplies the specified leading part of the log difference by this product. Finally $D_i^{2d}$ uses every slot of its group with coefficient $(-1)^d (2d)!$. The exterior powers in the product are $U_e^{2dh-rm_e}$. They count precisely the added colors in (1).

## 2. A single extra bit and an arithmetic second difference

Take $d=1$, $q=1$ in (1), now writing $\ell$ for the number of rows repeating the extra bit. Let $t=r+1$, $r\ge2$. Other exterior rows, if any, have fixed signs on the moving colors. The two exterior words are $u_+,u_-$. Set
$$
 B=2^{r+1}-2r,\quad b=B/2,\qquad
 A_p=F_R(X_R+p u_+ +(B-p)u_-).
$$
Then
$$
 \Delta^2 F(X)=(-2)^r ((r-1)!)^2
                       (A_{b-r}+A_{b+r}-2A_b). \tag{2}
$$
In particular the desired sign $(-1)^t$ follows if the two outer values have arithmetic mean at most $A_b$.

**Symmetric case.** Suppose a permutation of the exterior signed slots preserves the multiset of compatibility sets of the background colors and interchanges the two exterior compatibility sets $u_+,u_-$. Then (2) has sign $(-1)^t$ or zero for any $\ell$. In fact the sequence $A_p$ is log-concave with interval support, and the symmetry gives $A_p=A_{B-p}$.

To see log-concavity, pad the slots by $a=|X|+B-2|R|$ unrestricted slots. If $a<0$ the result is trivial. Give each background color a variable of its own. Give the two extra types the variables $U,V$. For each slot take the sum of the variables of all compatible background colors together with one copy of each compatible type variable. Multiply these linear forms and extract the coefficient using each background variable exactly once. This produces
$$
 a!\sum_{p=0}^B \frac{A_p}{p!(B-p)!}U^pV^{B-p}.
$$
The factorials account for assignments to the unrestricted slots and for labeling dummy colors of the same type.

Here are details of the real-rootedness argument. Each nonzero linear factor has positive imaginary part when all variables do. Differentiating a polynomial with this nonvanishing property in any variable preserves it or gives zero. Indeed its leading coefficient in that variable is a locally uniform limit obtained by sending that variable to $i\infty$ and dividing by its leading power. A nonzero such limit has no zero in the open domain, by the univariate zero-continuity principle applied on a complex line through a putative zero with nontrivial restriction. On this line, a small circle isolating the zero forces nearby approximants to have a zero by the argument principle. Thus the degree is constant after fixing the other variables in the upper half-plane. The logarithmic derivative in the chosen variable has strictly negative imaginary part there unless the degree is zero, by factoring into roots in the closed lower half-plane. Specialization to a real value preserves the property or gives zero by the same limit argument. These operations implement the coefficient extraction.

The resulting binary form therefore has only real nonpositive roots after setting $V=1$, unless identically zero. Its support is an interval by factorization. Applying $\partial_U^{p-1}\partial_V^{B-p-1}$ gives a quadratic proportional to $A_{p+1}U^2+2A_p UV+A_{p-1}V^2$, whose discriminant is nonnegative. This proves log-concavity and the symmetric case.

Without balance or symmetry the sign can reverse. For $r=2$, $\ell=2$, four common colors all positive and no constant rows, $(A_0,A_2,A_4)=(144,60,0)$. The bracket is positive. Higher claims would require additional conditions.

## 3. Two or three copies without a symmetry assumption

**Theorem.** Suppose there are $r\ge2$ singleton axes and $\ell=2$ or $3$ rows repeating the last bit, with no further rows. The common colors may differ on all the repeated rows. Suppose each repeated row of $X$ is balanced and $n=|X|+B\ge2\ell$. Then the bracket in (2) is strictly negative. Consequently $\Delta^2 F$ has strict sign $(-1)^{r+1}$. The singleton rows need no balance assumption on $X$.

### Signed expansion

On the $\ell$ rows let $Y$ be $X_R$ with $b$ colors of each dummy type. Use $p_i=(x_{i,+}+x_{i,-})/2$, $d_i=(x_{i,+}-x_{i,-})/2$, $P=\sum p_i$ and $v_i=d_i/(1+P)$. We have $p_i d_i=0$ and $p_i^2=-d_i^2=x_{i,+}x_{i,-}/2$. The polynomial for the bracket $S=A_{b-r}+A_{b+r}-2A_b$ is
$$
 (1+P)^n Q(v)\, H\left(\sum_i v_i\right),\qquad
 Q(v)=\prod_{c\in Y}\left(1+\sum_i a_i(c)v_i\right),\quad
 H(z)=\frac{((1+z)^r-(1-z)^r)^2}{(1-z^2)^r}.
$$
Write $c_j=[z^j]H(z)$. The needed coefficients are
$$
 c_2=4r^2,\qquad c_4/c_2=(r^2+2)/3,\qquad
 c_6/c_2=(2r^4+20r^2+23)/45.
$$

The following formula also works for any number $\ell$ of repeated rows in this setup. Set $G_{ij}=\sum_{c\in Y}a_i(c)a_j(c)$. With $(m)_j$ the falling factorial,
$$
 4^\ell S=\sum_{J\subseteq[\ell]}(-2)^{|J|}
 (n-2|J|)_{2\ell-2|J|}
 [\prod_{i\in J}v_i^2]Q(v)H\left(\sum_i v_i\right). \tag{3}
$$
Indeed a row must use either two factors of $d_i$ or two of $p_i$. Substitution of $v_i$ lowers the remaining exponent on $1+P$ by $2|J|$, and the coefficient of the needed powers of $p_i$ includes one divisor $2!$ for each remaining row.

Put $f=4^\ell S/(2c_2)$. For $\ell=2$ equation (3) gives
$$
 f=-2[(n-2)(n-3)+n-2r^2-4+2G_{12}].
$$
All $B$ dummies agree across the two rows, so $G_{12}\ge2B-n$. Since $B\ge r^2$ for $r\ge2$ by induction, the square bracket is at least $n^2-6n+2+2B\ge2$ for $n\ge B\ge4$.

### Three rows

Let $g=G_{12}+G_{13}+G_{23}$ and $J_2=G_{12}^2+G_{13}^2+G_{23}^2$. Write $T_j=\sum_{c\in Y}(\sum_i a_i(c)v_i)^j$. The degree-two and degree-four parts of $Q$ are $-T_2/2$ and $T_2^2/8-T_4/4$ by balance. In the degree-four part, the coefficients of $v_j^2 v_k^2$ and $v_i^2 v_jv_k$ for distinct indices are
$$
 n^2/4+G_{jk}^2/2-3n/2,\qquad
 (n/2-3)G_{jk}+G_{ij}G_{ik}.
$$
Thus (3) gives
$$
\begin{aligned}
 W &=3n^2/4-9n/2+(n-6)g+g^2-J_2/2,\\
 f &=-3(n-2)_4+2(n-4)_2(6r^2+12-3n-2g)\\
 &\qquad -4\big[W-(r^2+2)(3n+4g)+2(2r^4+20r^2+23)\big]. \tag{4}
\end{aligned}
$$
Here $W$ is the coefficient of $v_1^2v_2^2v_3^2$ after multiplying the degree-four part by $(\sum v_i)^2$. The corresponding coefficient from $-T_2(\sum v_i)^4/2$ is $-9n-12g$.

Let $a$ count the colors with all three signs equal, and $a_i$ the colors where sign $i$ is alone. Then $a\ge B$, $g=4a-n$ and $G_{jk}=2(a+a_i)-n$. At fixed $a$ the sum of squares is largest when all nonconstant colors have the same isolated index, so
$$
 J_2\le n^2+(g-n)^2/2 .
$$
Substitute this upper bound in (4).

* If $r=2$, put $x=n-6$ and $y=g+n-16$, both nonnegative. The upper bound on $f$ is
$$
 -3x^4-32x^3-4x^2y-112x^2-12xy-160x-3y^2+16y-80<0 .
$$
* If $r=3$, put $x=n-10$ and $y=g+n-40$. The upper bound is
$$
 -3x^4-80x^3-4x^2y-820x^2-44xy-3776x-3y^2-160y-6400<0 .
$$
* For $r\ge4$ we have $n\ge24$ and $r^2\le n$. Put $y=g+n\ge0$. After the substitution for $J_2$, the coefficient of $r^2$ apart from the term $-16r^4$ is $12n^2-112n+80+16y>0$. Dropping $-16r^4$ and using $r^2\le n$ yields
$$
 f\le -3n^4+52n^3-280n^2+272n-64+(-4n^2+52n-24)y-3y^2<0 .
$$

This proves strict negativity. The three-row theorem includes asymmetric cases. For instance, with $r=2$ and common exterior words $000,011,101,110$ in bit notation, the two outer values differ, while both are below the central count.

## 4. Reproduction

Run the following in this directory with standard Python and assertions enabled.

~~~sh
out=$(mktemp -d)
python3 repeated.py > "$out/repeated.json"
cmp repeated.json "$out/repeated.json"
~~~

The deterministic checks use direct assignment counts and rational identities, with no random sampling. All tested tables and the exact range of each finite enumeration are recorded in repeated.json. General statements above are analytic. The finite calculations are separate checks.
