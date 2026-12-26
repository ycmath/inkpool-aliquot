# A signed-moment proof for four cuts

This proof uses a polynomial identity and inequalities on Gram matrices. The number of colors is arbitrary throughout. The accompanying Python script checks the identity by exact symbolic arithmetic over the integers.

## Claim

Take four labeled balanced cuts of a set of $n=2m\ge8$ colors. Let $F$ count the choices of one unordered edge crossing each specified cut, with no shared vertices. The order of the four cut labels is fixed. For $i<j$ let $h_{ij}$ be the number of edges crossing cut $i$ but missing cut $j$. Put $S=\sum_{i<j} h_{ij}$ and $F_0=[m(m-1)(m-2)(m-3)]^2$. Then

$$
0\le 1-\frac{F}{F_0}\le \frac{S}{m^2(m-1)(m-3)} .
$$

The right inequality is sharp. Equality occurs exactly when all four cuts are identical, one cut is an outlier against three identical cuts, or there are two copies of each of two cuts that differ by one exchange of colors. Equality and multiplicity refer to unoriented cuts.

For the left inequality, after $j$ disjoint choices the next cut has $2(m-j)$ available colors in total. The product of the available sizes on its two sides is at most $(m-j)^2$. Multiplying these bounds proves $F\le F_0$.

## The moment identity

Use balanced signs $a_i(v)=\pm1$, with $i\in I=\{1,2,3,4\}$. Write $\mathbb E$ for the average over all colors. Put

$$
x_{ij}=\mathbb E a_i a_j,\qquad y_i=\mathbb E\prod_{j\ne i}a_j,\qquad z=\mathbb E\prod_{i\in I}a_i.
$$

For $L\subseteq I$, let $D_L=\sum_{i<j\in L}(1-x_{ij}^2)$ and write $D=D_I$. The two-cut intersection table gives $h_{ij}=n^2(1-x_{ij}^2)/8$. The desired right-hand side thus equals $2D/[(n-2)(n-6)]$.

Let $K=(x_{ij})$ be the Gram matrix, with $x_{ii}=1$. Write $G_L=\det K_{L,L}$, $G=\sum_{|L|=3}G_L$, $Y=\sum_i y_i^2$ and $X=\sum_{i<j}x_{ij}y_i y_j$. Sum over the three opposite pairs

$$
(r,s)\in \big((x_{12},x_{34}),(x_{13},x_{24}),(x_{14},x_{23})\big).
$$

Denote the corresponding products $rs$ by $U,V,W$ in that order. Define

$$
\begin{aligned}
R&=\sum_{\mathrm{opp}}(1-r^2)(1-s^2),&
P&=D-3+UV+VW+WU,\\
Z&=\sum_{\mathrm{opp}}(1-r^2-s^2+rsz),&
B&=\sum_{\mathrm{opp}}(1-r^2-s^2+z^2),\\
Q&=n^2-12n+24.
\end{aligned}
$$

The exact slack admits the following expansion.

$$
\boxed{\displaystyle
\frac{4^4}{4n^2}\left(F-F_0+\frac{2D F_0}{(n-2)(n-6)}\right)
= n^2(R+4P)+nQG-4(Q-6)Y-16nX-24(nZ-B).
}
\tag{1}
$$

Here is a derivation. On the $2t$ labeled endpoints belonging to the $t$ cuts of $L$, put

$$
N_L=(-1)^t\sum_{\text{all endpoints distinct}}\ \prod_{i\in L}a_i(u_i)a_i(v_i).
$$

With $(a)_b$ the falling factorial, the crossing indicator $(1-a_i(u_i)a_i(v_i))/2$ and the two orientations of each edge give

$$
4^4 F=\sum_{L\subseteq I}(n-2t)_{8-2t}N_L.
$$

For identical cuts the signed sum $N_L^0$ is $(2t)!\binom{m}{t}$, obtained from the coefficient of $w^{2t}$ in $(1-w^2)^m$ with the sign $(-1)^t$. In particular $N_L^0=(2t-1)!!\prod_{j=0}^{t-1}(n-2j)$ with empty products equal to one.

To compute $N_L$ for arbitrary cuts, group equal endpoints using set partitions $\pi$. For a block $C$ let $J(C)$ contain the cut labels appearing an odd number of times in that block. The distinctness inversion gives

$$
N_L=(-1)^t\sum_\pi\prod_{C\in\pi}
 (-1)^{|C|-1}(|C|-1)!\,n\,\mathbb E\prod_{i\in J(C)}a_i.
\tag{2}
$$

Indeed a block of size $b$ is the support of $(b-1)!$ possible cycles with sign $(-1)^{b-1}$. For any fixed endpoint assignment, summing the signed permutations inside each class of equal endpoints cancels whenever a class has size greater than one. Blocks with $|J(C)|=1$ vanish by balance.

Collecting the terms of (2) gives $N_L-N_L^0=0$ for $t\le1$. The other three cases are

$$
\begin{aligned}
t=2:\quad &-2n^2D_L,\\
t=3:\quad &-6n^2(n-4)D_L+4n^2(nG_L-4y_i^2),\qquad i\notin L,\\
t=4:\quad &-30n^2(n-4)(n-6)D\\
&\quad +4n^2\left[n^2(R+4P)+n(n-18)G-4(n-24)Y-16nX-24(nZ-B)\right].
\end{aligned}
$$

For clarity, the unsimplified fourth-order polynomial in the last line before subtraction of the aligned count is

$$
\begin{aligned}
N_I={}&n^4-36n^3+588n^2-5040n\\
&+n^2(2n^2-60n+624)\sum_{i<j}x_{ij}^2\\
&+8n^3(n-18)\sum_{i<j<k}x_{ij}x_{ik}x_{jk}\\
&+4n^4(U^2+V^2+W^2)+16n^4(UV+VW+WU)\\
&-16n^2(n-24)Y-64n^3X-96n^3 z(U+V+W)+288n^2z^2.
\end{aligned}
$$

One way to verify each coefficient in this display is to insert the last endpoint either as its own block or into each block of the partition already built. This enumerates all 4,140 partitions of eight endpoints exactly once. For example, a term with $x_{12}^2 x_{34}^2$ comes from pairing the endpoints of 1 with those of 2 and those of 3 with those of 4, giving $2\cdot2=4$ possibilities. The script verifies all coefficients of the equivalent simplified polynomial directly from (2).

Each color-label pair occurs in two triples. Consequently, after multiplying by the falling factorials and summing over $L$, the terms proportional to $D_L$ total $-2n^2(n-2)(n-4)^2(n-6)D$. The remaining triple terms have weight $(n-6)(n-7)$, giving $Q=(n-18)+(n-6)(n-7)$. This proves (1).

## Bounding the fourth moment

For one opposite pair set $R_i=(1-r^2)(1-s^2)$ and $c=z-rs$. The quantity $c$ is the covariance of two sign products. Thus $|c|\le\sqrt{R_i}$. The summand of $nZ-B$ is

$$
(n-1)R_i+(n-2)rs c-c^2.
$$

It vanishes when $R_i=0$. Otherwise, two different unoriented balanced cuts disagree in at least two positions after either orientation. Thus $|r|,|s|\le1-4/n$. Write $a=8(n-2)/n^2$. Then $\sqrt{R_i}\ge a$ and $|rs|\le1-a$. Divide by $R_i$ and set $u=|c|/\sqrt{R_i}\in[0,1]$. The ratio is at most

$$
n-1+\frac{(n-2)(1-a)}{a}u-u^2
=n-1+\frac{(n-4)^2}{8}u-u^2
\le\frac{n^2}{8}.
$$

The last maximum occurs at $u=1$ because $n\ge8$. We have proved $nZ-B\le n^2 R/8$.

Expanding the $4\times4$ determinant gives $2P=G+R-\det K$. Equivalently one can expand the three-by-three determinants using $G_{\{i,j,k\}}=1-x_{ij}^2-x_{ik}^2-x_{jk}^2+2x_{ij}x_{ik}x_{jk}$. A unit vector contributes at most one as its squared perpendicular length when added to the other three, so $\det K\le G_L$ for every triple. Hence the first and last groups of (1) obey

$$
n^2(R+4P)-24(nZ-B)\ge 2n^2(G-\det K)\ge \tfrac32 n^2 G.
\tag{3}
$$

## A bound using the four antipodal classes

For any balanced triple let $y$ be its product mean. Choose the representatives of the four antipodal sign classes to have product $+1$. Write $p_j$ for the mass of class $j$ and $d_j$ for the mass at its representative minus the mass at the opposite vector. The four representatives are $(+++),(+--),(-+-),(--+)$. Balance forces $d_j=y/4$ for every $j$, since the three coordinate columns span the subspace perpendicular to the constant column. Hence $p_j\ge |y|/4$.

Every three representatives have determinant of absolute value four. By the Cauchy–Binet identity the triple Gram determinant equals $16\sum_{i<j<k} p_i p_j p_k$. Set $b=|y|/4$ and write $p_j=b+w_j$ for $w_j\ge0$ with sum $1-4b$. Keeping the constant and linear terms in the expansion yields

$$
G_L\ge16[4b^3+3b^2(1-4b)]=y^2(3-2|y|)\ge y^2 .
\tag{4}
$$

Thus $G\ge Y$. Also

$$
X\le \tfrac32(1-4/n)Y .
\tag{5}
$$

For four distinct cuts this follows from $|x_{ij}|\le1-4/n$ and $2|y_iy_j|\le y_i^2+y_j^2$. If any cut repeats, every triple containing both copies has mean zero by balance of the third sign, so at most two $y_i$ are nonzero and $X\le Y/2$.

## Completion and equality

For $n\ge10$ the right side of (1), by (3)–(5), is at least

$$
\left(\tfrac32 n^2+nQ\right)G-[4(Q-6)+24(n-4)]Y
\ge \left(n^3-\tfrac{29}{2}n^2+48n+24\right)G.
$$

The bracket multiplying $Y$ before subtraction equals $4(n^2-6n-6)>0$. With $w=n-10$, the final coefficient is $54+58w+\tfrac{31}2 w^2+w^3>0$.

At $n=8$ the corresponding lower bound before applying (5) is $32G+56Y-128X$. If all $|y_i|<1$, then all $|y_i|\le1/2$. Indeed the sum of the three coordinate sign-change counts relative to the all-positive vector is $3m=12$, so there are an even number of negative triple products. Now (4) gives $G\ge2Y$, and (5) gives $X\le3Y/4$. Thus the slack is at least $32G-40Y\ge12G$. If some $|y_i|=1$, the corresponding triple has constant product. The three pair correlations in that triple are therefore zero, by balance. For four distinct cuts the remaining terms of $X$ are supported on a star and satisfy $X\le\sqrt{3}Y/4$. Repeats still give $X\le Y/2$. This proves strict positivity whenever $G>0$ at $n=8$ as well.

If there are three distinct unoriented cuts, their signs are linearly independent. In fact, if $c=\alpha a+\beta b$ with distinct sign lines $a,b$, both agreeing and disagreeing coordinates occur, giving $|\alpha+\beta|=|\alpha-\beta|=1$. One coefficient must vanish. Thus $G=0$ requires at most two cut types.

For at most two types, $G=Y=X=\det K=0$. Equality in (1) is precisely equality in the bound on $nZ-B$. All opposite terms have $R_i=0$ for a common cut or multiplicities $3+1$. For multiplicities $2+2$, orient copies identically and let $x$ be the correlation of the two types. In each nontrivial opposite term $r=s=x$, $z=1$, $c=1-x^2$ and the ratio is $(n-2)/(1-x^2)$. It equals $n^2/8$ precisely for $|x|=1-4/n$, which is a single exchange. This proves the equality classification.

## Verification

Run the adjacent file at its package location with Python 3.10 or later and ordinary assertions enabled.

~~~sh
python3 verify_analytic.py > analytic.json
~~~

The calculation uses integer coefficients, no seed, no imported data and no third-party libraries. It checks the moment and determinant identities as formal polynomials and the final coefficient expansion. The inequalities and equality cases are established in the text.

