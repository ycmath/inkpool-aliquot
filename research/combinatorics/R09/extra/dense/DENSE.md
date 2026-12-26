# The bounded slack theorem for balanced cuts

**Theorem.** For each fixed nonnegative integer $b$ there is $m_0(b)$ such that the following holds whenever $s=m-b\ge4$ and $m\ge m_0(b)$. Give each of $2m$ colors a sign in each of $s$ labeled rows, with $m$ signs of each kind in every row. Let $F_J$ count injective assignments of colors to the two signed slots of each row in $J$ with signs respected, and $f_J=F_J/(m)_{|J|}^2$ using falling factorials. For $I=[s]$, define
$$
 \delta_{ij}=\#\{c:a_i(c)=+,a_j(c)=-\},\quad h_{ij}=2\delta_{ij}(m-\delta_{ij}),\quad
 Q_J=\sum_{i<j\in J}\frac{h_{ij}}{m^2(m-1)},\quad H_J=Q_J+(m-|J|+1)(f_J-1).
$$
Then $G=H_I-T\ge0$ where $T=\sum_{|J|=3}H_J$. Equality occurs exactly if all but at most one cut agree, or there are two types at distance one. Distance means $\min(\delta,m-\delta)$ and reversing a whole row is immaterial. This includes full occupancy $s=m$. The proof gives no numerical bound for $m_0(b)$.

## 1. A hypothetical failure has few defects

Write $Q=Q_I$ and $f=f_I$. For three rows let $\rho$ be their Gram matrix divided by $2m$, and $z_0=\tfrac12\sum_c a_i(c)a_j(c)a_k(c)$. Direct counting gives
$$ H_{ijk}=\frac{m^3\det(\rho)/2-z_0^2}{m^2(m-1)^2(m-2)}.$$
For a reproducible derivation put $U(\varnothing)=1$. For a set of slots $S$ choose any slot $e\in S$ and use
$$ U(S)=\sum_{e\in B\subseteq S}(-1)^{|B|-1}(|B|-1)!\,u_B\,U(S\setminus B).$$
Here $u_B$ counts colors compatible with every slot in $B$. This counts injections by summing signed permutations with each cycle assigned one color. Noninjective assignments cancel by permuting slots of the same color. Use $u_B=0$ for repeated rows and otherwise
$$u_B=2^{-|B|}\left(2m+2m\sum_{r<t\in B}\sigma_r\sigma_t\rho_{rt}+{\bf1}_{|B|=3}\,2z_0\prod_{r\in B}\sigma_r\right)$$
with slot signs $\sigma_r$. Substitution on six slots gives
$$ F_{ijk}=(m)_3^2-(m-1)(m-2)\sum_{\{r,t\}\subset\{i,j,k\}}h_{rt}
  +\tfrac12m^3(1-\sum\rho_{rt}^2+2\rho_{ij}\rho_{jk}\rho_{ik})-z_0^2.$$
For the uniform measure on colors, $a_i a_j-\rho_{ij}$ is orthogonal to $a_i,a_j$ by balance. Its squared norm is $1-\rho_{ij}^2$ and its inner product with $a_k$ is $z_0/m$. Cauchy–Schwarz against the component of $a_k$ orthogonal to $a_i,a_j$ gives $z_0^2/m^2\le\det\rho$, also immediate for a dependent pair. Thus $H_{ijk}\ge0$.
Projecting the third row off any pair gives $\det\rho\le1-\rho_{ij}^2=2h_{ij}/m^2$. Average over pairs. Thus $T\le m(s-2)Q/[3(m-1)(m-2)]$. Along any sequence with $G\le0$ we have $Q\le2(b+1)$ since $f\ge0$.

Choose a balanced reference with halves $A,B$ and orientations minimizing the total $R=\sum_i r_i$, where the defect colors in row $i$ are those differing from the reference, $r_i$ of each side. Taking a row as reference and averaging gives $R\le2m(m-1)Q/s=O_b(m)$ using $\min(\delta,m-\delta)\le h/m$. Each $r_i\le m/2$. The largest column defect counts on $A,B$ sum to at most $s$, since interchanging their two colors in the reference cannot improve it.

Let $v_i$ be the defect indicator, $c_{ij}=v_i\cdot v_j$, $P=\sum_{i<j}r_i r_j$ and $C=\sum_{i<j}(2r_i r_j-c_{ij})$. Thus $C$ counts unordered pairs of defects in distinct rows and distinct colors on the same side. A sharper bound is
$$ T\le\frac{6sC}{m(m-1)^2(m-2)}. \tag{1}$$
Indeed after column sign changes $a_i=\mathbf1-2v_i$. Subtract the first row from the others to get
$$ m^3\det\rho=\|a_i\wedge a_j\wedge a_k\|^2/8
 \le4m\|v_i\wedge v_j+v_j\wedge v_k+v_k\wedge v_i\|^2.$$
Summing the last squared norm over triples gives at most $s\sum_{i<j}\|v_i\wedge v_j\|^2$, by wedging each coordinate of this antisymmetric pair array with the all-ones vector in row space. Now $4r_i r_j-c_{ij}^2\le3(2r_i r_j-c_{ij})$ since $c_{ij}$ is a nonnegative integer and a nonzero overlap requires $r_i r_j\ge1$. This proves (1).

## 2. A single Laurent polynomial

Let $\mathcal E_b$ take the constant coefficient after multiplication by $(1+z)^b(1+z^{-1})^b/\binom{2b}b$. This is averaging against a probability density on the unit circle. Write $u=2-z-z^{-1}$. Sum over subsets $D$ of defect incidences using each color at most once and each row at most twice. Put $p=|D\cap([s]\times A)|$, $q=|D|-p$. Give each row a weight according to its selected sides.

| Selected sides | Empty | $A$ | $B$ | $AA$ | $BB$ | $AB$ |
|---|---|---|---|---|---|---|
| $w_i$ | $1$ | $z-1$ | $z^{-1}-1$ | $-2z$ | $-2/z$ | $2$ |

Then
$$ f=\sum_D\frac{\mathcal E_b\prod_i w_i}{(m)_p(m)_q}. \tag{2}$$
To see this add $2b$ labeled dummy slots accepting every color. Let $X,Y$ be sums of positive and negative slot variables respectively, each including every dummy. Write $D_c=\sum_{i:v_i(c)=1}(x_{i+}-x_{i-})$. The coefficient of the product of all variables in $\prod_A(X-D_c)\prod_B(Y+D_c)$ equals $(2b)!F_I$. Choose perturbations on $D$ and let them fill $h$ positive slots. The remaining coefficient is $(m-p)!(m-q)!\binom{2b}{b-p+h}$. The binomial ratio equals $\mathcal E_b z^{p-h}$. Summing the signed slot choices yields exactly the table, including both bijections when a row is used twice.

Write $f_k$ for degree $k=|D|$. The first terms are
$$
 f_0=1,\qquad f_1=-\frac{2R}{m(b+1)},\qquad
 f_2=\sum_i\left(\frac{2r_i^2}{m^2}-\frac{2b r_i(r_i-1)}{(b+1)(m)_2}\right)
 +\frac{2(1-b)C}{(b+1)(b+2)(m)_2}+\frac{4P}{(b+1)m^2}.
$$
Indeed $\mathcal E_b z=b/(b+1)$, $\mathcal E_b(z-1)^2=2(1-b)/[(b+1)(b+2)]$ and $\mathcal E_b u=2/(b+1)$. As $\delta_{ij}=r_i+r_j-c_{ij}$, direct collection gives
$$ Q+(b+1)(f_1+f_2)=\frac{6C}{(b+2)(m)_2}
  +\frac{2\sum_{i<j}c_{ij}(2r_i+2r_j-c_{ij})-8P}{m^2(m-1)}
 \ge\frac{C}{(m)_2}\left(\frac6{b+2}-\frac4m\right). \tag{3}$$
The residual numerator lies between $-4C$ and zero. For the lower bound use $2r_i+2r_j-c_{ij}\ge2$ on overlaps. For the upper bound use $c_{ij}\le2\min(r_i,r_j)$.

If $C=0$ either at most one row is active or all active rows have exactly the same two defects. In either case terms above degree two vanish. Thus $H_I=0$, and the same argument gives $H_J=0$ on triples. Conversely every exceptional list has a reference of this form.

If $R=o(m)$ then $\sum_{k\ge3}|f_k|=O(CR/m^3)$. Each admissible subset of size at least three contains a pair counted by $C$, or has a row with $r_i\ge2$ and another active row. Indeed if all selected rows have $r_i=1$, any same-side pair qualifies. For pairs of rows where one $r_i\ge2$, there are at most $4r_i r_j\le4(2r_i r_j-c_{ij})$ choices of two incidences. Consequently degree $k\ge3$ costs at most $5C(2R)^{k-2}(2e/m)^k/(k-2)!$ by $(m)_p\ge(m/e)^p$ and $|\prod w_i|\le2^k$. Equations (1) and (3) now imply strict positivity for nonexceptional lists with $R=o(m)$.

## 3. Limiting fluctuations

Suppose nonexceptional lists with $G\le0$ exist along $m\to\infty$. Extract a subsequence with $R/m\to\tau>0$. Sort rows by $r_i$ and columns on each side by defect degree, all decreasing. Take pointwise limits of $r_i/m$ and the column degrees divided by $m$, denoted $\alpha_i,\beta_j^\pm$. Then
$$ t_\pm=\tau-\sum_i\alpha_i-\sum_j\beta_j^\pm\ge0,$$
since the first $L$ rows and first $L$ columns intersect in at most $L^2$ cells on either side. Define independent random variables
$$ S_\pm=\sum_i\mathrm{Bern}(\alpha_i)+\sum_j\mathrm{Bern}(\beta_j^\pm)+\mathrm{Pois}(t_\pm),\qquad S=S_+-S_- $$
using independent copies throughout. All sums are finite almost surely by finite mean. The two means are $\tau$. We claim
$$ Q\to\mathbb E S^2=2\tau-2\sum_i\alpha_i^2-\sum_{j,\pm}(\beta_j^\pm)^2,\qquad
 f\to\mathbb E\,\mathcal E_b z^S. \tag{4}$$
For the first limit use $\sum\delta=(s-1)R-\sum_c\binom{\deg c}2$ and $\sum\delta^2=(s-1)\sum r_i^2+O(R^2)$ by the residual bounds in (3). Square tails are uniformly $O_b(1/L)$ by ordering.

For the second limit (2) has degree majorant $(4eR/m)^k/k!$. At any fixed degree the denominators may be replaced by $m^k$ with error $o(1)$. Call the first $L$ rows and first $L$ columns on either side heavy. Delete heavy-heavy incidences, costing $O_{k,b}(L^2/m)$. Permit repetitions at all light vertices, treating every selected incidence at a light row as a singleton. For light-light edges allow arbitrary multiplicity with factorial denominators. This relaxation costs $O_{k,b}(1/L)$ because a change requires two choices at a common light vertex. Their number is at most the largest light degree times the sum of degrees, $O_b(m^2/L)$, with $O_{k,b}(m^{k-2})$ other choices. The modified sum factors. Inserting a variable $x$ to count degree, its factors as $m\to\infty$ are

- for a heavy row, $1-x\alpha_i u+x^2\alpha_i^2u=\prod_{\pm}(1+x\alpha_i(z^{\pm1}-1))$, using all three double weights,
- for a heavy column, $1+x\beta_j^\pm(z^{\pm1}-1)$,
- for light-light edges on each side, $\exp(x(\tau-\sum_{i\le L}\alpha_i-\sum_{j\le L}\beta_j^\pm)(z^{\pm1}-1))$.

Letting $L\to\infty$ gives convergence at every degree. Absolute summability justifies $x=1$, proving (4).

Since $0\le T=O_b(1/m)$ by (1), it follows that
$$ 0\ge\liminf G\ge\mathbb E\left[S^2-(b+1)(1-K_{|S|})\right],\quad K_j=\binom{2b}{b+j}/\binom{2b}b.$$
For $j\ge0$, $K_j-K_{j+1}=(2j+1)K_j/(b+j+1)\le(2j+1)/(b+1)$, strictly for $j\ge1$. Hence $|S|\le1$ almost surely. There is no Poisson component. No column parameter is one, since $\beta_1^++\beta_1^-\le1$ and equal side means would then be impossible. All row parameters are at most $1/2$. Each side therefore has positive probability of zero (the parameters are summable), so each side has exactly one positive parameter. There are only two possibilities. Either $\alpha_1=\tau$ or $\beta_1^+=\beta_1^-=\tau$. In both cases $\tau\le1/2$.

## 4. The remaining defects give strict positivity

Call the first row in the former case or the first column on each side in the latter case the core. It contains $\tau m+o(m)$ defects per side. The number $X$ of remaining incidences satisfies $1\le X=o(m)$ by nonexceptionality. Core pairs never contribute to $C$. Each remaining incidence conflicts with at most one core incidence on its side, so $C\sim\tau mX$. Equations (1) and (3) give the leading degree-two contribution $6\tau X/[(b+2)m]+o(X/m)$ to $G$.

Any subset in (2) has at most two core incidences. All terms using at least two remaining incidences cost $O_b((X/m)^2)$ by choosing the two first in the factorial majorant. At degree three fix one remaining incidence. Summing the weights of two core incidences gives $\tau^2m^2u+o(m^2)$ uniformly on the unit circle, before multiplying by the remaining singleton. Indeed for a row with $L$ defects per side the polynomial is $2L^2-L(L-1)(z+z^{-1})$. For two columns one gets the product of the singleton weights $u$. Choices sharing a row or color with the remaining incidence, or selecting both columns in a single row, affect only $O(m)$ pairs. Thus using $\mathcal E_b[(z^{\pm1}-1)u]=-\mathcal E_b u^2/2=-6/[(b+1)(b+2)]$ gives
$$ G=\frac{6\tau(1-\tau)}{b+2}\frac Xm+o(X/m)>0.$$
This contradiction proves the theorem.

## A failed shortcut

| Attempt | Failure | Repair |
|---|---|---|
| Map two independent injections to cuts by renaming the exchanged colors | Valid assignments can use both exchanged colors in slots with the same sign and different row types. Such assignments have no injective preimage. | Expand both signed slot variables. The double weights restore precisely the simultaneous choices. |
| Deduce strict positivity from the limiting variance inequality alone | A single large row and a pair of large columns both give fluctuations supported on three points, even with a growing sublinear number of other defects. | Keep the cubic interaction with one outside incidence. It subtracts the fraction $\tau$ of the leading term. |

