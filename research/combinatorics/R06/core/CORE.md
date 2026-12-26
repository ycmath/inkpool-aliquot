# A finite support theorem for balanced cuts

## Statement

There are $s$ labelled balanced cuts of $2m$ colors, with $2\le s\le m$. Let $I$ be the label set. For $J\subseteq I$, let $F_J$ count lists of disjoint edges, one crossing the cut of each label in $J$. Orient each cut by calling one half positive. Write $\delta_{ij}$ for the number of colors positive at $i$ and negative at $j$. The quantities below are unchanged by reversing any cut. Use falling factorials throughout.

$$
H_J=\frac{\sum_{\{i,j\}\subseteq J}2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
-(m-|J|+1)\left(1-\frac{F_J}{(m)_{|J|}^2}\right),
\qquad
G_I=H_I-\sum_{|J|=3}H_J.
$$

In this definition every $H_J$ uses the same $m$ as $I$.

**Theorem.** Suppose the cuts can be oriented so that at most eight colors change sign across the labels. Then $G_I\ge0$. For $s\le3$ equality always holds. For $s\ge4$ equality holds precisely in the following cases, where identical cuts are identified up to complement.

* All but at most one label have the same cut.
* There are two distinct cuts and their distance $\min(\delta,m-\delta)$ is one.

This includes two independently split four-color blocks with every other color of fixed sign. No partition of the eight colors is required. The statement allows unbounded multiplicities. If ordinary matched pairs may reverse independently at each label, the eight-color hypothesis need not hold.

The proof turns variation of the cuts into a finite calculation. A color of variable sign can be used only once. Once we insist that every retained label use such a color, at most eight labels remain. The subtlety is to vary the ambient size together with the number of retained labels.

## The three-label correction

For $s=2$ there are $(m)_2^2-2\delta_{12}(m-\delta_{12})$ choices. Indeed the second cut loses one choice from its maximum precisely when the first edge lies in one half of that cut. Thus $H_J=0$ for $|J|\le2$. For a triple $i,j,k$ let $u=2\delta_{ij}$, $v=2\delta_{ik}$, $w=2\delta_{jk}$, and let $z$ be half the sum over colors of the product of their three signs. Set

$$
C=2(uv+uw+vw)-u^2-v^2-w^2,\qquad D=uvw+z^2.
$$

We will use

$$
H_{ijk}=\frac{m C/2-D}{m^2(m-1)^2(m-2)}\ge0. \tag{1}
$$

To check the identity, write $a_i$ for the vector of signs in cut $i$ and $M_{ij}=\langle a_i,a_j\rangle/2$. On the triple the diagonal is $m$, and $X=M_{ij}=m-u$, $Y=M_{ik}=m-v$, $R=M_{jk}=m-w$. Let $b_e$ be the average of the two signs of an edge in cut $k$. For disjoint edges $e,f$ crossing $i,j$ respectively the number of completions is $(m-2)^2-(b_e+b_f)^2$.

Write $h_{ik}=2\delta_{ik}(m-\delta_{ik})$ and similarly for other pairs. Let $K$ count edges crossing $i,j$ and missing $k$. Expanding the three indicator functions $(1\pm a(x)a(y))/2$ on ordered pairs and dividing by two gives $4K=m^2+X^2-Y^2-R^2+z^2$. Over disjoint $e,f$ as above,

$$
\sum b_e^2=((m-1)^2-1)h_{ik}+K,
\qquad \sum b_e b_f=K-\tfrac12[m^3-m(Y^2+R^2)+XYR].
$$

The first equality counts second edges avoiding the endpoints of $e$. For the second, the unrestricted sum is zero. Subtract one contribution per common endpoint, using $\sum_{e\ni x,\ e\text{ crosses }i} b_e=(m a_k(x)-Y a_i(x))/2$, then add $K$ to compensate for edges counted twice. Substitution, including the analogous formula for $b_f^2$, gives the numerator $\det M/2-z^2=mC/2-D$ in (1).

For positivity, group the eight sign words in four opposite pairs, taking the word of product $+1$ as representative. Let $p_1,\ldots,p_4$ be the pair frequencies. Balance forces the four differences of opposite frequencies to be equal, since the representative vectors span three dimensions and sum to zero. Thus each $p_i\ge a/4$ where $a=|z|/m$. Every three representatives have determinant of magnitude four. By Cauchy–Binet, $\det(M/m)=16e_3(p)\ge (3-2a)a^2$, using just constant and linear terms in $p_i-a/4$. This gives (1) for $m\ge3$.

## Removing the constant colors

For $s\ge4$, enlarge the exceptional palette to size eight by including constant colors if necessary. More generally, let its size be $n=b+c$, with $b$ positive exceptional colors in each row and $c$ negative. There are $m-b$ constant positives and $m-c$ constant negatives. Reverse all rows if needed so that $b\le c$. First assume $b\ge2$, $c\ge3$. Denote the exceptional positive sets by $X_i$. In (1), $z^2=(b-|X_i\triangle X_j\triangle X_k|)^2$.

Hold $d=m-s$ fixed. Define $f_r(d)=(d)_r$ for $r\ge0$, and $f_{-r}(d)=1/[(d+1)\cdots(d+r)]$ for $r>0$. Put

$$
P(m)=(m)_b(m)_c,\quad Z(d)=2(d+c)_c,
\quad A(m)=(m-1)_{b-1}(m-2)_{c-2},
\quad B(m)=(m-2)_{b-2}(m-3)_{c-3}.
$$

Let $U_T(p,q)$ count choices of $p$ positive and $q$ negative slots together with an injection of those slots into compatible exceptional colors. The labels of the chosen slots must have union exactly $T$. A label can supply one or both slots. Then

$$
P(m)\frac{F_I}{(m)_s^2}=\sum_{T\subseteq I}V_T(d),\qquad
V_T(d)=\sum_{p,q}U_T(p,q) f_{b-p}(d)f_{c-q}(d). \tag{2}
$$

Indeed the unassigned slots have $(m-b)_{s-p}(m-c)_{s-q}$ completions. Multiplication by $P(m)/(m)_s^2$ gives exactly the stated factors, including zero for insufficient colors.

## Möbius inversion at fixed slack

Let $D_1,D_2$ be sums of $\delta_{ij},\delta_{ij}^2$ over pairs in $T$ and $C_T,D_T$ sums of $C,D$ over triples in $T$. Write $t=|T|$ and $\Delta L(m)=L(m+1)-L(m)$. Define

$$
\begin{aligned}
W_T(d)=Z(d)\bigg\{ &(d+1)\left[V_T(d)-(\Delta^t P)(d)\right]\\
 &+2\left.\Delta^{t-2}\left[(mD_1-D_2)A(m)\right]\right|_{m=d+2}\\
 &-\left.\Delta^{t-3}\left[(m C_T/2-D_T)B(m)\right]\right|_{m=d+3}\bigg\}.
\end{aligned} \tag{3}
$$

Omit a term if the order of its difference would be negative. Then

$$
Z(d)P(m)G_I=\sum_{T\subseteq I}W_T(d). \tag{4}
$$

For the proof, first take $d\ge c$ so every subfamily $J$ can be evaluated at ambient half-size $d+|J|$ by deleting one fixed positive and one fixed negative color per deleted label. Use this ambient size also for every triple inside the evaluation of $G_J$. Apply subset Möbius inversion to $Z(d)P(d+|J|)G_J$. Equation (2) gives the term $(d+1)ZV_T$. Each pair must be present before the remaining labels are differenced, producing order $t-2$ and initial argument $d+2$. The triple term similarly has order $t-3$. The factors $A,B$ arise from canceling the denominators in the pair and triple formulas against $P$.

Since $t\le p+q\le n$ for nonzero $U_T$, at most one factorial index is negative and its denominator divides $Z$. All terms of (3) are polynomials, with

$$
\deg W_T\le c+n+1-t.
$$

The right side of (2), after clearing denominators, also describes the original matching count for any $d\ge0$ with $m=d+s\ge c$. Thus (4) extends by polynomial identity to this range without requiring smaller subfamilies to be realizable. For $t\le3$ we have $W_T=0$ by the definition of $G$ and the pair count. For $t>n$ we have $V_T=0$, and the degrees of $P,mA,mB$ are $n,n-2,n-4$ respectively. All their differences in (3) vanish.

This support reduction holds for arbitrary $n$. The sign calculation below uses $n=8$.

## Finite proof for eight colors

For $b=2,3,4$, the accompanying verifier evaluates (3) in the Newton basis

$$
W_T(d)=\sum_{j=0}^{5+c}\binom dj\Delta^j W_T(0).
$$

The following are counts of anchored orbits, with one distinguished label. In every cell every Newton coefficient is nonnegative.

| $b$ | $t=4$ | $t=5$ | $t=6$ | $t=7$ | $t=8$ |
|---|---:|---:|---:|---:|---:|
| 2 | 44 | 168 | 627 | 2,347 | 8,550 |
| 3 | 187 | 1,506 | 12,507 | 103,065 | 809,324 |
| 4 | 219 | 2,013 | 20,495 | 212,495 | 2,100,735 |

The calculation also checks that $W_T$ is identically zero precisely when all but at most one oriented row agree, or there are two oriented types with $\delta=1$. Otherwise the coefficient at $j=\max(0,c-t)$ is positive for $b=2,3$. For $b=4$ the corresponding guaranteed index is $j=\max(0,6-t)$.

Here are details for independent verification.

1. Fix the first row to the least $b$-subset in binary mask order. Permute the two sides independently. When $b=c$, allow an exchange of sides followed by reversing all signs. This gives $b!c!(1+\mathbf 1_{b=c})$ actions. Sort the remaining $t-1$ masks and retain lexicographically least representatives. Every prefix must itself be least, since adding entries to a transformed prefix can only decrease its first order statistics. The separate Python audit checks all orbit counts by Burnside's lemma. A permutation with cycle lengths $l_i$ fixes $[x^{t-1}]\prod_i(1-x^{l_i})^{-1}$ multisets.
2. Start with one empty injection. Track the used mask and the positive slot count. At a new label add one unused positive, one unused negative, or one of each. Summing the states with $p+q$ used colors and $p$ positives gives $U_T(p,q)$. Evaluate the factors in (3) for $d=0,\dots,5+c$ and take successive differences. Linearity lets the verifier precompute these differences before weighting by the injection counts and pair and triple sums.
3. All operations use integers. The largest sampled $d$ is 11 and $m\le19$. The injection counts sum to at most $2^{16}8!$, by choosing the slots and then their distinct images. Each scaled factorial product is at most $2\cdot17^6\cdot12\cdot11^8$ in magnitude. The other terms use $P\le19^8$, $|mD_1-D_2|<10^4$, $|mC_T/2-D_T|<10^6$, $A\le19^5$, $B\le19^3$ on their sampling ranges. Difference operations contribute at most $2^8$ and $2^{11}$ in absolute row sums. These bounds keep intermediate values below $10^{33}$, within signed 128-bit range.

Nonnegativity of the Newton coefficients proves the inequality by (4). For the equality claim, first take $m\ge c$ for $b=2,3$ and $m\ge6$ for $b=4$. The opposite distance $m-\delta$ is always at least two, so the oriented tests agree with the theorem. If equality is not predicted, choose $t=\min(s,8)$ labels containing three types, or two copies each of two types at distance at least two. The guaranteed positive coefficient has $j\le d$ and hence $W_T(d)>0$. In the equality cases every term vanishes.

For $b=4$ the remaining cases have $(m,s)=(4,4),(5,4),(5,5)$. The Python audit directly counts disjoint edges on the full palette by updating a used-color mask, uses rational arithmetic for $G$, and tests equality up to complement. Among 219, 219 and 2,013 anchored orbits respectively the exact equality counts are 25, 11 and 13. No negative gap occurs.

## One changing positive per cut

If $b=0$ all cuts agree. When $b=1$, write the positive sides as $L\cup\{x_i\}$ with $|L|=m-1$. Here $m\ge7$. Write $e_r$ for the elementary symmetric polynomial of degree $r$ in the multiplicities of the colors $x_i$. The pair numerator is $2(m-1)e_2$. Equation (1) gives the total triple correction $6e_3/[m^2(m-1)^2]$.

Choose $t$ labels taking $x_i$ positively and use inclusion–exclusion at $j$ other labels to forbid $x_i$ negatively. These $r=t+j$ labels must have distinct exceptional colors. There are $\binom rt e_r$ choices and $(m-1)_{s-t}(m+1-r)_{s-j}$ completions. Hence

$$
F_I=\frac{(m-1)!}{(2d)!}\sum_{r=0}^s (m+1-r)! e_r c_r,
\qquad c_r=[x^{d+1}](x-1)^r(1+x)^{2d}.
$$

With $L_d=(2d)!/[d!(d+1)!]$, the first four coefficients are $dL_d,L_d,-2L_d,6L_d/(d+2)$. The first three terms cancel the constant and pair terms of $H_I$. The fourth contributes $6e_3/[m^2(m-1)(d+2)]$ to $H_I$.

For $x=e^{2i\theta}$ the coefficient is the average over $[0,\pi]$ of $(2\cos\theta)^{2d}\operatorname{Re}[(2i\sin\theta)^r e^{i(r-2)\theta}]$. At $r=3$ the real part is $8\sin^4\theta$, so $|c_r|\le2^{r-3}c_3$ for $r\ge4$. Also $(r+1)e_{r+1}\le(s-r)e_r$, by counting the remaining labels of unused types. If $e_3>0$, the absolute tail divided by the fourth term is at most

$$
\frac{s-3}{m-2}\left(\frac12+\frac15+\frac{1/15}{1-2/7}\right)
=\frac{s-3}{m-2}\frac{119}{150}<\frac{s-3}{m-1}.
$$

Indeed the first ratio is at most $(s-3)/[2(m-2)]$ and subsequent ratios between majorants are at most $2/(r+1)$ from index $r$ to $r+1$. Thus more than $(d+2)/(m-1)$ of the fourth term survives, giving $G_I>0$. For $e_3=0$ there are at most two types and every term from degree three vanishes. This completes the proof.

## Replay

Run from this directory with a C++17 compiler supporting signed 128-bit arithmetic and Python 3.10 or later. The calculation is exhaustive and deterministic. No random seed is used. The three CSV files include per-index coefficient extrema, orbit counts and zero-polynomial counts. The JSON contains independent orbit counts and the small-size checks. The replay writes only to a new temporary directory.

```sh
set -eu
out=$(mktemp -d)
printf '%s\n' "$out"
for b in 2 3 4
do
  g++ -O3 -std=c++17 -DPOSITIVES="$b" check_core.cpp -o "$out/check$b"
  "$out/check$b" > "$out/core$b.csv"
  cmp "core$b.csv" "$out/core$b.csv"
done
python3 audit.py > "$out/audit.json"
cmp audit.json "$out/audit.json"
```
