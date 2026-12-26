# Padding a fixed table separates the lower bound from its curvature

## 1. Three conclusions

Let $I$ consist of $s\ge4$ labeled rows. Each color has a word $w\in\{\pm1\}^s$. Start with a fixed table on $2m_0$ colors balanced in every row. Add $m-m_0$ copies each of the two constant words and write $N_m$ for the result. Assume $m\ge\max(s,m_0)$. We hold the entire starting table fixed.

For $J\subseteq I$, let $F_J$ count injective assignments of distinct colors to the two signed slots of each row of $J$, requiring agreement with each assigned sign. Put $\delta_{ij}=\#\{w_i=+,w_j=-\}$ counting multiplicity, and use falling factorials $(m)_j$. Every subfamily uses the same $m$. Define

$$
 H_J=\frac{\sum_{i<j\in J}2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)}
 -(m-|J|+1)\left(1-\frac{F_J}{(m)_{|J|}^2}\right),
 \qquad G=H_I-\sum_{|J|=3} H_J .
$$

**Leading gap.** On four rows $L$ write $P_L$ for the sum of $\delta_{ij}\delta_{kl}$ over its three pairings, and $q_L$ for the number of colors positive twice on $L$. Then

$$
 \boxed{\displaystyle \lim_{m\to\infty}m^5G(N_m)=12\sum_{|L|=4}(P_L-q_L).} \tag{1}
$$

Every summand is nonnegative. Each nonzero summand is at least $P_L/4$. The gap is eventually positive except in two cases where it is identically zero. These are all but at most one oriented row identical, or two oriented row types at directed distance one. The padding specifies the orientation.

**Pair-preserving curvature.** Let $u$ be any fixed signed integer histogram with zero projections onto all pairs, feasible in both directions for large $m$. Write $D^2_uG=G(N_m+u)+G(N_m-u)-2G(N_m)$ and $t_T=\tfrac12\sum_w u(w)\prod_{i\in T}w_i$ for triples. Define $B$ with entries $B_{eT}=\mathbf1_{e\subset T}$ for pairs $e$ and triples $T$. Then

$$
 \boxed{\displaystyle \lim_{m\to\infty}\frac{m^6}2D^2_uG
       =s\|t\|^2-\|Bt\|^2.} \tag{2}
$$

The sign of a strict limit decides eventual curvature. A nonzero $t$ can give zero limit. Formula (2) by itself gives no decision then. When $t=0$ and $u\ne0$, let $k\ge4$ be the least order at which a sign product sum changes. Then

$$
 \lim_{m\to\infty}\frac{m^{2k-1}}2D^2_uG
 =\frac{(-1)^k((k-1)!)^2}{2^k}
 \sum_{|T|=k}\left(\sum_w u(w)\prod_{i\in T}w_i\right)^2. \tag{3}
$$

**A sparse consequence.** Take the two constant words and the $2s$ words with one minority sign. On these words there is exactly one primitive pair-preserving direction up to sign. For each row increase by one the count of its single negative word and decrease by one the count of its single positive word. Decrease the all-positive count by $s-2$ and increase the all-negative count by $s-2$. At a center having equal counts in each opposite pair of words, both neighbors have the same $G$ by global reversal. For any fixed positive minority-pair counts and sufficiently large $m$, the common endpoint change satisfies

$$
 \lim m^6 (G(N_m+u)-G(N_m))=-128\binom s4 .
$$

Indeed each pair distance is half the sum of the two minority-pair totals at its endpoints. All these sums fix each total. Balance then forces all minority differences to coincide and fixes the constant difference. The displayed direction generates this one-dimensional integer kernel, and $t_T=-4$ on every triple. Equation (2) gives the limit. No complete three-dimensional coordinate face exists on this support. For any fixed exterior one can complete the three free signs so there are at least two signs of each kind.

For fixed minority totals every feasible value of the common skew is bounded independently of $m$. Apply (2) at each of these finitely many centers. Eventually $G$ is strictly concave on the whole integral interval, so a minimizer lies at an endpoint where at least one minority word is absent.

## 2. An exact coefficient formula

Use commuting variables $x_{i,\pm}$ of square zero. Put $p_i=(x_{i,+}+x_{i,-})/2$, $d_i=(x_{i,+}-x_{i,-})/2$, $P=\sum_i p_i$, $D=\sum_i d_i$. Thus $p_id_i=0$ and $p_i^2=-d_i^2=x_{i,+}x_{i,-}/2$. The coefficient of all slots in

$$
 L=\prod_w(1+P+\sum_i w_i d_i)^{N_m(w)}
$$

is $F_I$. Write $\Gamma=\log L-m\log((1+P)^2-D^2)$. Its coefficients are independent of the padding. For $T\subseteq I$ of size $t\ge2$, define

$$
 c_T=(-1)^{t-1}(t-1)!\sum_w N_m(w)
 \bigg(\prod_{i\in T}w_i-\mathbf1_{t\ \mathrm{even}}\bigg).
$$

Write $d_T=\prod_{i\in T}d_i$ and $t^{\overline n}=t(t+1)\cdots(t+n-1)$. Then

$$
 \Gamma=\sum_{T} c_T\sum_{J\subseteq I\setminus T}
 \frac{ t^{\overline{2|J|}}}{2^{|J|}}
 \frac{d_T d_J^2}{(1+P)^{t+2|J|}} . \tag{4}
$$

Each original color uses $p_i+w_i d_i$ of square zero, so each row in its logarithm occurs at most once. The terms without any $p_i^2$ in $d_T(1+P)^{-t}$ give exactly the required coefficients. For the constant and singleton sign products the differences vanish by total size and balance. Remove monomials containing any $p_i^2$ by inclusion–exclusion. Selecting the square terms at $J$ contributes $(-1)^{|J|}t^{\overline{2|J|}}p_J^2/2^{|J|}$ and increases the denominator power by $2|J|$. Substituting $p_i^2=-d_i^2$ proves (4).

Expand $\exp\Gamma$. Group terms by the number $a$ of indices used twice in the $d$ factors and the number $2b$ used once, ignoring the denominator for the moment. Let $M_{ab}$ be the sum of these scalar coefficients. The denominator on each is $(1+P)^{2a+2b}$. Higher powers of an individual $d_i$ vanish. Odd numbers of singly used indices cannot contribute because the baseline contains $D$ only in even powers and $p_i d_i=0$.

Write $r=a+2b$, $h=s-r$. The contribution of one unit of $M_{ab}$ to $(m-s+1)F_I/(m)_s^2$ is

$$
 K_s(a,b)=\frac{(-1)^{a+b}(2b)!(m-s+1)}{2^r b!}
 \sum_{j=0}^{h}
 \binom hj (b+1/2)^{\overline j}
 \frac{(m)_{b+j}(m-r-j-1/2)_{h-j}}{(m)_s(m)_{r+j}} . \tag{5}
$$

Indeed expand $((1+P)^2-D^2)^m/(1+P)^{2a+2b}$. Pick the $j$ further rows where a square of $d_i$ is used. The needed term has $D^{2b+2j}$, contributing coefficient $(2b+2j)!/2^j$, and the remaining $h-j$ rows use squares of $p_i$ with coefficient $(2m-2r-2j)_{2(h-j)}/2^{h-j}$. Multiply by $\binom hj(-1)^{b+j}\binom m{b+j}$ and $(-1)^{a+2b+j}2^{-s}$ from the squared variables. Separating alternate factors in the falling factorial gives (5).

For the gap replace $K_s$ by $\widehat K_s$ as follows.

* When $r=2$, subtract $(s-2)K_3-(s-3)K_2$.
* When $r=3$, subtract $K_3$.
* When $r\ge4$, keep $K_s$.

In fact $H_{\{i,j\}}=0$ by counting the two crossing edges, whose number is $(m)_2^2-2\delta_{ij}(m-\delta_{ij})$. Thus each explicit pair term can be replaced by the negative of its two-row count correction. The nonconstant terms of support two occur in $s-2$ triples and each support-three term occurs in its own triple. In (4) the coefficient on a support is unchanged under restriction to rows containing it. Consequently

$$
                   G=\sum_{a+2b\ge2} M_{ab}\widehat K_s(a,b). \tag{6}
$$

## 3. Extracting the first two relevant orders

For fixed $s$, (5) has order $O(m^{-e})$ with $e=2a+3b-1$. Its leading coefficient is $(-1)^{a+b}(2b)!/(2^r b!)$ from $j=0$. For $r=2,3$ the cancellations above give these refinements.

| $(a,b)$ | $e$ | $n$ | $m^{e+n}\widehat K_s$ up to $O(m^{-1})$ |
|---|---:|---:|---:|
| $(0,1)$ | 2 | 3 | $-3\binom{s-2}2/2$ |
| $(2,0)$ | 3 | 2 | $0$ |
| $(1,1)$ | 4 | 1 | $0$ |
| $(3,0)$ | 5 | 1 | $(s-3)/8$ |

Here is a short exact way to verify the expansions. Put $x=1/m$ and extract coefficients through order $n$ after multiplying by $m^e$. In (5) replace every falling factorial $(m-c)_l$ by $\prod_{i=0}^{l-1}(1-(c+i)x)$, replace $m-s+1$ by $1-(s-1)x$, and multiply term $j$ by $x^j$. Retain $j\le n$. For each coefficient of order $u$ the result is a polynomial in $h=s-r$ of degree at most $2u$. Indeed the coefficient at order $v$ in the logarithm of each product is a sum of $v$th powers divided by $-v$, of degree at most $v+1$ in $h$. Exponentiation gives degree at most $2v$, and $\binom hj$ contributes degree $j$ at order at least $j$. For $h<j$ use the zero binomial factor. The prescribed subtraction is polynomial too.

For reproducibility the following are the resulting coefficients at order $n$ for $h=0,\ldots,2n$ in the four rows of the table. At every one of these points all lower coefficients after subtraction are zero.

$$
 (0,0,-3/2,-9/2,-9,-15,-45/2),\quad
 (0,0,0,0,0),\quad (0,0,0),\quad (0,1/8,1/4).
$$

These small polynomial products, also implemented in the function cert in joint.py, suffice by interpolation. This verifies the table for every $s$.

The only terms contributing to $m^5G$ are $(0,1)$ and $(0,2)$. These have

$$
 M_{01}=4\sum_{i<j}\delta_{ij},\qquad
 M_{02}=\sum_{|L|=4}(12h_L+16P_L),
$$

where $h_L$ counts colors having exactly one minority sign on $L$. Indeed $c_{ij}=4\delta_{ij}$ and $c_L=12h_L$. The other terms with four singletons are products on disjoint pairs. The leading coefficient of $K_s(0,2)$ is $3/4$. On each four-set $2\sum_{i<j\in L}\delta_{ij}=3h_L+4q_L$ by counting disagreements color by color. This proves (1).

### Why the defect is quantitatively positive

On a fixed four-set let $h_i$ count colors with the minority at $i$, $h=\sum_i h_i$, and $x,y,z$ the counts of the three unoriented two-plus splits with $q=x+y+z$. Write $e_2$ for the second elementary symmetric sum. With $x$ corresponding to $ij|kl$, $2\delta_{ij}=h_i+h_j+q-x$. Thus

$$
 2P_L=e_2(h_1,h_2,h_3,h_4)+hq+q^2-e_2(x,y,z). \tag{7}
$$

Balance makes $h$ even by counting all positive entries. If $q=0$ the claim is immediate, with zero precisely when at most one index has any minority colors. If $h\ge2$ and $q\ge1$, use $e_2(x,y,z)\le q^2/3$ to obtain $P_L\ge q+q^2/3\ge4q/3$. If $h=0$, the three split words up to reversal together with the constant word are mutually orthogonal. Balance forces each word to occur as often as its negative. Hence $x,y,z$ are even. For $q\ge4$ one gets $P_L\ge q^2/3\ge4q/3$. For $q=2$ one gets $P_L=q$ and exactly two types at distance one.

If the full table has three distinct row types, choose representatives and any fourth row. This four-set has positive defect. With exactly two types each occurring at least twice, choose two of each to test their distance. This proves the stated global classification. To verify exact vanishing with one outlier, place the outlier first and complete from the repeated cut. Its first edge produces an imbalance of magnitude one in the repeated cut with probability $2\delta(m-\delta)/m^2$. The ratio of the imbalanced to balanced completion counts is $(m-1)_{s-1}^{-2}(m-2)_{s-1}(m)_{s-1}$, giving $H_I=0$. The same holds on triples. With two types at distance one only two colors exchange sides. For type counts $a,b$, compare with identical cuts. Assignments using zero or one exceptional color have unchanged total counts. With both exceptional colors used, opposite-signed slots on different types lose $2ab(m-1)_{s-1}^2$ assignments. Same-signed slots on different types gain $2ab(m-1)_{s-2}(m-1)_s$. All remaining counts agree. Hence the fractional loss is $2ab/[m^2(m-s+1)]$, giving $H_I=0$ and likewise for triples.

## 4. Curvature and the graph of triples

A pair-preserving direction changes only factors with $|T|\ge3$ in (4). The centered difference annihilates terms involving fewer than two changed factors. For a surviving product with total $d$ degree $l=2a+2b$, the uncorrected kernel has order $m^{-(l+b-1)}$. Odd $l$ cannot contribute. For (2) the only relevant degree is six, using two triples. The same triple twice has weight $\widehat K_s(3,0)$ with leading term $(s-3)/(8m^6)$. Two distinct triples sharing a pair give $K_s(2,1)$ with leading term $-1/(8m^6)$. Less overlap gives smaller order. Since $c_T$ changes by $4t_T$ and a repeated triple has factorial divisor two, this gives

$$
 \lim m^6 D_u^2G/2=(s-3)\sum_T t_T^2
       -2\sum_{\{T,U\}:\ |T\cap U|=2}t_Tt_U .
$$

The sum is over unordered pairs of distinct triples. This equals (2). For (3) the lowest degree is $2k$, and only two copies of the same $k$-set have $b=0$. Since $k\ge4$ there is no gap subtraction at this support. The leading term of $K_s(k,0)$ gives the answer.

In graph terms the matrix in (2) is $(s-3)I$ minus the adjacency matrix of the Johnson graph of triples. Its negative directions need not have nonzero average. For an elementary derivation, $BB^{\mathsf T}$ on pairs equals $(s-4)I+C^{\mathsf T}C$, where $C$ is the vertex-versus-pair incidence matrix. Since $CC^{\mathsf T}=(s-2)I+\mathbf1\mathbf1^{\mathsf T}$, the eigenvalues of $sI-B^{\mathsf T}B$ on triples are

| Space | Eigenvalue |
|---|---:|
| Constants | $-2(s-3)$ |
| $t_T=\sum_{i\in T}v_i$ with $\sum_i v_i=0$ | $6-s$ |
| $B^{\mathsf T}\ker C$ | $4$ |
| $\ker B$ | $s$ |

Only nonzero spaces count. The second space is negative for $s\ge7$ even though its elements sum to zero. These directions can be realized integrally on sufficiently rich fixed supports by summing triple sign characters. For a sparse table the available directions must also satisfy the support constraints.

## 5. Verification and limits

Run from the extracted directory containing this note.

~~~bash
out=$(mktemp -d)
printf '%s\n' "$out"
python3 joint.py > "$out/joint.json"
cmp joint.json "$out/joint.json"
~~~

The script has no random input. It verifies the 18 interpolation evaluations, compares (6) against direct slot counts on 36 cyclic test inputs and also checks 27 three-table entries from the minority construction. It evaluates 54 parameter choices with $s=4,\dots,12$, symmetric unit minority counts and six values of $m$ starting at $2s-2$. The 12-color case $s=4,m=6$ gives an increase. The other 53 give decreases. This finite grid does not prove the exact crossover for arbitrary $s$.

The private-color expansion used for these last examples starts with the two majority groups of sizes $m+2z,m-2z$. A positive-majority color special to row $i$ replaces its factor $1+P+D$ by that factor plus $x_{i,-}-x_{i,+}$. A negative-majority color adds the opposite correction to $1+P-D$. Select zero, one or two corrections at each row. For $a$ and $b$ special colors of the two kinds, the two-correction weights are $-a(a-1)$, $2ab$ and $-b(b-1)$ according to the number of negative-majority colors used. Track the total number of corrections, the number from the negative group, and the number of positive slots filled by corrections. Complete all remaining slots by falling factorials in the two remaining group sizes.

Two tempting extrapolations fail. Ignoring square terms when factoring the logarithm gives an erroneous exact count, corrected in (4). The sign of a limit need not hold at the smallest feasible size, as seen at 12 colors. All general limits above hold for fixed input data. They give no uniform threshold for simultaneously varying $s$, support and multiplicities.
