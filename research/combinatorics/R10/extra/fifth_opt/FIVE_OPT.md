# The unique eventual minimizer on five rows

## Statement and scope

Write $I=[5]$, $\mu_S=\tfrac12\sum_c\prod_{i\in S}a_i(c)$, where the five rows are balanced signs on $2m$ colors. As in the main note, $R_I=m^2(m)_3 G_I/W_I$. Write $J=(m)_5 K_I$ for the fifth difference, so that
$$
 G_I=\sum_{|Q|=4}G_Q+\frac{J}{(m)_4(m)_5}.
$$
Restrict first to lists whose five quartets all attain the four-row minimum. Then every absolute pair moment is $m\bmod 2$, all quartet weights are equal, and both $W_I$ and the sum of quartet remainders are fixed. Thus minimizing $R_I$ reduces to minimizing $J$.

**Result.** For $m\ge18$ in this restricted class there is exactly one minimizing histogram up to row reversals. By the fixed-row reduction of the main note this gives the unrestricted nonexceptional minimizer for all sufficiently large $m$. The cutoff 18 is only for the restricted comparison.

In a suitable orientation every moment depends only on the size of its index set. For sizes $0,1,2,3,4,5$ the moments are respectively $m,0,p,z,w,m-d$. The final four columns give the coefficients in
$$
 4J_{\min}=17m^5-180m^4+A m^3+B m^2+C m+D .
$$

| $m\bmod8$ | $p$ | $z$ | $w$ | $d$ | $A$ | $B$ | $C$ | $D$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|0|0|0|0|630|−504|0|0|
|1|1|0|1|1|640|−524|−237|284|
|2|0|−2|−2|6|630|−424|−552|−9504|
|3|−1|0|3|11|640|−484|1563|−20732|
|4|0|0|4|12|630|−504|2016|−26496|
|5|1|0|−3|5|640|−524|−525|−3172|
|6|0|−2|2|2|630|−424|−1704|864|
|7|−1|0|−1|15|640|−484|2715|−32828|

## Why only one endpoint matters

Let $p_{ij}=\mu_{ij}$, $z_{ij}=\mu_{I\setminus\{i,j\}}$, $w_i=\mu_{I\setminus\{i\}}$, and $v=\mu_I$. For odd $m$, the quartet rule fixes every triangle sign product to $\sigma=(-1)^{(m-1)/2}$, so orienting the edges incident to row one to have sign $\sigma$ makes every $p_{ij}=\sigma$. For even $m$ all $p_{ij}=0$. The quartet rule gives $z_{ij}=0$ except in residues 2 and 6, where each is $\pm2$. Each $w_i$ is the nearest-to-zero representative of
$$
 -m-6p-\sum_{j\ne i}z_{ij}\pmod8
$$
with either sign at magnitude four. In residue 5 both $-3$ and $5$ are allowed.

For a sign word $x$ let $\chi_S(x)=\prod_{i\in S}x_i$, $q=\chi_I(x)$ and $H(x)=\sum_{2\le|S|\le4}\mu_S\chi_S(x)$. Inverting the sign moments gives multiplicity
$$
 N(x)=\frac{m+H(x)+qv}{16}.
$$
Set $d=-\min_{q=-1}H$, $e=-\min_{q=1}H$. The permitted interval is $-m+e\le v\le m-d$. At its upper endpoint one numerator vanishes. Two neighboring words have numerator sum divisible by 16, since their sum is twice the numerator of a four-row marginal with denominator eight. Connectivity makes every numerator divisible by 16. Thus the endpoint is available whenever the interval is nonempty. For the eight displayed winners the values of $e$ in order are $0,1,30,11,12,5,10,15$, so $d+e\le36$.

The cycle expansion in the fifth-difference note gives the entire dependence on $v$ as
$$
 -36v^2+12v\sum_{i<j}p_{ij}z_{ij}=-36v^2.
$$
For example, two cycles covering all five rows once each give the quadratic coefficient $-2^4(4!)^2 2^2/4^5=-36$. The only remaining possibility with a full cycle uses two disjoint complementary cycles of lengths two and three. Their contribution vanishes here. Reversing all five rows if necessary makes $v\ge0$ while preserving the allowed lower moments as a family. Hence every minimizer has $v=m-d\ge0$. There is no further congruence choice modulo 16.

## Comparing endpoints by hand

In residues 0, 1, 3 and 7 the lower moments are already forced. In residue 4 an even number of row reversals can make all $w_i$ equal to their common magnitude times the product of their signs. The alternatives $+4,-4$ have $d=12,20$, respectively. Only the square of $v$ distinguishes them, favoring $+4$ when both are available.

In residue 5 let $h$ count the entries $w_i=5$. Up to a term independent of $h$, the objective is
$$
 -36(m-d)^2 + 9m\sum_i w_i -(9m/2+18)\sum_i w_i^2
       +9\sum_{i<j}w_iw_j
 = -36(m-d)^2 +288h(h-5)+\text{constant}.
$$
For $h=0,1,2,3,4,5$ the values of $d$ are $5,13,21,13,21,13$. Indeed, maximize $\sum_i w_i x_i-((\sum_i x_i)^2-5)/2$ over one, three or five negative signs, assigning the negatives to the smallest entries first. Any nonzero $h$ loses at least $36[(m-5)^2-(m-13)^2]$ in the square term when feasible, more than the possible saving of 1728.

For residues 2 and 6 put $b=-2,+2$, respectively. Make a graph on the five rows with edge $ij$ when $z_{ij}=2$. Then $w_i=b(-1)^{\deg(i)}$. Reverse the rows of odd degree. Their number is even, so $v$ is unchanged and all $w_i$ become $b$. The resulting graph has even degrees. Up to relabeling it is empty, a cycle of length three, four or five, or a complement of one of these. Indeed, maximum degree two gives the first list, and degree four implies no isolated vertex, so the complement has maximum degree two.

Put $T=\sum_{e\cap f=\varnothing}z_e z_f/4$ over unordered edge pairs of the complete graph, including absent edges with negative sign. The variable part of $J$ is
$$
 -36(m-d)^2+24 b T .
$$
The table follows from $d=\max_{q=-1}(\sum_{i<j}z_{ij}x_ix_j+b\sum_i x_i)$, using just 16 words per graph.

| Positive edges | $T$ | $d$ for $b=-2$ | $d$ for $b=2$ |
|---|---:|---:|---:|
| None |15|6|2|
| Triangle |−3|18|14|
| Four-cycle |−1|6|18|
| Five-cycle |5|10|6|
| Complement of four-cycle |−1|14|10|
| Complement of triangle |−3|18|14|
| All |15|30|10|

For $b=-2$ the empty graph minimizes both costs, and uniquely minimizes their sum. For $b=2$ every other graph loses at least $36[(m-2)^2-(m-6)^2]$ in the square term when feasible and saves at most $48\cdot18$ elsewhere. Again the empty graph wins. This proves the table's uniqueness. In particular, in residue 2 the endpoint size alone leaves a tie between two different graphs. The term coupling two triples to a quartet resolves it.

## Exact coefficient check

Run `python3 -B classify.py | diff -u classify.out -` in this directory with Python 3.10 or later and assertions enabled. The deterministic run uses the standard library and no random seed. Its recorded output is `classify.out`.

The script generates the fifth-difference polynomial by the cycle recurrence of the fifth-difference note. It uses ordinary integer coefficients throughout and substitutes $v=m-d$ exactly. It checks every allowed assignment of $z,w$ before the even-row normalization, verifies the endpoint congruences, and verifies that every difference of endpoint polynomials from the winner has degree at most one. Every distinct score has nonnegative difference slope and positive difference at $m=\max(18,d)$ for its own endpoint deficit $d$. The tied assignments are checked to be precisely the winner's allowed even-reversal orbit. This also verifies the comparison without the graph reduction.
