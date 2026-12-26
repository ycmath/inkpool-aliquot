# One observed failure rate and a hidden previous rule

Use the balanced-cut model of R11. Every law is uniform on any four coordinates, equivalently all nonempty products of at most four signs have zero expectation. The kernel masses below refer to unnormalized operations. All observation errors mentioned are bounded additive errors on rates, with no sampling assumption.

## Five anonymous worlds

Let $T=\{0,1,2,3,4\}$, $O=\{5,6,7,8\}$, $R_i=O\cup\{i\}$ for an unknown $i\in T$. The old product is $R_i+$ and the desired new one is $T+$. The old rule can report its violation rate without disclosing its label. Permuting $T$ maps any world to any other. Invariant observations and permutation-equivariant actions with independent resets give identical histories on permuted inputs.

A blind probe keeps every $T+$ word intact. It replaces each $T-$ word $x$ by $xz$ with masses $K(z)\ge0$ supported on $T-$, then normalizes. Put $q=\sum K$, $d_i=\sum_{R_i-}K$. If $u=\Pr(T-)$ is known, the reported violation rate of $R_i$ is
$$
p_i=\frac{u d_i}{1+(q-1)u}.
$$
If $u=0$ there is nothing to correct. To preserve four-wise uniformity for every unrestricted four-wise input, R11 gives the exact condition
$$
\widehat K(A)=1,\quad A\in\mathcal C=\{A:1\le|A|\le4,\ |A\triangle T|>4\}.
$$
The raw output coefficient changes by $(\widehat K(A)-1)(v_A-v_{A\triangle T})/2$, where $v_A$ is the input product mean. A required coefficient is exposed by density $1+\chi_{A\triangle T}$ relative to uniform. Here $\mathcal C$ means size 1 through 4 with at most as many positions in $T$ as in $O$.

## A least-mass probe with optimal spacing

Write $x,y$ for singleton and unordered pair averages over $T$, $b$ for the pair average on $O$ and $D=\chi_O$. On $T-$,
$$
 (5x+10y-3)b-D\le1.
$$
The first factor takes values $2,-6,2$ for one, three or five negative positions. If $D=-1$ then $b=0$, otherwise $b=1$ or $-1/3$. Integrating gives $q\ge11$ since the left integral equals $5+10-3-1$.

For distinct $i,j$ put $e=z_i$, $f=z_j$ and let $S,P$ be the sums of the three remaining singletons and their three pair products. Define
$$
 H=(-3+3e+S-f+P+ef+2fS)/2 .
$$
On $T-$ the values of $H$ lie in $\{1,-3\}$ when $e=f$, equal zero for $(e,f)=(1,-1)$, and equal $2$ or $-6$ for $(-1,1)$. Thus $H b\le1-(e-f)D/2$. All terms of $Hb$ belong to $\mathcal C$, so
$$
 6\le q-(d_j-d_i).
$$
The smallest adjacent spacing among five sorted damages is at most $(q-6)/4$.

The following kernel attains both bounds. Counts refer to the number of negative positions. Within each count on a block choose positions uniformly.

- Mass 6. Choose $T$ uniformly among the 16 odd words. At counts 1, 3, 5 respectively choose $O$ counts by the following laws. At count 1 use 0 with probability $5/6$ and 4 otherwise. At count 3 use 2. At count 5 use 0 with probability $1/6$ and 4 otherwise.
- Mass 5. Choose $O$ uniformly odd, independently of the negative positions of $T$. Choose those positions as $\{0\},\{0,1,2\},\{0,1,3\}$ with probabilities $1/4,1/2,1/4$.

For the first component the conditional outside expectations of size 1 and 3 products are $(2/3,0,-2/3)$ at the three counts. Those of size 2 are $(1,-1/3,1)$ and size 4 always gives 1. Averaging over the odd words gives raw coefficient 1 at every required product other than $O$, which gives 6. The second component contributes zero except at $O$, where it gives $-5$. The first gives $d_i=3$ for all $i$ and the second adds $5i/4$. Thus
$$
 (d_0,d_1,d_2,d_3,d_4)=(3,17/4,11/2,27/4,8).
$$
At $u=1/2$ the reported rates are $1/4,17/48,11/24,9/16,2/3$.

For every $q\ge11$, add mass $q-11$ with the following law to retain optimal spacing. Choose $W=(1,W_1,W_2,W_3,-1)$ with independent middle signs of respective means $1/2,0,-1/2$. Put $D=W_1W_2W_3$, $z_T=DW$ and choose $z_O$ uniformly with product $D$. All required moments vanish, and the extra fraction of mass counted at $i$ equals $i/4$.

## Exact cost after an ambiguous label, with reset

Given a saved input, the final operation is one fixed kernel for the remaining candidate set $I$. It must work for the full class of four-wise inputs satisfying the actual old rule, whichever $i\in I$ is correct. This guarantee is stronger than success on the five uniform examples alone. The kernel must be supported on $T-$ and every $R_i+$ for $i\in I$. For each $i$ it must have moment 1 on
$$
 \mathcal C_i=\{A\in\mathcal C:|A\triangle T\triangle R_i|>4\}
 =\{A\in\mathcal C: |A|<4\text{ or }i\in A\}.
$$
Sufficiency follows from the raw output formula. Necessity uses density $(1+\chi_{R_i})(1+\chi_{A\triangle T})$.

For a singleton, $z_i=D$. Let $s,t$ be the singleton and triple averages on $O$, and $a$ the singleton average on the free part $T\setminus I$. The pointwise bound
$$
 -(s+t)/2-b+2as+4ab\le1
$$
integrates to $q\ge4$. For $D=-1$, $b=0,t=-s,|s|=1/2$ and $|a|\le1$. For $D=1$, $a=\pm1/2$, and $(s,b)=(\pm1,1)$ or $(0,-1/3)$. The witness assigns masses $1/2,5/4,1/4,3/2,1/2$ to counts $(0,1),(1,0),(1,4),(3,2),(4,3)$ in $(T\setminus I,O)$, respectively.

For a pair $I=\{i,j\}$ both shared positions equal $D$. The three free positions have negative product, so $a=1/3$ or $-1$. Then
$$
 -t+3a(s+b)\le1
$$
by the same list of outside counts. Integration gives $q\ge5$. The witness uses masses $3/2,3,1/2$ on counts $(1,0),(3,2),(3,4)$ respectively.

For three distinct candidates $i,j,k$ write the remaining two positions as $d,e$. Choose $u',v'$ distinct in $O$. Then $A=\{k,d,u',v'\}\in\mathcal C_k$ and $B=\{e,u',v'\}\in\mathcal C_i$ but $A\triangle B=T\triangle R_i\triangle R_j$. Their signs must be opposite on the required support, contradicting that both moments equal 1. Thus larger sets are impossible. At least three final actions are needed to cover five labels at mass cap 5, and five for a cap in $[4,5)$. The witnesses attain these counts.

## One noisy rate and the value of a saved copy

Fix the mass $q\ge11$ of one blind probe. Put
$$
 h=\frac{(q-6)u}{4(1+(q-1)u)},\qquad 0<u<1.
$$
Suppose the additive error in $p_i$ is at most $\epsilon$. A saved original is available. The final kernel must be certified for the full class of each label consistent with the observation. Its optimal worst-case mass is

| Measurement error | Final mass |
|---|---:|
| $0\le\epsilon<h/2$ | 4 |
| $h/2\le\epsilon<h$ | 5 |
| $\epsilon\ge h$ | impossible |

The equally spaced probe attains these bounds. Conversely, the five true rates always have span at most $4h$. Some pair is at distance at most $h$, and one of the first three or last three sorted rates spans at most $2h$. A midpoint report gives that ambiguity. For $q=11,u=1/2$ the thresholds are $5/96$ and $5/48$.

Without a saved original, if one label is identified we can keep $T+$ and restore $R_i+$ by swapping roles in the singleton kernel above. If two labels remain, a common positive continuation, even an arbitrary nonnegative linear map followed by normalization, cannot always succeed. Take initial density $(1+\chi_{R_i})(1+(1-2u)\chi_T)$ in world $i$. Probe output has the entire $T+$ half as support. Indeed $d_i>0$ by R11, the accepted portion has positive mass and translation preserves uniformity within each signed slice. Two ambiguous labels yield identical supports after any common positive continuation. Success would force $\chi_{\{i,j\}}=1$ on that support, impossible under pairwise uniformity. The no-reset threshold is $h/2$, half the reset threshold. This argument assumes no further observations and a common continuation depending only on the first report.

## Sharp residual error when two worlds remain

For these two initial laws let $p_i,p_j$ be their postprobe rates, in $(0,1)$. Densities on the $T+$ half relative to uniform are $1+(1-2p_l)\chi_{R_l}$ in world $l$. Write $r_l=\max(p_l,1-p_l)/\min(p_l,1-p_l)$. Among common nonnegative linear maps followed by normalization that restore $T+$ and four-wise uniformity on these two laws, the least worst-case residual violation of the true old rule equals
$$
 \frac{1}{2(1+\sqrt{r_i r_j})}.
$$
Indeed, let $E$ be the event $(R_i+,R_j-)$ and $F$ the reverse. Their total probability is $1/2$ in either output, because the two-position product has mean zero. The product of odds $\nu_i(E)/\nu_i(F)$ times $\nu_j(F)/\nu_j(E)$ is at most $r_i r_j$. Before normalization each ratio of the two output masses on a fixed event is a weighted average of input likelihood ratios. The input maximum divided by the minimum is $r_i r_j$, and the normalization factors cancel. A zero denominator means the event vanishes in both outputs and one error is at least $1/2$. Otherwise one odds ratio is at most $\sqrt{r_i r_j}$, giving the claimed bound.

To attain it, choose two disjoint input cells where the likelihood ratio takes its maximum and minimum respectively. If constant, choose any two distinct cells. The first emits equal masses uniformly into $E$ and the double-positive cell, all within $T+$. The second emits equally into $F$ and the double-positive cell. Other inputs emit zero mass. Choose the positive relative weights of these actions so that the two odds are equal to $\sqrt{r_i r_j}$, possible since their product is constant and one increases while the other decreases. Both outputs are four-wise uniform because the only low products in the span of $T,R_i,R_j$ are $R_i\triangle R_j$ and $T\triangle R_i\triangle R_j$. Their values cancel between the double-positive and opposite-sign cells. This sharp statement allows discarding some input cells and addresses two specified laws, separately from full-class kernel design.

## Replay

Run python3 active.py with standard Python 3.10 or later and assertions enabled. It checks all 512 shifts, all required coefficients and dual inequalities, singleton and pair prescriptions, each triple obstruction and 30 complete histogram tests. Output is a JSON line. The likelihood and measurement bounds above are analytic arguments. No optimizer is required.
