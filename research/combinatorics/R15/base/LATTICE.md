# Beyond the first denominator

**Theorem.** For any real law on nine or ten signs uniform on every four, represented by a multiset of size $N<192$, one has $V_5\le9/4$ and $V_5\le4$, respectively. In either case equality requires $N=128$. The inequalities at $N=144,160,176$ are strict.

We use the notation and the first-denominator result in ETF.md. The remaining possible sizes are $N=144,160,176$, by $16\mid N$. Denote the multiplicity on the folded cube by $p$ with $\sum p=N$ and let $D=2^n p/N$ be the lifted density. All nonempty even monomials of lifted order $i$ correspond to order $i$ or $i-1$ in the original signs, according to whether the reference is absent or present. Thus $L_i=V_i+V_{i-1}$ with missing levels set to zero.

## 1. Two budget identities and the arithmetic of moments

Write $R=E D(Y^{(r)})$ for the expected density at the word obtained by changing only the reference sign. This is the original antipodal collision term. Let $z=E AD(Y)$, where $A$ sums over the lifted one-bit neighbors. Both $R,z$ are nonnegative. Since $R=1+\sum_{j\ge5}(-1)^jV_j$, combining with the adjacency formula in ETF.md gives
$$
\begin{array}{ll}
 n=9:&4(3-V_5)= z+2R+8V_7+4V_8+12V_9,\\
 n=10:&2(6-V_5)=z+R+4L_8+8L_{10}+2V_7+2V_9.
\end{array} \tag{1}
$$

Put $k=N/16$. For any original product of size $j\ge5$ its sum over the multiset is congruent modulo 32 to $N\binom{j-1}{4}$. Indeed expand each sign as one minus twice a zero-one indicator. Terms using at least five indicators vanish modulo 32, and terms of degree $i\le4$ contribute $N(-1)^i\binom ji$. Consequently every scaled mean $k v_T$ is integral, odd for odd $k$ at levels 5 through 8, and even at levels 9 and 10. For $N=160$ all means are integral multiples of $1/5$.

For odd $k=9,11$, (1) immediately gives $V_5\le6-375/k^2<4$ in ten signs via $L_8\ge165/k^2$ and $V_7\ge45/k^2$. In nine signs $V_5\le3-81/k^2$, which suffices at $k=9$.

## 2. Nine signs, 176 entries

If $V_5\ge9/4$, the integer $121V_5$ lies between 273 and 282 and is congruent to $\binom95=126$ modulo 8. Hence it is 278. In (1) the slack after subtracting the minimal order-seven and order-eight terms is 16 in units of $1/121$. A single increase of an odd square above 1 costs at least 32, and a nonzero even order-nine numerator costs at least 48. Therefore $121V_7=36$, $121V_8=9$, $V_9=0$, and $121 z\le16$.

Write $H=11F_8$. Different lifted eight-products have symmetric differences of size 2 or 4 and are orthogonal under the lifted law. Thus $EH=45/11$, $EH^2=45$. The pointwise equation
$$
 (A+2I)p=(33-H)/8
$$
follows from $D=(32/11)p$ and the Fourier multipliers. In particular $H\equiv1\pmod8$. For such integers, $(H-1)(H-17)$ is negative only at 9, with value $-64$. At an occupied entry with $H=9$, $(A+2I)p=3$, forcing $Ap\ge1$. Taking expectations gives
$$
 45\ge 18\cdot45/11-17-64 E Ap.
$$
This contradicts $E Ap=11z/32\le1/22$.

## 3. Nine signs, 160 entries

First $p\le2$. For any original word, the Hamming distance $d$ to a sample from the law has the same expectations for all quartics as $\operatorname{Bin}(9,1/2)$. The nonnegative integer-distance test
$$
 (d-3)(d-4)(d-6)(d-7)
$$
has uniform mean $1/56$ times its value at zero, proving the assertion since $160/56<3$.

Use the ten-fold parity $\pi$, and write
$$
 H=5F_8+2c\pi=\pi\left(\sum_{i<j}b_{ij}Y_iY_j+2c\right),
 \qquad c=5a_{[10]},\qquad V=\sum b_{ij}^2 .
$$
All coefficients $b_{ij},c$ are integers. Since $D=(16/5)p$,
$$
 (A+2I)p=(15-H)/4.
$$
Thus $H\equiv-1\pmod4$. Multiply by $\pi$ and compare at two words differing only at coordinate $i$. This gives an odd sum of the incident $b_{ij}$ at every vertex. Write $d_i=\sum_{j\ne i} b_{ij}^2$. These ten degrees are odd, hence $V\ge5$. The reference $r$ must be **present** in the lifted eight-mask of an original seven-product, so it is **absent** from the complementary edge. This gives $25V_7=V-d_r$. Since $2V-d_r\ge9$, we have $25V_7\ge\max(0,9-V)$.

Orthogonality through order four gives $EH=(V+2c^2)/5$ and $EH^2=V+4c^2$. Let $q(h)=(h-3)(h-7)/32$ and let $P_2=\Pr(p(Y)=2)$. On occupied entries $H\le7$, and a double entry requires $H\le-1$. Hence
$$
 P_2\le E q(H)= (21-V)/32.
$$
The odd energy identity in ETF.md gives
$$
 V_5\le \frac85(1+P_2)-V_7-V_9
 \le \frac85\left(1+\frac{21-V}{32}\right)-\frac{\max(0,9-V)}{25}\le \frac{56}{25}<\frac94 .
$$
Here $\sum p^2=N(1+P_2)$. The last expression decreases for $V\ge5$.

## 4. Ten signs, 160 entries

On eleven lifted signs put
$$
 W=5F_8=\pi\sum_{|T|=3}b_T\chi_T,\quad
 L=5F_{10}=\pi\sum_i c_iY_i,\quad H=W+2L,\quad
 V=\sum b_T^2,\quad C=\sum c_i^2 .
$$
All coefficients are integral. Since $D=(32/5)p$,
$$
 (I+A)p=(15-H)/8.
$$
Thus $H\equiv-1\pmod8$ and $\pi H\equiv-\pi\pmod8$. Taking the alternating finite difference on a coordinate pair divides the resulting congruence by 4 and shows that every pair is covered an odd number of times by the triples, counted with multiplicities $b_T^2$. Therefore $3V\ge55$ and $V\ge19$.

The triples avoiding the reference r contribute $25V_7=s$. Each such triple covers three pairs among the other ten points and each remaining triple covers one. Thus $V+2s\ge45$. Formula (1) now gives
$$
25V_5\le150-2V-4C-s-25V_9\le 150-2V-(45-V)/2\le99<100.
$$

## Status

Run **python3 lattice.py** for finite arithmetic checks. The congruence and incidence arguments are symbolic. No randomization or candidate search enters the proof. No bound here excludes a law whose smallest common denominator is at least 192. The obstruction $H$ was found by assigning one integer to the entire first neighbor shell instead of rounding the marginals separately.
