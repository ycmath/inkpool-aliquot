# Joint local bounds for all five supports

Consider any of the five nine-coordinate equality types classified in R14, including all coordinate permutations and sign changes. Write $\rho$ for the law, $B$ for its 16 even centers of mass $2/128$ and $O$ for its 96 odd words of mass $1/128$. We orient the signs to put the centers on the even side. The complement $A$ of $B\cup O$ has 400 words. Write $\bar x=-x$.

Let $\nu$ be any law on nine signs uniform on every four, $a=(\nu(x))_{x\in A}$ and $\xi=\sum a_x$. Then

* For $0<\xi\le4/25$ we have $V_5(\nu)<9/4$. At $\xi=0$ one necessarily has $\nu=\rho$.
* If $\xi\le1/8$, every ten-sign extension uniform on every four satisfies
  $$V_5(X,W)\le4-\frac{19439}{256000}=3.92406640625.$$

Neither assertion requires a common denominator. The core argument uses exact rational nonnegative matrices of order 400. Verification takes one invocation of `python3 verify_local.py` with assertions enabled. The five outputs are the minimum residuals in (6). The checks for a representative transport under all coordinate permutations and flips by symmetry. The number of types is an input from the preceding classification. The verifier also checks the hypotheses on each representative and the five distinct invariant pairs (number of half-magnitude products, number of pairs meeting in two positions).

## The common linear transfer

Use the unnormalized transform $\widehat r(S)=\sum_x r(x)\chi_S(x)$, with $\chi_S(x)=\prod_{i\in S}x_i$. Write $H_j$ for the matrix of characters of degree $j$ and $H_{\le j}$ for degrees up to $j$, including 0. Let $\eta=\nu-\rho$ and $q(x)=\nu(x)\mathbb E[W\mid X=x]$. Then $H_{\le4}\eta=0$, $H_{\le3}q=0$, $|q|\le\nu$ and
$$V_5(X,W)=V_5(\nu)+\|H_4 q\|^2.$$

For any signed mass $r$ annihilating degrees up to three, and $b\in B$, we have $\sum_x p(d(b,x))r(x)=0$ with $p(t)=(t-3)(t-5)(t-7)$, because Hamming distance from a fixed word is affine in the signs. Terms on $O$ vanish. With $P_{bc}=p(d(b,c))$, put
$$Z=(-P)^{-1}(p(d(b,x)))_{b\in B,\ x\in A}.$$
The center formula is $r_B=Zr_A$. The inverse equals $(64I+K)/7680$ for $K_{bc}=10-2d(b,c)$, verified by multiplication. Thus $r_{\rm even}=Er_A$ where $E$ places $Zr_A$ on $B$ and copies the outside even entries. We regard this as a vector on the full cube zero on the odd side.

On either parity half $H_{\le4}$ has orthogonal columns of squared norm 256. Indeed each pair of complementary characters has exactly one of degree at most four, and the two characters are proportional on a fixed parity. Consequently
$$
\eta_{\rm even}=Ea,\qquad
\eta_{\rm odd}=-\tfrac1{256}(H_{\le4}^{\mathsf T}H_{\le4} E)_{\rm odd}a,\qquad
\|\eta_{\rm odd}\|=\|\eta_{\rm even}\| .
$$
Restriction of the middle equality to $A_{\rm odd}$ yields
$$
 Ma=0,\qquad M= -\tfrac1{256}(H_{\le4}^{\mathsf T}H_{\le4} E)_{A_{\rm odd}}-I_{A_{\rm odd},A}. \tag{1}
$$
In particular $a=0$ forces $\eta=0$. For $j=5,7$, define $N_j=2H_j E$. The complementary degrees are at most four, so $H_j\eta=N_ja$.

## Nine signs

Put $f=H_5^{\mathsf T} H_5\rho$, and $P_9(x)=\prod_{i=1}^9 x_i$. The function $9/2+(P_9-2)f$ vanishes on $B\cup O$ and has values $C_x\in\{4,6,18\}$ on $A$, checked directly. Since $P_9f$ has pure degree four, expanding the square gives
$$
 V_5(\nu)=9/4-C^{\mathsf T}a+a^{\mathsf T}Q_9a,\qquad Q_9=N_5^{\mathsf T}N_5. \tag{2}
$$

## Ten signs and a cancellation

For each antipodal pair use the odd member as its label. Orthogonality for even products and for odd products gives
$$
 V_5(\nu)+V_7(\nu)+V_9(\nu)=256\sum_{x\ {\rm odd}}(\nu(x)-\nu(\bar x))^2,\quad
 \|H_4 q\|^2\le256\sum_{x\ {\rm odd}}(q(x)+q(\bar x))^2.
$$
For pairs without a center, add these expressions pair by pair. Bounding the second square by $(\nu(x)+\nu(\bar x))^2$ cancels the mixed term, leaving $2(\nu(x)^2+\nu(\bar x)^2)$. For the 16 pairs through $B$, use $U$ given by $(Us)_b=s_{\bar b}$ on vectors on $A$. All $\bar b$ lie outside. The two squares on these pairs sum to
$$
 \left\|\tfrac1{64}{\bf1}+(Z-U)a\right\|^2 + \|(Z+U)q_A\|^2 .
$$
Put $G=Z+U$. The second square is at most $a^{\mathsf T}|G^{\mathsf T}G|a$ by $|q_A|\le a$, with entrywise absolute value. In comparison with twice the original mass squares on all pairs, the net quadratic correction on the center pairs is therefore
$$
 |G^{\mathsf T}G|-G^{\mathsf T}G=2(-G^{\mathsf T}G)_+
$$
entrywise. This retains cancellation along the same signed directions. The constant term before subtracting $V_9$ is 4. The linear term from pairs through $B$ is $8{\bf1}^{\mathsf T}(Z-U)a$, and from the rest $8\sum_{x\in O}\eta(x)$. Together these equal $-8\xi-8{\bf1}^{\mathsf T}Ua$.

Let $F=E^{\mathsf T}{\bf1}$ and $D=8{\bf1}+8 U^{\mathsf T}{\bf1}-2F$. The top energy is $V_9(\nu)=(-1/2+2F^{\mathsf T}a)^2$ and $V_7(\nu)=\|N_7a\|^2$ since $H_7\rho=0$. For any $0\le t\le1$ we may subtract $t V_7$ as well as $V_9$. Thus
$$
 \begin{aligned}
 V_5(X,W)&\le15/4-D^{\mathsf T}a+a^{\mathsf T}Q_{10}a,\\
 Q_{10}&=1024 E^{\mathsf T}E+512(-G^{\mathsf T}G)_+-4FF^{\mathsf T}-tN_7^{\mathsf T}N_7 . \tag{3}
 \end{aligned}
$$
We use $t=1$ for type 3, and $t=0$ for the four others. The checker verifies $D_x\ge6$ in every case.

## Turning the linear equations into a bound on every pair

With $\mathrm{sym}(L)=(L+L^{\mathsf T})/2$, put
$$
 T_9=Q_9-\tfrac{25}4\mathrm{sym}(C{\bf1}^{\mathsf T}),\qquad
 T_{10}=Q_{10}-8\mathrm{sym}(D{\bf1}^{\mathsf T})-16{\bf1}{\bf1}^{\mathsf T}. \tag{4}
$$
For either matrix, any $400\times160$ real $R$ obeys
$$
 a^{\mathsf T}\mathrm{sym}(RM)a=0 \tag{5}
$$
by (1). For each type the file of rational certificates gives two such matrices satisfying the following inequalities entry by entry:
$$
 \mathrm{sym}(R_jM)-T_j \ \ge\ \epsilon_j {\bf1}{\bf1}^{\mathsf T},\quad
 \epsilon_9=2991/8000,\qquad \epsilon_{10}=19439/4000. \tag{6}
$$
Since $a\ge0$, (2) and (3) now imply
$$
\begin{aligned}
V_5(\nu)&\le9/4-(1-25\xi/4)C^{\mathsf T}a-\epsilon_9\xi^2,\\
V_5(X,W)&\le15/4-(1-8\xi)D^{\mathsf T}a+(16-\epsilon_{10})\xi^2.
\end{aligned}
$$
On the stated intervals the linear losses can simply be discarded. This proves both assertions.

## Details for reproducing (6)

Signs are indexed by the integers 0 through 511 with set bits negative. The ordering of A is its even words in increasing order followed by its odd words in increasing order. The columns of R use the latter order. Each entry of C9 or C10 in the compressed JSON is 100 times the corresponding entry of $R_j$. The checker forms $80Z$, $80E$, $80F$, $80G$, $20480 M$, $80N_j$ and $6400 T_j$ as integers. In particular if $Y=(100R_j)(20480M)$, it tests the minimum entry of $Y+Y^{\mathsf T}-640(6400 T_j)$ divided by $640\cdot6400$. Optional NumPy multiplication uses a prior integer upper bound on the sum of absolute products. The pure Python fallback uses arbitrary precision. No random seed is involved.

The discovery LP maximized a common entrywise lower bound in (6) with orbit compression under the automorphisms of B, using SciPy HiGHS IPM on floating point inputs. Rounding to hundredths left strict slack. Verification uses neither orbit compression nor floating point arithmetic. Without the seventh-degree subtraction at type 3 the exploratory LP at radius 1/8 missed the target by about 2.65 in the opposite direction. The negative square can be retained exactly because the same transfer gives its coefficients. This failure is about the proposed inequality, not an example violating the claimed energy bound.

