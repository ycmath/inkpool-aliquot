# Nine signs at denominator 192 without a vanishing hypothesis

Use the notation in proof.md. Set $6F_{10}=c\pi$ with $c\ge0$, $6F_8=\pi\sum b_{ij}Y_iY_j$, $V=\sum b_{ij}^2$, $s=V-\sum_{j\ne r}b_{rj}^2=36V_7$, $T=\sum p^2$, $a=Ap$, $B=\sum pa$. The neighbor identity, orthogonality of the pair terms and the full product coefficient of the squared density give
$$
H\equiv2\pmod4,\quad B=864-8V-16c^2-2T,\quad144V_5\le T-4s-4c^2,
$$
$$
E H=(V+2c^2)/6,\quad E H^2=V+4c^2,\quad E\pi H=2c,\quad E\pi p=c/8.
$$
Here $E$ uses the sample. At the all-positive point the congruence implies $V$ even. Each $p\le3$ by the nonnegative polynomial $(d-3)(d-4)(d-6)(d-7)$ of original Hamming distance from that point of interest. Its mean is $1/56$ times its value at zero, by four-wise uniformity.

At occupied points $H\le18-8p$ and $H\equiv2\bmod4$. Checking $p=1,2,3$ gives two bounds
$$
 p\le 9/4-3\pi/2-(1+\pi)H/4+H^2/16+\pi p,
\qquad p\le 19/8+\pi/2-(1+\pi)H/4+H^2/32 .
$$
Taking expectations gives $T\le\min(432-120c+32c^2+4V,456-80c+8c^2-2V)$. For $c=1$ this is at most 368 since $V$ is even. For $2\le c\le6$ it is at most 328. Hence $144V_5\le364$ in these cases.

Now $c=0$. The binary function $f=p\bmod2$ on nine bits has degree at most four by proof.md, and is nonzero since 96 entries are impossible (R14 ETF.md §2, recalled below). Its weight $R$ is 32 or at least 48. To see this, in nine bits all nonzero degree-at-most-two functions have weight 128 or at least 192 by the polar form argument in proof.md. Induct over degree bounds $d=3,4$, putting $m_0=2^{9-d}$. A nonzero function of weight $m_0\le w<3m_0/2$ has differences of degree at most $d-1$ and weight at most $2w<3m_0$, so every nonzero difference has weight $2m_0$. Its periods form a subgroup of size $2^j$. Summing differences gives $w(512-w)=m_0(512-2^j)$. The only solutions in the stated interval have $w=2^j=m_0$, so the support is one coset.

Let $t$ count triples. Then $T=384-R+4t$ and $t\le2(V-4)$ by $E H^2=V$, since $H^2\ge4$ and triples have $H^2\ge36$. Moreover $p(H^2-4)\ge96 f-64pa$ pointwise. At singles the difference is $16a(a-1)$ and at triples the left side is at least 96. Thus
$$
 T\le\min(352-R+8V,\ 426-3R/4-5V/2).
$$
The congruence $\pi H\equiv2\bmod4$ compared after one sign flip gives even incident sums at all vertices. If $s=1$ the single unit edge off $r$ would force exactly two odd edges at $r$, contradicting even $V$. At $s=0$ all edges are even, and their sum is 2 modulo 4, so $V\equiv4\bmod8$.

These estimates imply $T-4s\le364$ except possibly if $R=32$ and $(V,s)$ is one of $(8,2),(8,3),(8,4),(10,2),(10,3),(12,0)$. A violation requires a triple. At the triple the distance counts $n_j$ in the folded ten-cube satisfy
$$
\sum n_j=192,\quad\sum n_j(10-2j)^2=1920,\quad\sum n_j(10-2j)^4=192\cdot280,\quad n_0+n_2+n_4=96
$$
by strength four and zero top coefficient. Therefore $n_2=36-11n_0-4n_1=3-4n_1$, so $n_1=0$. As $f$ indicates a coset, none of its points are neighbors and every single has even $a$. In the listed cases $H=10$ is impossible. For $V=8$ this follows from $\sum|b_{ij}|\le V$, and if $V=12,s=0$ all edges are even so the sum is at most six. For $V=10,s\le3$ attaining ten requires ten unit edges, at least seven touching $r$, but only six available incidences off $r$ to make the other degrees even. Every single thus has $a\ge2$. Therefore $B\ge2(R-t)$ gives $6t\le96-8V$, proving $T-4s\le364$ in all remaining cases. Consequently $V_5\le91/36$.

## Excluding 96

Six-cell counts on the lift imply all lifted six-means are multiples of $1/3$. Each eight-cell count is $K=(3/4)(1+Z)$ with $Z=P(d+\sum b'_{ij}Y_iY_j)$ for eight-product $P$, its mean $d$ and six-means $b'$. Hence $3d$ is integral. Uniform averaging gives $E_0Z=E_0Z^3=0$. If $|d|<1$, the sum of the eight neighboring densities $8-4Z-4Pd$ is nonnegative, so $K\le11/4$, hence $K\le2$. Expanding $E_0K(K-1)(K-2)=0$ gives $9(d^2+\sum(b'_{ij})^2)=5$. If $|d|=1$, every $b'$ is zero and the expression is 9. Sum over all eight-sets with $f_0$ of the latter kind. Write $L,J$ for nine times the lifted sixth and eighth energies. Then $6L+J=225+4f_0$, $J\ge9f_0$, and $EAD\ge0$ gives $2L+6J\le90$. Hence $17J+4f_0\le45$, forcing $f_0=0$, $J\le2$, contradicting $J\equiv3\bmod6$.
