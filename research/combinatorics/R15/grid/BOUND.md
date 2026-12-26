# Continuous bounds from two coupled budgets

Let $X$ be a real probability distribution on $n$ signs uniform on every set of four signs. Put $v_A=\mathbb E\chi_A(X)$ and $V_j=\sum_{|A|=j}v_A^2$ where $\chi_A$ multiplies the indicated signs. Then


$$
\boxed{M_9<5631/2000=2.8155,\qquad M_{10}<11227/2000=5.6135.}
$$

The bounds apply to arbitrary nonnegative real masses. This proof adapts R14's graph duals and partition argument with two changes. A weighted bound on $3-V_5+2V_9/5$ forces any potential counterexample to the unweighted bound to spend a definite part of the budget on $V_9$. This improves the choice of which eight coordinates to retain. For ten signs the same weighted bound forces a lower bound on $V_9$ in any near-extremal case, making the second-shell test applicable. All graph and partition checks below use integer or rational arithmetic.

## 1. A single budget controls densities and permits selection

Lift to $Y=(U,UX_1,\ldots,UX_9)$ with an independent uniform sign $U$. All odd moments vanish. All moments of sizes 1 through 5 vanish as well. The lifted density against the uniform law is

$$D=1+F_6+F_8+F_{10},\qquad F_j=\sum_{|I|=j} m_I\chi_I,\qquad m_I=\mathbb E\chi_I(Y).$$

Expectations below are under the lifted law, unless explicitly marked uniform. Thus $\mathbb E F_6=V_5+V_6$, $v=\mathbb E F_8=V_7+V_8$ and $w=\mathbb E F_{10}=V_9$. Let $Z$ sum the density over the ten one-bit neighbors of the input word. Let $A$ be the density evaluated after flipping just its reference coordinate. Then

$$Z=10-2F_6-6F_8-10F_{10},\qquad \mathbb E A=1-V_5+V_6-V_7+V_8-V_9.$$

Writing $\delta=3-V_5$ gives

$$4\delta=\mathbb E(Z+2A)+8V_7+4V_8+12V_9.$$

In particular, $v+3w+\mathbb E Z/4\le\delta$. We consider the following two targets, to be established in the order displayed. Write $B_d=\delta+(d-3)w$.

| $d$ | lower bound $\tau$ to exceed | absolute eighth moment limit $b_8$ | positive row radius $R$ |
|---|---|---|---|
| $17/5$ | $391/2000$ | $1/15$ | $61/75$ |
| $3$ | $369/2000$ | $1/20$ | $81/100$ |

For either row suppose $B_d\le\tau$ and choose the eight-set $I$ minimizing $|m_I|$. For the first row, $|m_I|\le\sqrt{v/45}<1/15$. For the second row, the already established first bound gives $w>(391-369)\cdot 5/4000=11/400$. Thus $v\le\delta-3w<102/1000$ and $|m_I|<1/20$. This is where the two proofs interact.

Normalize $y=D/6$ and put $e=(F_8+2F_{10})/3$, $h=Z/12$. Then $1-y=e+h$ and $h\ge0$. Multiplying both $F_8,F_{10}$ by the full product leaves only degree two and zero. These terms are mutually orthonormal under the lifted law by four-coordinate uniformity. Thus for each slope $-1/4\le \ell\le1/4$ take $K=\max\{4-12\ell,(16-24\ell)/d\}$, $c=K/12$. Then
$$36\mathbb E(e^2-\ell e+c h)=(4-12\ell)v+(16-24\ell)w+3c\mathbb E Z\le K B_d.\tag{1}$$

## 2. The best row conditional on a small eighth moment

Number the chosen eight positions 0 through 7. Write $a_{ij}=m_{I\setminus\{i,j\}}$, $r_i=\sum_{j\ne i}|a_{ij}|$, $\epsilon_{ij}$ for the sign of $a_{ij}$ (choose either sign at zero), and $p_i=\prod_{j\ne i}\epsilon_{ij}$. The marginal density at an eight-word $u$ is

$$1+\sum_{i<j} a_{ij}\chi_{I\setminus\{i,j\}}(u)+m_I\chi_I(u)\ge0.$$

Omitting i yields seven unsigned sixth-degree monomials whose product is 1. They take every pattern of product 1 twice as the seven-word varies, since their map has kernel the two constant words. Including the signs of the coefficients, the signed patterns have product $p_i$.

If some $p_i=-1$, take such a row. The all-negative pattern in its marginal forces $r_i\le1$.

If all $p_i=+1$, some $r_i\le R$ for the corresponding positive row radius. To verify this last claim, flip coordinates by $z_i=\epsilon_{i7}$ for $i<7$, $z_7=1$. Their product is +1, and the edge signs multiply by $z_i z_j$, so all edges at vertex 7 turn positive and row products are preserved. Every remaining vertex has even negative degree. Choose 15 edges on vertices 0 through 5 freely, then complete the edges to 6 by parity. This gives $2^{15}$ normalized graphs. Permutations followed by normalization divide them into 26 classes, checked by the adjacent transpositions in rows.py.

For each representative dual.json gives nonnegative weights $d_u$ on antipodal pairs (last bit zero) and $\lambda_i$ on rows satisfying

$$
 \sum_i\lambda_i=1,\qquad
 \sum_u d_u+b_8\left|\sum_u d_u\chi_I(u)\right|\le R,\qquad
 -\epsilon_{ij}\sum_u d_u\chi_{I\setminus\{i,j\}}(u)\ge\lambda_i+\lambda_j .
$$

Summing the density inequality with weights $d_u$ and using $|m_I|\le b_8$ gives $\sum_i\lambda_i r_i\le R$. The same dual weights satisfy both rows of the table. 

## 3. Lower cost for splitting a fixed mass

For fixed $y$ minimize $y(e^2-\ell e+c h)$ under $e+h=1-y$, $h\ge0$. Completing a square, with $b=(c+\ell)/2$, $T=1-b$, gives

$$
G(y)=\begin{cases}g(y)=y[c(1-y)-b^2]&y\le T,\\ H(y)=y(1-y)(1-y-\ell)&y\ge T.\end{cases}
$$

Here $0<c<1$, $3c+\ell\le2$ and $1/2\le T<1$. The derivatives agree at T. The first branch is strictly concave, the second strictly convex above T. Define $\phi(s)$ as the minimum sum of $G$ over finite nonnegative partitions of s, for $0\le s\le3$.

Push pairs of light entries to an endpoint until at most one is strictly between 0 and T. Equalize entries of size at least T. At most seven entries suffice. Minimizing on a fixed seven-entry simplex scaled by s proves existence and continuity. If $s\le T$ use $g(s)$. Otherwise consider k equal heavy entries $z=(s-x)/k$ and one light x for each integer $1\le k\le s/T$. The choice $x=0$ gives $kH(s/k)$. The endpoint $x=T$ is covered by equalizing all heavy entries. If $0<x<T$ and $z=T$, transfer from x to the heavy entries since $g'(x)>H'(T)$. For an interior minimum solve the derivative equation of $g(x)+kH(z)$. Only the larger root can be a minimum by the second derivative, giving

$$
A_0=2-\ell+ck,\quad D_0=A_0^2+3[-b^2+c(1-2s)-(1-\ell)],\quad z=(A_0+\sqrt{D_0})/3.
$$

Keep feasible candidates and minimize.

The function $\phi(s)-(2-\ell)s^2$ is concave. In a minimizing partition no entry can exceed $R_*=(4-2\ell)/3>T$, since for $y>R_*$,
$$G(y)-2G(y/2)\ge H(y)-2H(y/2)=y^2(3y/4-(2-\ell)/2)>0.$$
Here $G\le H$ by its definition as a minimum. At equality in the threshold one can split as well. For each interior s, choose a positive entry strictly below $R_*$ of a minimizing partition and perturb it by $\pm\eta$. Both branches have $G''\le4-2\ell$ below $R_*$, with continuous first derivative. The corrected function therefore satisfies the local midpoint inequality for all sufficiently small $\eta$. A chord violation would persist after subtracting an arbitrarily small positive multiple of $s^2$. An interior negative minimum relative to the new chord would contradict the now strict local midpoint inequality. This proves global concavity.

## 4. Enclosing every real row by dependent rounding

Fix the seven coordinates obtained in section 2. Let $a$ denote the row of seven magnitudes. In a cell fixing the seven signs the sum of y is $s=\tfrac43(1+\sigma\cdot a)$, since the cell contains eight words. As cells vary uniformly, $\sigma$ is uniform on the 64 sign patterns with product p. Equation (1), with the lifted expectation written as a uniform sum weighted by $6y$, gives

$$B_d\ge f_\ell(a)=\frac{3\cdot36}{4K}\,\mathbb E_{\sigma}\phi\big(\tfrac43(1+\sigma\cdot a)\big).$$

Use $R$ from the table if $p=+1$ and $R=1$ otherwise. Throughout $a\ge0,\sum a_i\le R$, $s\in[0,8/3]$. The identity $\mathbb E\sigma\sigma^\top=I$ shows that $f_\ell(a)-M_\ell\|a\|^2$ is concave, with $M_\ell=(3\cdot36/(4K))(2-\ell)16/9$.

At resolution N put $h_0=R/N$. Use boxes $h_0(b+[0,1]^7)$ for nonnegative integer lower corners b, clipped at $\sum a_i\le R$. Every point in the clipped box is the mean of a random corner **obeying the same sum bound**. Indeed the clipping in unit coordinates is $\sum x_i\le N-\sum b_i$ with an integer right side. Two fractional coordinates permit a two-sided opposite perturbation, and a single fractional coordinate permits a two-sided perturbation by slack. Thus every vertex is integral. Each coordinate of a random corner has variance at most $h_0^2/4$. By concavity, it suffices to find one slope per clipped box such that every retained corner z satisfies
$$ f_\ell(z)>\tau+M_\ell\,7h_0^2/4.\tag{2}$$

The proof need not choose a common slope for different boxes. All tests are invariant under coordinate permutation. Sort b and, within each equal block, increment a suffix to obtain every distinct corner up to permutation. Discard corners whose coordinate sum exceeds N. To subdivide an unresolved box use this same increment procedure starting at $2b$ and threshold $2N$ for the child lower corners. Symmetry permits sorting each child independently. Boxes at level 8 enumerate every nondecreasing nonnegative integer seven-tuple with sum at most 8. Both signs for both targets finish by level 512. Equation (2) forces $B_d>\tau$ in each case. We obtain $3-V_5>369/2000$ on nine coordinates.

## 5. Exact verification of the four box covers

Run **python3 -B verify.py** in this directory, with Python 3.12 and a C++17 compiler supporting GNU builtins (tested using g++). Set the CXX environment variable to the compiler executable if needed. No seeds or external packages are used. The compiled checker goes into a new temporary directory. Compare stdout to expected.out. The graph weights in dual.json are the R14 weights, now checked against **both** radii. The graph mask uses lexicographic edge order. Within each corresponding weight list, indices 0 through 127 encode the antipodal pairs and 128 through 135 encode row weights. The graph duals are discovered numerically but verified using rational numbers.

The fine denominator is $Q=17\cdot1000\cdot420\cdot9\cdot2^{40}$. All cell sums lie on this grid. The Python function lower returns a lower bound on $Q^3\phi(S/Q)$. Equal-heavy values are rounded down. For an interior candidate use $Z=\lfloor Qz\rfloor$, $X=S-kZ$. The enlarged tests $Z\ge QT-1$, $0\le X\le QT+k$ include every feasible candidate. Extra candidates can only lower the computed bound. Polynomial derivative magnitudes are below 100 for the relevant entries (including the enlarged endpoints). Subtracting $200kQ^2$ covers the displacement of z by less than $1/Q$ and of x by less than $k/Q$.

Python precomputes 31 slopes. For each slope and each possible signed sum $jR/512$ it rounds $10^{10}(27/K)\phi(\frac43(1+jR/512))$ down via lower. It rounds $64\cdot10^{10}(\tau+M_\ell 7h_0^2/4)$ up by adding 1 before taking the integer part. The C++ sweep accepts a corner for one slope only if the sum of 64 lower integers exceeds this upper integer. Every term has magnitude below $2^{55}$, so signed 64-bit sums are safe. The cache key uses seven base-513 digits, hence fits in unsigned 64 bits. There are 31 slopes, so nonnegative signed 32-bit masks suffice. The common slope test intersects the corner masks within each clipped box. For each failed box, child lower corners are $2b+u$ for sorted parent corners $b+u$. Distinct parent digits cannot reverse order under a binary increment. Equal digits can always be permuted to put increments last, for children and for corners. A nonzero process exit on any final unresolved box rejects the proof.

## 6. Ten deletions and the second shell

Set $\Delta=6-V_5$ for the original ten signs. Every five-set survives five deletions and every nine-set survives one. Thus the first weighted bound above gives
$$
5\Delta+\tfrac25 V_9>391/200.
$$
Suppose $\Delta\le773/2000$. Then $y=V_9>9/160$. Lift the ten signs using a fresh reference sign to eleven, and denote the lifted density by $D=1+F_6+F_8+F_{10}$. Let $Z,D_2$ sum D on distance-one and distance-two shells, respectively. Set $z=\mathbb E Z$, $v=\mathbb E F_8=V_7+V_8$, $u=V_{10}$ for the original law, and $w=\mathbb E F_{10}=y+u$. The distance-one multipliers $11,-1,-5,-9$ and distance-two multipliers $55,-5,7,35$ give
$$
D_2=5Z+32F_8+80F_{10},\qquad z+4v+10y+8u\le2\Delta\le773/1000.
$$
The inequality follows from the character expansion $2\Delta=z+\mathbb E A+4v+8w+2V_7+2V_9$, where $A$ evaluates the density at the neighbor flipping just the reference coordinate. In particular $w\le773/8000$.

Write $P$ for the full product. Then $F_{10}=P\sum_i d_i Y_i$ with $\sum_i d_i^2=w$. Let $H=F_{10}/\sqrt w$. Uniformity through degree five gives $|H|\le10/3$, $\mathbb E H^2=1$, $\mathbb E H^4\le3$ and $\mathbb E F_8 H=0$. Also $\mathbb E F_8^2\le(11/3)v$: multiply by P to turn the eighth products into triples, choose a uniform coordinate and retain triples containing it scaled by $11/3$. They are orthonormal since they share this coordinate. Jensen proves the assertion. Cauchy–Schwarz thus gives $\mathbb E F_8 H^2\le v+\sqrt{22v/3}$.

Expanding the third power of $F_{10}$, repeated-index contributions are $3w^2-2\sum_i d_i^4$ and distinct-index contributions are at most $6\sqrt{v\sum_{i<j<k}d_i^2d_j^2d_k^2}\le\sqrt{6vw^3}$. Thus $\mathbb E F_{10}H^2\le3w+\sqrt{6vw}$. Test the nonnegative quantity $\mathbb E D_2(H-3)^2$. With $A_*=1805/9=5(10/3+3)^2$ this yields
$$
0\le A_*z+320v+960w-480\sqrt w+148\sqrt v.
$$
Indeed $32\sqrt{22/3}<87$ and $80\sqrt{6w}<61$. Substitute the budget bound for z, discard the negative coefficient of u and use $\sqrt{w}>237/1000$. With $B_*=4A_*-320=4340/9$, the resulting upper bound is
$$
A_*(773/1000-10\cdot9/160)+960\cdot9/160-480\cdot237/1000+148^2/(4B_*)=-966703/156240<0.
$$
Here $148\sqrt v-B_*v\le148^2/(4B_*)$. This contradiction gives $V_5<11227/2000$ for ten signs. Compactness of both feasible sets gives the strict bounds on the maxima.
