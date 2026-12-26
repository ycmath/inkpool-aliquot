# Choosing an eight-coordinate marginal before rounding its seven-coordinate rows

Let $X$ be a real probability distribution on $n$ signs uniform on every set of four signs. Put $v_A=\mathbb E\chi_A(X)$ and $V_j=\sum_{|A|=j}v_A^2$ where $\chi_A$ multiplies the indicated signs. Then

$$
M_9<141/50=2.82,\qquad M_{10}<141/25=5.64
$$

for $M_n=\max V_5$. For the second inequality delete each of the ten coordinates in turn. Each five-set contributes to exactly five of the ten marginal energies, so $5V_5\le10M_9$.

The proof below treats nine signs. It uses the density budget and mass partition principle from the preceding round. The additional steps are selection by eighth-level energy, a sharp local row inequality conditional on a bound for the eighth moment, and simultaneous rounding on symmetric boxes. The latter avoids any separate assumption about small or nonzero sixth moments.

## 1. A single budget controls densities and permits selection

Lift to $Y=(U,UX_1,\ldots,UX_9)$ with an independent uniform sign $U$. All odd moments vanish. All moments of sizes 1 through 5 vanish as well. The lifted density against the uniform law is

$$D=1+F_6+F_8+F_{10},\qquad F_j=\sum_{|I|=j} m_I\chi_I,\qquad m_I=\mathbb E\chi_I(Y).$$

Expectations below are under the lifted law, unless explicitly marked uniform. Thus $\mathbb E F_6=V_5+V_6$, $v=\mathbb E F_8=V_7+V_8$ and $w=\mathbb E F_{10}=V_9$. Let $Z$ sum the density over the ten one-bit neighbors of the input word. Let $A$ be the density evaluated after flipping just its reference coordinate. Then

$$Z=10-2F_6-6F_8-10F_{10},\qquad \mathbb E A=1-V_5+V_6-V_7+V_8-V_9.$$

Writing $\delta=3-V_5$ gives

$$4\delta=\mathbb E(Z+2A)+8V_7+4V_8+12V_9.$$

In particular, $v+3w+\mathbb E Z/4\le\delta$. Suppose $\delta\le\tau=9/50$. Among the 45 eight-sets choose one with minimum $|m_I|$. Then $|m_I|\le\sqrt{v/45}\le\sqrt{1/250}<1/15$.

Normalize $y=D/6$ and put $e=(F_8+2F_{10})/3$, $h=Z/12$. Then $1-y=e+h$ and $h\ge0$. Multiplying both $F_8,F_{10}$ by the full product leaves only degree two and zero. These terms are mutually orthonormal under the lifted law by four-coordinate uniformity. Thus for each slope $-1/4\le \ell\le1/4$ take $K=(16-24\ell)/3$, $c=K/12$. Then

$$36\mathbb E(e^2-\ell e+c h)=(4-12\ell)v+(16-24\ell)w+3c\mathbb E Z\le K\delta.\tag{1}$$

## 2. The best row conditional on a small eighth moment

Number the chosen eight positions 0 through 7. Write $a_{ij}=m_{I\setminus\{i,j\}}$, $r_i=\sum_{j\ne i}|a_{ij}|$, $\epsilon_{ij}$ for the sign of $a_{ij}$ (choose either sign at zero), and $p_i=\prod_{j\ne i}\epsilon_{ij}$. The marginal density at an eight-word $u$ is

$$1+\sum_{i<j} a_{ij}\chi_{I\setminus\{i,j\}}(u)+m_I\chi_I(u)\ge0.$$

Omitting i yields seven unsigned sixth-degree monomials whose product is 1. They take every pattern of product 1 twice as the seven-word varies, since their map has kernel the two constant words. Including the signs of the coefficients, the signed patterns have product $p_i$.

If some $p_i=-1$, take such a row. The all-negative pattern in its marginal forces $r_i\le1$.

If all $p_i=+1$, some $r_i\le61/75$. To verify this last claim, flip coordinates by $z_i=\epsilon_{i7}$ for $i<7$, $z_7=1$. Their product is +1, and the edge signs multiply by $z_i z_j$, so all edges at vertex 7 turn positive and row products are preserved. Every remaining vertex has even negative degree. Choose 15 edges on vertices 0 through 5 freely, then complete the edges to 6 by parity. This gives $2^{15}$ normalized graphs. Permutations followed by normalization divide them into 26 classes, checked by the adjacent transpositions in rows.py.

For each representative dual.json gives nonnegative weights $d_u$ on antipodal pairs (last bit zero) and $\lambda_i$ on rows satisfying

$$
 \sum_i\lambda_i=1,\qquad
 \sum_u d_u+\tfrac1{15}\left|\sum_u d_u\chi_I(u)\right|\le61/75,\qquad
 -\epsilon_{ij}\sum_u d_u\chi_{I\setminus\{i,j\}}(u)\ge\lambda_i+\lambda_j .
$$

Summing the density inequality with weights $d_u$ and using $|m_I|\le1/15$ gives $\sum_i\lambda_i r_i\le61/75$. The bound is sharp for this eight-coordinate problem. The checker gives an even eight-sign density with all row products positive, all row sums $427/525=61/75$ and $m_I=-1/15$. It need not extend to the ten-coordinate lift. The continuous proof uses the slightly larger positive-row radius $41/50$.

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

$$\delta\ge f_\ell(a)=\frac{3\cdot36}{4K}\,\mathbb E_{\sigma}\phi\big(\tfrac43(1+\sigma\cdot a)\big).$$

Use $R=41/50$ if $p=+1$ and $R=1$ otherwise. Throughout $a\ge0,\sum a_i\le R$, $s\in[0,8/3]$. The identity $\mathbb E\sigma\sigma^\top=I$ shows that $f_\ell(a)-M_\ell\|a\|^2$ is concave, with $M_\ell=(3\cdot36/(4K))(2-\ell)16/9$.

At resolution N put $h_0=R/N$. Use boxes $h_0(b+[0,1]^7)$ for nonnegative integer lower corners b, clipped at $\sum a_i\le R$. Every point in the clipped box is the mean of a random corner **obeying the same sum bound**. Indeed the clipping in unit coordinates is $\sum x_i\le N-\sum b_i$ with an integer right side. Two fractional coordinates permit a two-sided opposite perturbation, and a single fractional coordinate permits a two-sided perturbation by slack. Thus every vertex is integral. Each coordinate of a random corner has variance at most $h_0^2/4$. By concavity, it suffices to find one slope per clipped box such that every retained corner z satisfies
$$ f_\ell(z)>\tau+M_\ell\,7h_0^2/4.\tag{2}$$

The proof need not choose a common slope for different boxes. All tests are invariant under coordinate permutation. Sort b and, within each equal block, increment a suffix to obtain every distinct corner up to permutation. Discard corners whose coordinate sum exceeds N. To subdivide an unresolved box use this same increment procedure starting at $2b$ and threshold $2N$ for the child lower corners. Symmetry permits sorting each child independently. Boxes at level 16 enumerate every nondecreasing nonnegative integer seven-tuple with sum at most 16. Both signs finish by level 128. Equation (2) then forces $\delta>9/50$, a contradiction. Compactness makes the resulting upper bounds strict at the maxima.

## 5. Exact verification

Run `python3 rows.py && python3 boxes.py` from this directory. Use Python 3.10+ with assertions enabled. No seed or external packages. checks.out is the reference output. The normalized graph mask uses lexicographic pair order, indices 0 through 127 for the antipodal pair and 128 through 135 for the row weights. The graph weights were found by numerical linear programming and are rechecked solely as rational numbers.

The common grid denominator is $Q=1000\cdot420\cdot9\cdot2^{40}$. All tested corners and cell sums lie on this grid. The function lower returns a lower bound on $Q^3\phi(S/Q)$. Equal-heavy values are rounded down. For an interior candidate use $Z=\lfloor Qz\rfloor$, $X=S-kZ$. The enlarged tests $Z\ge QT-1$, $0\le X\le QT+k$ include every feasible candidate. Extra candidates can only lower the computed bound. Polynomial derivative magnitudes are below 100 for the relevant entries (including the enlarged endpoints). Subtracting $200kQ^2$ covers the displacement of z by less than $1/Q$ and of x by less than $k/Q$. Multiplying (2) by $768KQ^3/36$ amounts to requiring the integer $9\sum_\sigma\operatorname{lower}(Qs_\sigma)$ to exceed the floor of $768\tau KQ^3/36+1792(2-\ell)Q^3 h_0^2$.

The failed shortcut was to reuse the preceding round's radial cutoff without the eighth moment. The former extremal eight-law has $m_I=-3/17$, outside the new admissible range. The new pointwise dual retains the eighth term instead of annihilating it. The gridding step also needs dependent rounding. Independent coordinate rounding can leave the allowed simplex.
