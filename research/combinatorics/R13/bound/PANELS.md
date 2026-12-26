# Selecting seven coordinates via an eight-coordinate law

For a law ν on n signs, write $v_A=E_ν χ_A$ where $χ_A$ is the product on $A$, $F_t=\sum_{|A|=t}v_Aχ_A$, $V_t=\sum_{|A|=t}v_A^2$. Assume $v_A=0$ for $1≤|A|≤4$. Let $M_n$ be the largest possible $V_5$. Then

$$
 M_9<57/20=2.85,\qquad M_{10}<117/20=5.85.
$$

The new step is a dichotomy. A very small sixth moment permits a six-coordinate observation. When all are substantial, control the joint observation of seven by a signed graph on eight coordinates. The graph estimate is sharp for its stated local problem. Neither global upper bound is claimed sharp.

## 1. A common budget for all observations

Here is the budget argument of R12, included for completeness. Write $D=2^nν=1+\sum_{t≥5}F_t$, $A(x)=D(-x)$ and let $B(x)$ sum $D$ over the n one-bit neighbors of x. Write $γ=22-2n$, $C=24/γ$, $δ=12/γ-V_5$, $Z=(12-n)A+B$. Define
$$
 d_t=2t-n-(12-n)(-1)^t,\qquad b_t=2d_t/γ-2{\bf1}_{t\text{ odd}},\qquad W=\sum_{t≥7} b_t F_t.
$$
The one-bit neighbor sum has eigenvalue $n-2t$ at level t. Expanding yields
$$
 E_ν Z+\sum_{t≥7}d_t V_t=γδ,\quad
 y=D/C,\quad 1-y=e+h,\quad e=W/C,\quad h=2(A+B)/(γ C)≥0.
$$
For $t=7,\ldots,n$, respectively, one has
$$
 E_ν W^2≤\sum u_t V_t,\qquad u^{(9)}=(4,4,16),\quad u^{(10)}=(1920/29,45,64,64).
$$
Indeed, multiply $W$ by the full product to complement every character. For n=9 all resulting degrees are ≤2 and hence orthonormal. For n=10, with probability $7/36$ select all terms of degrees ≤2. Otherwise select degrees 0 and 1 and those of degrees 2 and 3 containing a single chosen uniform coordinate. Each selection is orthonormal because pairwise symmetric differences have size ≤4. Inclusion probabilities for degrees 3,2,1,0 are $29/120,16/45,1,1$. Divide each selected coefficient by its inclusion probability and apply Jensen's inequality to the resulting random sum to obtain the displayed constants.

Since $A+B≤Z$, for $c>0$ and real $ℓ$,
$$
 C^2 E_ν(e^2-ℓe+c h)≤Kδ,\qquad K=\max\{2cC,\max_{t≥7}γ(u_t-ℓ C b_t)/d_t\}. \tag{1}
$$
Lift the law to $Y=(U,UX_1,\ldots,UX_n)$ using an independent fair sign. Its density and the auxiliary functions are pulled back by $X_j=Y_0Y_j$. Odd moments vanish and all moments of levels 1 through 5 vanish. Write $m_A=E χ_A(Y)$. For a cell fixing k signs of Y, let s be the sum of y over the cell. The uniform mean of s over the cells is $2^{n+1-k}/C$.

## 2. A mass cost that can be interpolated safely

Throughout the verification $|ℓ|<1$, $0<c<1$, $b=(c+ℓ)/2$, $1/2≤T=1-b<1$, $3c+ℓ≤2$. Minimize $y(e^2-ℓe+c h)$ for fixed $y≥0$ under $e+h=1-y,h≥0$. The minimum is
$$
 G(y)=\begin{cases}g(y)=y[c(1-y)-b^2]& y≤T,\\
 H(y)=y(1-y)(1-y-ℓ)& y≥T.
 \end{cases}
$$
The two derivatives agree at T, $g$ is strictly concave, and $H$ strictly convex above T. Write $φ(s)$ for the minimum total G over arbitrary finite nonnegative partitions of s. Then
$$
 δ≥\frac{C^2}{K}\frac{E_{\rm cells} φ(s)}{E_{\rm cells}s}. \tag{2}
$$

Concentrate pairs of light entries to leave at most one strictly between 0 and T, then equalize all entries ≥T. On $0≤s≤3$ at most seven entries are needed, so the minimum exists and is continuous, by minimizing on the fixed unit simplex with entries scaled by s. For $s≤T$ use $φ(s)=g(s)$. Otherwise for each $1≤k≤\lfloor s/T\rfloor$ consider k equal heavy entries $z=(s-x)/k$ and one light x. The case x=0 gives $kH(s/k)$. A minimizing x=T is covered by equalizing all heavy entries. If $0<x<T$ and $z=T$, transfer from x to the heavy entries since $g'(x)>H'(T)$. At an interior minimum the derivative of $g(x)+kH(z)$ vanishes, so use
$$
 A_0=2-ℓ+ck,\quad D_0=A_0^2+3[-b^2+c(1-2s)-(1-ℓ)],\qquad z=(A_0+\sqrt{D_0})/3.
$$
The smaller root gives a nonpositive second derivative and can be discarded (a double root is included). Keep feasible cases only.

**Interpolation lemma.** The function $φ(s)-(2-ℓ)s^2$ is concave on $[0,3]$. To see this, let $R=(4-2ℓ)/3>T$. A minimizing partition cannot contain $y>R$, because
$$
 G(y)-2G(y/2)≥H(y)-2H(y/2)=y^2(3y/4-(2-ℓ)/2)>0.
$$
We used $G≤H$ everywhere. In case of equality at R one can split it as well. Thus at each interior s choose some positive summand $y<R$ of a minimizing partition. Perturb it by $±ε$ for sufficiently small ε. On that interval $G''≤4-2ℓ$ on both sides of the join and $G'$ is continuous. Consequently the function in the lemma satisfies the concave midpoint inequality at s for all sufficiently small ε. This implies global concavity by continuity. Indeed a chord violation persists on adding a sufficiently small negative quadratic. The perturbed function minus its new chord would attain a negative interior minimum, contradicting its strict local midpoint inequality.

## 3. Sharp local selection on eight signs

Choose any eight coordinates. Put $a_{ij}=m_{[8]\setminus\{i,j\}}$ and $r_i=\sum_{j\ne i}|a_{ij}|$. Suppose every $a_{ij}$ is nonzero and put $ε_{ij}=\operatorname{sign}(a_{ij})$, $p_i=\prod_{j\ne i} ε_{ij}$. On the seven-set omitting i,
$$
 s=\tfrac43(1+\sum_{j\ne i}|a_{ij}|σ_j),\qquad \prod σ_j=p_i .
$$
Indeed the seven unsigned sixfold monomials have product 1 and range uniformly over that parity class when the cell labels range uniformly. Each sign pattern has two preimages differing by a simultaneous sign flip.

* If some $p_i=-1$, select it. Taking all $σ_j=-1$ shows $r_i≤1$.
* If all $p_i=+1$, **some $r_i≤15/17$**, and this constant is sharp under these local hypotheses.

Here are the details of the second case. The eight-coordinate density is
$$
 1+\sum_{i<j} a_{ij} χ_{[8]\setminus\{i,j\}}(u)+m_{[8]}χ_{[8]}(u)≥0 .
$$
The negative edges of ε have even degree at each vertex. Index vertices from 0 to 7. Flipping signs by $z_i=ε_{i7}$ for $i<7$, $z_7=1$, has total product +1, so the edge signs transform by $ε_{ij}z_i z_j$. This makes all edges touching vertex 7 positive and preserves every row product. The remaining even graphs are determined by freely choosing the 15 edges on 0,...,5 and completing the edges to 6. Permuting vertices and renormalizing partitions the 32768 possibilities into 26 classes, checked by the adjacent transpositions in rows.py.

For each representative, dual.json supplies nonnegative weights $w_u$ on antipodal pairs and $λ_i$ on vertices satisfying
$$
 \sum w_u≤15/17,\quad \sum λ_i=1,\quad \sum w_u χ_{[8]}(u)=0,\quad
 -ε_{ij}\sum w_u χ_{[8]\setminus\{i,j\}}(u)≥ λ_i+λ_j .
$$
Multiplying the density inequality by $w_u$ and summing gives $\sum λ_i r_i≤15/17$. The file uses 0,...,127 for u, whose bits indicate negative coordinates, and 128,...,135 for λ. The representative is the bit mask of negative edges in lexicographic pair order. The script also checks a matching density with sign mask 297401, $m_{[8]}=-3/17$ and magnitudes in lexicographic order
$$
 (1,2,2,2,2,3,3,2,2,2,2,3,3,1,3,3,2,2,3,3,2,2,1,2,2,2,2,1)/17.
$$
Every row sum equals $15/17$. This eight-sign law has no nonconstant Fourier levels below six and is antipodally symmetric. No extension to ten or eleven signs is assumed.

## 4. Completing the continuous verification

Use $τ=3/20$. Let $L=41/1000$ for n=9 and $46/1000$ for n=10. For each slope use $c=\min((2-ℓ)/3,K_0/(2C))$ with $K_0=\max_{t≥7} γ(u_t-ℓ C b_t)/d_t$. Hence $K=K_0$.

**Small moment.** If some sixfold moment has magnitude $v≤L$, use the six-set in (2). The lower bound is $3C^2[φ(s_+)+φ(s_-)]/(16K)$ with $s_±=(8/3)(1±v)$. Subdivide $[0,L]$ at multiples of $1/1000$. For every subinterval a common $ℓ=i/200$, $-50≤i≤0$, gives a bound strictly above τ at both endpoints after subtracting $(2-ℓ)32/9000000$ from the bracket. By the interpolation lemma this covers the entire interval, using the two slopes $±8/3$ and maximum interpolation variance $1/(4·1000^2)$.

**All moments substantial.** Select seven coordinates as above, sort their magnitudes into $a_1≤\cdots≤a_7$ and use $a_1≥L$, $\sum a_j≤R_p$, where $R_+=15/17$ and $R_-=1$. This simplex has the all-L vertex and the seven vertices adding $(R_p-7L)/k$ to the last k components for $k=1,...,7$, as seen by taking successive differences. For each $ℓ=i/20$, $-6≤i≤6$, apply (2):
$$
 δ≥f_ℓ(a)=\frac{3C^2}{4K} E_{σ:\prod σ=p}φ\big(\tfrac43(1+σ·a)\big).
$$
Because $Eσσ^\top=I$ in either parity class, $f_ℓ(a)-M_ℓ\|a\|^2$ is concave with $M_ℓ=(3C^2/(4K))(2-ℓ)16/9$. For vertices $v_i$ of any subsimplex require a single slope satisfying
$$
 f_ℓ(v_i)+f_ℓ(v_j)-M_ℓ\|v_i-v_j\|^2>2τ
$$
for **every** pair, including equal vertices. Taking the average over two independent barycentric draws proves $f_ℓ>τ$ throughout. Otherwise bisect a longest edge. The exact verifier completes every branch. Thus δ is strictly greater than τ for every law. Compactness yields the claims on the maxima.

## 5. Reproducibility and failures

Run `python3 rows.py && python3 exact.py` in this directory with Python 3.10+ in normal mode. Inputs are dual.json and the constants above. No random seed is used. Stdout is saved in checks.out. The exploratory linear programs only supplied candidates for rational verification.

The common integer grid denominator in exact.py is $Q=1000·420·29·17·9·2^{40}$. All vertex arithmetic is exact. The routine lower returns a lower bound on $Q^3φ(S/Q)$. Equal-heavy costs are rounded down. For an interior root the integer square root supplies $Z=\lfloor Qz\rfloor$, and $X=S-kZ$ satisfies $0≤X≤QT+k$, $Z≥QT-1$ whenever the root is feasible. Extra candidates only lower the bound. The two polynomial derivatives have absolute value below 100 on $[0,3]$ with the stated parameter ranges. Moving z by less than $1/Q$ and x by less than $k/Q$ costs at most $200k/Q$, which is subtracted before comparison. The edge test multiplies by $768 K Q^3/C^2$; the left side is integral after the downward rounding, so the strict comparison against the floor of the right side is valid.

| Failed idea | Obstruction | Replacement |
|---|---|---|
| Enforce $r_i≤1$ for every seven-set by positivity | In the positive product class the all-negative pattern cannot occur. Equal coefficients $1/5$ give a valid seven-coordinate density with sum $7/5$. | Use a joint eight-coordinate density and a weighted row bound. |
| Use the same row weight for all eight vertices | A bound on the total can miss one good row. | Optimize λ over the simplex, then check fixed rational duals. |
| Keep only equal heavy masses | An interior light entry can reduce the loss. | Include the larger stationary root with outward error control. |
| Test a fixed mesh of cell sums | A change of optimal partition can produce a kink. | Prove one-sided curvature control and certify whole simplices. |
