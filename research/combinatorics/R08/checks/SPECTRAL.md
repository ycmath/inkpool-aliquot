# A spectral bound for a product of permutation entries

## Statement

Let $5\le t\le21$ and let $X$ be any $t\times t$ matrix of signs. Assign row $\sigma(i)$ to column $i$ and put $f(\sigma)=\prod_i X_{\sigma(i),i}$. The inner product on permutations is the uniform average. A permutation $\pi$ acts by $g(\sigma)\mapsto g(\sigma\pi)$. Let $S_U$ permute $U$ and fix its complement. Write $c_U(\pi)$ for the number of cycles **on $U$**, including its one-point cycles. The empty permutation has zero cycles. Define
$$
 Z_t=\sum_{U\subseteq[t]}(-3/2)^{\overline{t-|U|}}
                  \sum_{\pi\in S_U}2^{-c_U(\pi)}\pi ,
 \qquad a^{\overline j}=\prod_{i=0}^{j-1}(a+i).
$$

**Theorem.** For every such sign matrix,
$$
                 0\ \le\ d_t=\langle f,Z_t f\rangle\ \le\ M_t .
$$

| $t$ | Number of partitions | Least eigenvalue | $M_t$ |
|---:|---:|---:|---:|
| 5 | 7 | 0 | 15 |
| 6 | 11 | −45 | 30 |
| 7 | 15 | 0 | 315 |
| 8 | 22 | −1,575 | 756 |
| 9 | 30 | 0 | 14,175 |
| 10 | 42 | −99,225 | 38,880 |
| 11 | 56 | 0 | 1,091,475 |
| 12 | 77 | −9,823,275 | 3,326,400 |
| 13 | 101 | 0 | 127,702,575 |
| 14 | 135 | -1404728325 | 424,569,600 |
| 15 | 176 | 0 | 21,070,924,875 |
| 16 | 231 | -273922023375 | 75,442,752,000 |
| 17 | 297 | 0 | 4,656,674,397,375 |
| 18 | 385 | -69850115960625 | 17,784,371,404,800 |
| 19 | 490 | 0 | 1,327,152,203,251,875 |
| 20 | 627 | -22561587455281875 | 5,366,695,606,272,000 |
| 21 | 792 | 0 | 473,793,336,560,919,375 |

The upper bounds apply to every unit vector. The lower bounds use the product structure of $f$ at even orders. In fact the alternating function $\operatorname{sgn}(\sigma)$ is a counterexample to unrestricted positivity at every even order in this table. No optimality of $M_t$ for products is asserted.

The calculation uses a finite certificate on 3,494 partitions. The argument below derives the representation and trace rules used by that certificate.

## 1. The permutation basis needed for the calculation

A partition $\rho$ of $t$ is a nonincreasing list of positive row lengths summing to $t$. Its left-justified diagram has cells of content equal to column number minus row number. A standard tableau fills them by $1,\ldots,t$ in increasing order along rows and columns. Let $d_\rho$ count these tableaux. Write $\eta\nearrow\rho$ for one legal addition of a cell. Removing the largest entry gives
$$
        d_\varnothing=1,\qquad d_\rho=\sum_{\eta\nearrow\rho}d_\eta.
$$

For each shape use an orthonormal vector $e_T$ per tableau $T$. Here are the details of Young's orthogonal form, so the calculation can be checked from adjacent swaps. Write $c_i$ for the content of entry $i$ in $T$ and $u=c_{i+1}-c_i$. Set $a_u=1/u$, $b_u=\sqrt{1-1/u^2}$. The adjacent swap $s_i$ acts by
$$
                 s_i e_T=a_u e_T+b_u e_{s_iT}.
$$
When the exchanged tableau is illegal, the second term is omitted. In that case the entries are adjacent in a row or column and $|u|=1$. Otherwise the cells are incomparable in the row and column order and $|u|\ge2$.

Each swap squares to the identity, since on a legal pair its matrix has diagonal $a_u,-a_u$ and both off-diagonal entries $b_u$. Disjoint swaps commute. To see the braid relation, let $u,v$ be the two successive content differences for three consecutive entries and $w=u+v$. The first and third entries cannot be on the same diagonal because they would require two strictly intermediate entries. Thus all three differences are nonzero. Denoting the original order of the entries by $123$, expansion of $s_i s_{i+1}s_i$ gives the following coefficients.

| Order | Coefficient |
|---|---|
| 123 | $a_u^2a_v+b_u^2a_w$ |
| 213 | $a_u b_u(a_v-a_w)$ |
| 132 | $a_u b_v a_w$ |
| 312 | $a_u b_v b_w$ |
| 231 | $b_u b_w a_v$ |
| 321 | $b_u b_w b_v$ |

Here an order lists the original cell indices carrying the successive entries after the swaps. A forbidden intermediate swap has coefficient zero. Expansion in the other order exchanges $u,v$ and interchanges the rows for 213 and 132, and those for 312 and 231. The coefficients agree since $a_u a_v=(a_u+a_v)a_w$. These are the defining adjacent-swap relations of the symmetric group, so the formulas give orthogonal representations.

Set $J_1=0$ and $J_i=\sum_{h<i}(h\,i)$ for $i>1$. In this basis $J_i e_T=c_i e_T$. Indeed $J_{i+1}=s_iJ_i s_i+s_i$ and the two-by-two calculation has first diagonal entry $a_u^2 c_i+b_u^2 c_{i+1}+a_u=c_{i+1}$ and off-diagonal entry $b_u(1-a_u u)=0$. The one-dimensional cases follow from $u=\pm1$.

The joint content sequence specifies its tableau and shape, since all addable cells of any one shape have distinct contents. Thus a linear map commuting with the swaps must be diagonal within each shape and an intertwining map between distinct shapes must vanish. Commuting with legal swaps forces equal diagonal entries, because two increasing orders of a finite partial order are connected by adjacent exchanges of incomparable elements. To obtain a prescribed order, move its next entry left across the intervening incomparable entries and repeat. Therefore each commutant consists of scalars.

For completeness, averaging $R_\rho(\sigma)B R_\eta(\sigma)^{-1}$ over $\sigma$ gives an intertwining map, where $R_\rho$ denotes the matrices just constructed. The average vanishes for distinct shapes, and equals $\operatorname{tr}(B)I/d_\rho$ within one shape. Taking $B$ to be a matrix unit shows the matrix entries of the representations, viewed as functions on permutations, are mutually orthogonal with squared norm $1/d_\rho$. The verifier checks $\sum_{\rho\vdash t}d_\rho^2=t!$ in each size. These functions therefore span the space under study. On their fixed rows, right translation acts by the constructed matrices. A central operator acts by a scalar in each shape.

## 2. Computing the scalars

The inner permutation sum over $[u]$ is $\prod_{i=1}^u(\tfrac12+J_i)$. At each step the new letter either forms a cycle by itself with factor $1/2$, or is inserted after one of the previous letters by a transposition. This construction counts every permutation once. The factorization also holds for $u=0$.

On restriction from $S_t$ to $S_{t-1}$, the location of the largest entry is fixed, giving one copy of each preceding diagram. If $T_\rho(u)$ denotes the trace of the inner sum over $[u]$ in shape $\rho$, the preceding section gives
$$
 T_\rho(u)=
 \begin{cases}
 d_\rho\prod_{c\in\rho}(\tfrac12+\operatorname{content}(c)) & |\rho|=u,\\
 \sum_{\eta\nearrow\rho}T_\eta(u) & |\rho|>u .
 \end{cases}
$$
All subsets of size $u$ give the same trace by conjugation. The operator $Z_t$ is central by its definition. Its eigenvalue on shape $\rho$ is
$$
 z_\rho=\frac{1}{d_\rho}\sum_{u=0}^t
     \binom tu(-3/2)^{\overline{t-u}}T_\rho(u).
$$
The certificate enumerates partitions by choosing their first row and bounding each next row by the preceding one. It applies this recurrence with rational arithmetic. The largest and smallest scalars give the first table. Since $f$ has norm one, this proves the upper bounds and all the odd-order lower bounds.

## 3. Controlling the one negative shape

Write $P_-$ for the orthogonal projector onto the sign function. For a fixed triple of positions the signed average of its six permutations is the orthogonal projector onto functions alternating there. Write $P$ for the average of these projectors over triples. On a shape $\rho$ it has scalar $r_\rho/d_\rho$, where $r_\rho$ counts paths of cell removals from $\rho$ to $(1,1,1)$. Indeed, first restrict to three positions by the preceding branching rule. Only the column of length three contributes to the rank of the projector. Averaging over triples preserves the trace and gives a central operator.

The only negative scalar at the even orders is $-L$ on $(1^t)$, the sign function. For each such $t$, take the least $z_\rho d_\rho/r_\rho$ over nonsign shapes having $r_\rho>0$ and call it $\lambda$. This yields the operator inequality
$$
               Z_t\ \ge\ \lambda P-(\lambda+L)P_- .
$$

| $t$ | $\lambda$ | $L$ | $\lambda/(\lambda+L)$ | Bound for the mass ratio |
|---:|---:|---:|---:|---:|
| 6 | 15 | 45 | $1/4$ | $1/4$ |
| 8 | $567/2$ | 1,575 | $9/59$ | $64/1575$ |
| 10 | 12,150 | 99,225 | $6/55$ | $625/190512$ |
| 12 | $1819125/2$ | 9,823,275 | $5/59$ | $12/67375$ |
| 14 | $104483925$ | 1404728325 | $9/130$ | $5764801/825636240000$ |
| 16 | $34037647875/2$ | 273922023375 | $21/359$ | $268435456/1294281560446875$ |
| 18 | $3725339517900$ | 69850115960625 | $4/79$ | $129140163/26709338656000000$ |
| 20 | $2107829969870625/2$ | 22561587455281875 | $27/605$ | $39062500/429825314928066057$ |

The two masses of a product function are
$$
 \langle f,P_- f\rangle=\frac{(\det X)^2}{(t!)^2},\qquad
 \langle f,P f\rangle=
 \frac{\sum_{|A|=|B|=3}(\det X_{A,B})^2}{36\binom t3^2}.
$$
The first follows by the determinant expansion. For the second, fixing the assigned rows outside the triple leaves an alternating average equal up to sign to the corresponding minor divided by six. Its squared norm gives the formula after averaging triples and their assigned rows.

A singular $X$ is already covered. Otherwise the sum of squared minors is the third elementary symmetric polynomial of the eigenvalues of $XX^{\mathsf T}$, by summing Cauchy–Binet over principal minors. By the arithmetic–geometric mean inequality this is at least $\binom t3|\det X|^{6/t}$. Thus the ratio of the sign mass to the triple mass is at most
$$
                 \frac{36\binom t3}{(t!)^2}|\det X|^{2-6/t}.
$$
For $t\ge8$ the determinant bound by the product of row lengths gives $|\det X|^{2-6/t}\le t^{t-3}$. The last column checks the resulting ratios.

At six the product of lengths is insufficient. Choose three rows with the same parity of the number of negative entries. Among the remaining three choose two with the same parity. Within either group every inner product has absolute value at least two because the Hamming distance is even. The triple Gram determinant is at most $160$ if the three magnitudes are two, by expanding $6^3-3\cdot6\cdot4\pm16$. If one magnitude is at least four the bound is $(36-16)6=120$ by projecting successively starting with that pair. The pair Gram determinant is at most $32$. Orthogonal projection away from earlier groups can only reduce successive volumes, so
$$
                 |\det X|\le \sqrt{160\cdot32\cdot6}<180.
$$
At this order the exponent is one. Substituting $180$ gives $1/4$, with a strict inequality for an invertible sign matrix. This establishes the required mass comparison and completes the proof.

## Exact replay

From this directory run

~~~bash
out=$(mktemp -d)
python3 spectral.py > "$out/spectral.json"
cmp spectral.json "$out/spectral.json"
~~~

Python 3.10 or later with assertions enabled and its standard library suffices. There is no random sampling. Each decimal order key maps to a record whose max field is an integer. Each component gives the partition, dimension, rank for one fixed alternating triple projector, and rational eigenvalue. The code also compares the regular trace with the coefficient of the identity times $t!$, and checks that one triple projector has rank $t!/6$. This certificate covers orders five through twenty-one only.
