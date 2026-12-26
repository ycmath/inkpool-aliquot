# Small-order facts used only for the multiplicity corollary

These checks carry forward the calculations in Research Note 3. They are independent of the common-pairing and common-core proofs in Research Note 4. The code in this folder is an unchanged copy of the relevant earlier verification code. Here all factorials in parentheses are falling factorials.

## Three labels

Use balanced sign columns $a_i$, normalized Gram matrix $R_{ij}=\mathbb E a_i a_j$ and $y=\mathbb E a_1a_2a_3$, where the average is over the $2m$ colors. Define $K_T$ as on page 14 of the main paper. Direct expansion gives
$$
 K_{123}=\tfrac12 m^3\det R-m^2 y^2,\qquad
 H_{123}=\frac{m+1}{A_3}K_{123}.
$$
The formal partition calculation for two and three labels is included in analytic.md and verify_analytic.py. In that document the letter $G$ refers to a Gram determinant or a sum of Gram determinants.

Group the eight sign patterns into four opposite pairs, represented by the signs of product $+1$. If $p_i$ are the four pair masses, balance forces the signed mass difference in each pair to equal $y/4$. Therefore $p_i\ge |y|/4$. Each three representatives have determinant of absolute value four. By Cauchy–Binet,
$$
 \det R=16e_3(p)\ge (3-2|y|)y^2 \ge y^2.
$$
The first inequality keeps the constant and linear terms in $e_3$ after writing $p_i=|y|/4+r_i$. This proves nonnegativity when $m\ge3$. Equality requires at most two occupied opposite pairs. With only two such pairs, restricting the columns to the two representatives gives at most two sign types up to complement. Conversely a repeat gives zero by the one-outlier count.

## Why the verification stops at degree five

In polynomial identities extend $A_t/A_j$ by $(m-j)_{t-j}(m+1-j)_{t-j}$ for $j\le t$. Let $N_J$ be $(-1)^j$ times the sum of products of the endpoint signs over injections of the $2j$ ordered slots for $J$ into the colors. Expansion of crossing indicators gives
$$
 4^t F_T = \sum_{J\subseteq T}(2m-2j)_{2t-2j}N_J,\qquad
 K_T = \sum_{J\subseteq T}(-1)^{t-j}4^{-j}(m-j)_{t-j}(3/2)_{t-j}N_J.
$$
For the second identity substitute the first into the subset definition of $K_T$. Write $a=m-j,r=t-j$ and split the even and odd factors of $(2a)_{2u}$. The remaining sum is
$$
 \sum_{u=0}^{r}\binom ru(a-\tfrac12)_u(r-a-2)_{r-u}
 =(r-\tfrac52)_r=(-1)^r(3/2)_r.
$$
For distinctness, group equal slots in a partition, assigning each block of size $b$ the weight $(-1)^{b-1}(b-1)!$ times a sign-product sum over colors. This is inclusion-exclusion via cycle signs. Balance kills singleton blocks, leaving at most $j$ blocks. Each block sum is linear in joint counts, hence $\deg N_J\le j$ and $\deg K_T\le t$. For $m<t$ the polynomial $K_T$ vanishes on the actual counts, since every term has a zero factor or no injection.

## Forty-eight directions and the integer enumeration

For four sign columns, with a possible fifth copy of the first, encode negatives as the set bits of a four-bit word. Remove opposite words in pairs. On words with last bit zero, let $y_1,y_2,y_3$ be the three other signs. The excess over each opposite word is orthogonal to $1,y_1,y_2,y_3$ by balance. Thus it has the form
$$
 y_1y_2y_3(a+b y_1+c y_2+d y_3)
$$
with half-integer coefficients, by evaluating the parenthesis after a single flip and at all positives. If the two largest magnitudes sum to more than the other two, take half the sum of their two signed characters in the parenthesis. Where the characters agree, the parenthesis has that sign and magnitude at least one by integrality. Elsewhere the proposed removal is zero. This removes a balanced block of four colors. If the two sums tie, the four magnitudes are equal. Unless zero, half the sum of all four signed characters gives a balanced removable block of six. Iterate. The possible blocks are 8 opposite pairs, 24 four-color blocks and 16 six-color blocks.

Expand any list of block additions as the product of operators $1+\Delta_b$ acting at the origin. In the expansion of $K_T$ every mixed difference above order $t$ vanishes. The file blocks.cpp obtains $F_J$ by processing one color at a time, either skipping it or using it for one admissible vacant signed slot. It evaluates (6) of Note 3, equivalently the subset transform on page 14 of Note 4. It obtains each mixed difference by subtracting the contributions of all proper labeled sublists. Signed coordinate permutations reduce the search, with the first coordinate fixed under permutations when repeated. Checks on orbit sizes ensure that every sorted multiset is represented. Through order five there are 10,289 representatives for four labels and 34,761 for five with a repeat. All differences of K are nonnegative. This proves the two facts used on page 14. The G column at order five in the five-label table is diagnostic only.

The archive includes the full orbit table diffs.csv.gz and the totals in blocks.csv. Labels in a sublist are still distinguishable even for a repeated block. Each evaluation uses at most 30 colors, and each individual summand of the transform is bounded by $30^{10}$. At most 32 summands and 32 sublist contributions fit in signed 64-bit arithmetic.

