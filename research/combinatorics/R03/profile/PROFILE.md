# Exact minimum slack by cut multiplicity

For four balanced cuts on $2m$ colors, $m\ge4$, use
$$
G=F_4-(m)_4^2+(m-1)(m-2)^2(m-3)S,
\qquad
S=\sum_{i<j}\frac{m^2-p_{ij}^2}{2},
$$
where $p_{ij}$ is half the dot product. Profiles give multiplicities of equal cuts, identifying a cut and its complement. This supplement uses two parts of the main certificate. The polynomial $G$ has degree at most five on balanced multisets, and all its mixed differences of orders four and five at the empty multiset in the 48 balanced block directions are nonnegative. The shifted tests here evaluate $F_4$ by direct slot counting.

| Profile | Minimum slack |
|---|---:|
| 4 or 31 | 0 |
| 22 | 0 for one exchange, otherwise at least $48(m-2)(m-3)$ |
| 211 | $12(m-3)(m-2)(m-1)$ |
| 1111 | $12(m-3)(2m^2-5m-2)$ |

Thus the smallest positive value over all profiles is
$$
12(m-3)(m-2)\min(m-1,4).
$$
At $m=4$ it comes from 211, at $m=5$ from both 211 and 22, and at $m\ge6$ from 22. The minimum in each row is attained. The positive lower bound in row 22 is attained for two exchanges. Only profiles 4, 31 and the one-exchange 22 case give equality in the original conjectured inequality.

## The two-type calculation

If only two types occur, orient one side of each so that one can obtain the second from the first by $d\le m/2$ exchanges. Then $h=2d(m-d)$. For 31, put the outlier first. Among the $m^2$ choices of its edge, $h$ leave the other cut unbalanced by one. Counting completions gives
$G=0$ since $(m-1)_3^2-(m)_3(m-2)_3=3(m-1)(m-2)^2(m-3)$.

For 22, choose the first two edges at the same cut. If the number of used colors on one side of the second cut is $2+z$, $|z|\le2$, then the number of completions is
$$
((m-2)^2-z^2)((m-3)^2-z^2).
$$
This product also gives zero when there are too few colors on one side. The used colors are independent uniform two-subsets on the two sides of the first cut. Adding their hypergeometric variances gives
$\mathbb E z^2=2(m-2)h/[m^2(m-1)]$.
Subtract the resulting deficit from the proposed bound with $S=4h$. The remainder is $(m)_2^2\mathbb E[z^2(z^2-1)]$. Only $|z|=2$ contributes, which occurs with probability $2\binom d2\binom{m-d}2/\binom m2^2$. Hence
$$
G=24d(d-1)(m-d)(m-d-1).
$$
Both $d(m-d)$ and $(d-1)(m-d-1)$ increase on $1\le d\le m/2$.

## A decomposition into balanced blocks

A color word is a bit mask $0,\ldots,15$ with a one for each negative coordinate. Complementation is xor with 15. Remove opposite pairs. On the eight words $i=0,\ldots,7$, write $y_j=(-1)^{i_j}$ for the low three bits. Set $D(y)=n_i-n_{15\oplus i}$. By balance $D$ is orthogonal to $1,y_1,y_2,y_3$. Consequently
$$
D(y)=y_1y_2y_3(A+B y_1+C y_2+E y_3).
$$
All four coefficients are half-integers since changing one sign changes the parenthesis by twice a coefficient, and evaluating at $(1,1,1)$ recovers twice the remaining coefficient modulo integers. More explicitly $2A=2(A+B+C+E)-2B-2C-2E$.

Consider the two coefficients of largest magnitude. If the sum of their magnitudes strictly exceeds that of the other two, take half the sum of the two signed characters, using the signs of the nonzero coefficients and either sign if the second coefficient is zero. Where these characters agree, their common sign is the sign of the parenthesis, whose absolute value is at least one by integrality. Where they disagree their sum vanishes. Multiplication by $y_1y_2y_3$ thus gives a four-color block removable without changing the sign of any nonzero imbalance. When the two magnitude sums tie, all four magnitudes are equal. Unless they vanish, subtract half the sum of all four signed characters in the same way. This gives a six-color block. Iterate to exhaustion. There are 8 opposite pairs, $\binom42 2^2=24$ four-color blocks, and $2^4=16$ six-color blocks.

## Anchoring the profile

Take a block decomposition of a profile 1111 or 211. Select any one color. Orient each cut to have positive sign there. While two different oriented columns agree on the selected colors, adjoin a color on which they differ. Each step strictly increases the number of classes. Thus at most four colors distinguish the column classes. Keep the blocks containing those colors, then add blocks until their total half-size is at least four. At most four blocks suffice since each contributes at least one. Delete blocks as long as the profile is unchanged and the half-size is at least four. Call the resulting submultiset $A$.

Fix the chosen profile and subtract its proposed minimum $C(m)$ from $G$ to obtain $L=G-C(m)$. The formula for $C$ is held fixed even when testing extra blocks that would change the profile. For every block $g$ let $\delta_g f(X)=f(X+g)-f(X)$. Whether or not blocks repeat, for the remaining labeled list $g_1,\ldots,g_t$ we have
$$
L(A+g_1+\cdots+g_t)=
\sum_{J\subseteq\{1,\ldots,t\}}\left(\prod_{j\in J}\delta_{g_j}\right)L(A).
$$
Terms of order above five vanish. Orders four and five kill the cubic $C$. Translating those differences of $G$ from the origin to $A$ only adds mixed differences of orders at least four. These are nonnegative by the main certificate.

For orders zero through three, anchor.cpp tests every anchor up to signed coordinate permutations and every extra multiset of at most three blocks. Noncanonical prefixes can be skipped since adding another symbol to the sorted image of a prefix never increases its initial order statistics. Each color is processed once. For each subset of the eight signed slots, the color may be skipped or assigned to any vacant allowed slot. The entries for the full mask give exactly $F_4$. There are at most $2(4+3)3=42$ colors in these tests, so even $42^8$ bounds every slot count and the finite differences fit in signed 64-bit integers.

| Profile | Anchors of size 2, 3, 4 | Tests at orders 0 to 3 | Zero tests by order |
|---|---|---:|---|
| 1111 | 15, 7, 4 | 541,450 | 1, 1, 1, 1 |
| 211 | 2, 3, 3 | 166,600 | 1, 1, 1, 1 |

In both profiles all tested values are nonnegative. The single order-zero equality forces one anchor up to symmetry. The single order-one equality then forces every additional block to be the pair $(0,15)$. In the program the canonical equality anchors are block indices $(0,32)$ and $(0,0,8)$ respectively, with indexing local to this directory. The extremal counts after adding $m-4$ copies of $(0,15)$ are the following, up to signed permutations of the four coordinates and relabeling of the colors.

- For 1111, $n_0=m-3$, $n_{15}=m-1$, and $n_1=n_2=n_4=n_8=1$.
- For 211, $n_0=m-2$, $n_{15}=m-1$, and $n_2=n_4=n_9=1$.

The code checks zero residual at $m=4,\ldots,9$ along each of these lines. A polynomial of degree at most five with these six roots vanishes identically. This also proves sufficiency for all $m$.

## Independent sweep and replay

The optional sweep uses a different enumeration. Put $p_J=\frac12\sum_{\rm colors}\prod_{j\in J}a_j$ for the four sign columns. Each triple moment is an even integer. Indeed the product of the triple signs across colors is $(-1)^{3m}$, so the number of negatives has parity $m$. Under coordinate flips the signs of the four triple moments can be changed independently. Given desired sign multipliers $t_i$ for the triple excluding $i$, take the multiplier on coordinate $i$ equal to $t_i\prod_jt_j$. Permutations can therefore put the four triple moments in any sorted nonnegative convention.

The four coefficients in the display for $D$ are the corresponding triple moments divided by four. The sweep fixes the sorted triple moments $2d,2c,2b,2a$ and checks integrality of $D$ by parity of $a+b+c+d$. In each antipodal pair the excess count is fixed. Distributing all remaining pairs freely over eight positions visits every configuration up to symmetry, with possible repeats from stabilizers. Tested rows count these records, not distinct orbits. The full run for $4\le m\le34$ visited 1,548,727,541 records with 9,920 equalities. The small run stops at 16. The sweep independently uses a moment polynomial for $4G$. Its expansion follows from inclusion-exclusion on the partitions of the eight slots. For a block of size $k$, multiply the count of compatible colors by $(-1)^{k-1}(k-1)!$. The product of these factors over a partition implements distinctness by Möbius inversion. The script slot_identity.py checks the 68-term polynomial exactly, scaling the initial count by $2^8$ to avoid fractions. The sweep also cross-checks all records with $m\le5$ by a separate slot count.

All runs are deterministic. No random seed is used. Run from this directory with assertions enabled. The anchor rows are the part needed for the profile certificate. The optional sweeps provide independent checks at finite half-sizes.

~~~sh
g++ -O3 -std=c++17 anchor.cpp -o anchor
./anchor > replay_anchor.csv
cmp anchor.csv replay_anchor.csv
python3 slot_identity.py
g++ -O3 -std=c++17 sweep.cpp -o sweep
./sweep 16 > replay16.csv
cmp sweep16.csv replay16.csv
# Optional longer check
./sweep 34 > replay34.csv
cmp sweep34.csv replay34.csv
~~~

