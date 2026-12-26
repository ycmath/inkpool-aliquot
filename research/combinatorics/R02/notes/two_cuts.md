# A sharp bound for two cut types, with arbitrary multiplicities

On $2m$ colors take $s$ labeled balanced cuts, $2\le s\le m$. Let $F_s$ count lists of pairwise disjoint unordered edges, one crossing its prescribed cut at each label. Write $(m)_s=m!/(m-s)!$, $\Delta_s=(m)_s^2-F_s$, and $S=\sum_{i<j}h_{ij}$, where $h_{ij}$ counts edges crossing cut $i$ but missing cut $j$. If one side of each cut differs by $d$ exchanges, $h_{ij}=2d(m-d)$.

**Conjecture for arbitrary cuts.** The following coefficient is optimal if the inequality holds.
$$
\frac{\Delta_s}{(m)_s^2}\le \frac{S}{m^2(m-1)(m-s+1)}.
$$

**Theorem.** The inequality holds whenever at most two unoriented cuts occur, with any multiplicities. It is an equality if one cut occurs just once.

**Proof.** Take $p$ copies of $A$ followed by $q$ copies of $B$, with $p+q=s$, $p,q\ge1$. The first $p$ edges have $(m)_p^2$ choices. Under their uniform law, the used colors on the two sides of $A$ are independent uniform $p$-subsets. Write $Z$ for the number of used colors on one side of $B$ minus $p$. Each of the two hypergeometric counts contributing to this number has variance $p(m-p)d(m-d)/[m^2(m-1)]$, and their means sum to $p$. Consequently
$$
\mathbb E Z^2=\frac{p(m-p)h_{AB}}{m^2(m-1)}.
$$
The remaining side sizes of $B$ are $m-p\pm Z$. Put $L=m-s+1$, $U=m-p$ and $f(x)=\prod_{r=L}^U (1-x/r^2)_+$, where $y_+=\max(y,0)$. The conditional number of completions divided by $(m-p)_q^2$ is $f(Z^2)$. For $0\le x<L^2$ the second derivative of $f$ is nonnegative by the product rule. At $L^2$ the slope increases to zero and $f$ stays zero thereafter. Thus $1-f$ is concave and vanishes at zero. Since $Z^2$ is an integer,
$$
1-f(Z^2)\le Z^2[1-f(1)]=Z^2\frac{q}{LU},
$$
by telescoping the product at one. Taking expectations gives the claimed result with $S=pq h_{AB}$. For $p=1$, $Z^2\in\{0,1\}$, giving equality. The labels can be reordered, so $q=1$ works as well. Identical cuts give zero on both sides. $\square$

## Exact finite check for ten colors

The deterministic program verify_five.cpp fixes $A$ and one representative $B$ at each distance $h_{AB}=0,8,12$. Permutations preserving $A$ act transitively within each such class of unoriented cuts. The remaining cuts are unordered multisets drawn from all 126 possibilities. For each pair of first edges, the six residual colors support a direct lookup of the remaining two- or three-edge count. The file five.tsv records the results. No random seed is used.

| Labels | Representatives checked | Minimum $\Delta_s/S$ for $S>0$ | Maximum |
|---|---:|---:|---:|
| 4 | 24,003 | $458/9$ | 72 |
| 5 | 1,024,128 | $1046/15$ | 144 |

Run with assertions enabled.

```sh
g++ -O3 -std=c++17 verify_five.cpp -o verify_five
./verify_five > five.tsv
```

## A stronger one-step estimate fails

For a prefix of $j$ arbitrary cuts $A_i$ and a proposed next cut $C$, put $Z_C(M)$ equal to the number of used colors in one side of $C$ minus $j$ for a disjoint prefix assignment $M$. The tempting extension of the variance calculation would give
$$
\sum_M Z_C(M)^2 \le
\frac{(m)_j^2(m-j)}{m^2(m-1)}\sum_{i=1}^j h_{A_i C}.
$$
For $m=4$, take the three prefix sides $0124,0236,0234$ and the next side $0124$. Here the left side is $192$ and the right side is $168$. The first figure can be checked by iterating over the three crossing edges and counting the unused pairs that lie on a common side of $C$. This rules out the stronger local estimate. It does not contradict the conjecture on the full deficit.
