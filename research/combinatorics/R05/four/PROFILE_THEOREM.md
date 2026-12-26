# A profile inequality from cycle spaces

This independent argument concerns balanced cuts on disjoint blocks of two or four colors. It establishes a bound after conditioning on the unordered list of blocks, even when the weights of individual pairings exceed one.

## Definitions and claim

There are $s$ labeled cuts on $2m$ colors. A valid list chooses an unordered crossing edge for each label and uses no color twice. Partition the colors into blocks of sizes $n_v\in\{2,4\}$. Every cut splits every block equally. In fact it suffices for this to hold on the blocks where that label occurs in the profile being tested.

Fix a profile $t$ giving the unordered pair of blocks for every label. Regard it as a multigraph $G=(V,E)$ with $s$ distinct edges. A loop has two incidence slots at the same vertex. Write $\ell$ for the number of loops and $d_v$ for degrees, counting both slots of a loop. Assume $d_v\le n_v$ as other profiles are impossible.

Let $F_t$ count valid lists with this profile. Let $N_t$ count them under one common balanced cut used by every label, respecting every block. Equivalently $N_t$ counts pairs of injections with profile $t$ into the $m$ indices obtained by allocating $n_v/2$ indices to each block. The equivalence follows by indexing the positive and negative colors of the common cut separately within each block.

**Theorem.** For every such profile, $0\le F_t\le N_t$. Equality $F_t=N_t$ has the following characterization.

1. At each block, all slots on edges belonging to cycles use the same local cut up to complement.
2. Choose that local cut as a reference at each block. Each incidence slot $h$ on a cycle then has a relative sign $\epsilon_h\in\{-1,1\}$. For every simple cycle, the product of the relative signs on its slots is $+1$.

Loops and pairs of parallel edges count as simple cycles of lengths one and two. Both conditions are independent of reference orientations. An equivalent formulation allows one to reverse the reference at each block so that the relative signs at the two ends of every cyclic edge agree. Choose the reversals along a spanning forest and check the remaining edges on their fundamental cycles.

## Local moments

Independently at each vertex assign the $d_v$ slots injectively and uniformly to its $n_v$ colors. For $S\subseteq E$ let $S_v$ be its slots at $v$, including both slots of selected loops. Write $\mu_v(S_v)$ for the moment of the assigned signs on these slots, using the sign function prescribed by each slot's edge. Expanding the crossing indicators gives
$$
 F_t=C\sum_{S\subseteq E}\xi_S,\quad
 C=2^{-s-\ell}\prod_v(n_v)_{d_v},\quad
 \xi_S=(-1)^{|S|}\prod_v\mu_v(S_v).
$$
Every unordered loop has two ordered assignments, which explains $2^{-\ell}$.

At a two-color vertex the only nonempty nonzero moment uses both slots and has absolute value one. At a four-color vertex identify the colors with $\mathbb F_2^2$. The three balanced types up to complement are its three nontrivial characters. Write each sign as a relative sign times the chosen character. The local moments below omit the multiplicative relative signs.

| Slots | Types | Moment |
|---|---|---:|
| None | Any | 1 |
| One | Any | 0 |
| Two | Identical | $-1/3$ |
| Three | Distinct | $1/3$ |
| Four | All identical | 1 |
| Four | Two pairs | $-1/3$ |

All omitted cases vanish by translating all sampled colors, since the character indices have nonzero sum. At two equal slots the distinct draws have correlation $-1/3$. For three different characters, inclusion–exclusion over coincident draws leaves twice the sum over the common diagonal, giving $8/24=1/3$. For four equal characters the product over all colors is one. For two pairs, multiply by the product over all colors of the second character. This leaves the two-slot moment of the character product, which is **$-1/3$**. Its absolute value is $1/3$, as used in the counting argument below.

Under the common cut, only Eulerian subsets survive. All terms are nonnegative since the local signs $(-1)^{|S_v|/2}$ cancel the edge sign. Define
$$
 \rho_S=\mathbf 1_{\{S\ {\rm Eulerian}\}}3^{-|\{v:n_v=4,\ |S_v|=2\}|},
 \qquad N_t=C\sum_S\rho_S .
$$
In particular $N_t>0$.

## The random graph and binary constraints

Pad a vertex to its block size with dummy slots that are always zero in a selected edge set. Use types already present for padding, choosing arbitrarily if the block is isolated. Call a four-vertex special if all three types occur. Its slots are $a,b,c,d$, with $a,b$ the repeated type. The local support of absolute moments consists of
$$
 \varnothing,\quad ab,\quad acd,\quad bcd.
$$
These four words form a binary linear space given by $x_c=x_d=x_a+x_b$ over $\mathbb F_2$. Each nonzero word has weight $1/3$.

Make the following independent choices.

- At each ordinary four-vertex, choose a uniform perfect matching of its four slots and split it into two vertices, one for each matched pair. At a two-vertex keep the unique pair.
- Retain each special vertex with probability $1/3$ and delete the others, removing all their incident edges. At surviving vertices, removed slots are fixed to zero, just like dummy slots.

Let $G'$ be the resulting graph. Identify edge vectors with subsets of the original edges, extending by zero. Write $Z$ for the cycle space of $G'$ and $K$ for the binary linear space defined by these local rules.

- At every split vertex or two-vertex the two slots are both zero or both one. The latter choice requires identical types.
- At every retained special vertex use the displayed two equations.

For every fixed $S$ the probability that it belongs to $K$ equals $|\xi_S|$. At an ordinary four-vertex a prescribed pair of identical types is matched with probability $1/3$. If all four are selected, the probability of matching equal types is one for four identical types, $1/3$ for two pairs, and zero for multiplicities three and one. At a special vertex the survival probability provides exactly its required weight. Thus
$$
 \mathbb E |K|=\sum_S|\xi_S|,\qquad
 \mathbb E |Z|=\sum_S\gamma_S,\qquad
 \gamma_S=\rho_S\,3^{-|\{v\ {\rm special}:|S_v|=4\}|}.
$$
The second formula uses parity at retained special vertices in place of their special equations.

## Why a forest suffices

In any finite multigraph, a binary linear space $K$ of edge subsets whose nonzero elements have no vertex of degree one satisfies $\dim K\le\dim Z$, where $Z$ is the cycle space. Indeed projection onto the edges outside a spanning forest is injective on $K$. A nonzero element of the kernel would be a nonempty forest without a leaf. The cycle space projects bijectively by the fundamental cycle basis.

Equality of dimensions forces $K=Z$. For any simple cycle extend all but one of its edges to a spanning forest. Surjectivity realizes a vector of $K$ whose sole nonforest edge is the omitted edge. The only nonempty subset of this unicyclic graph with no degree-one vertex and with that edge is the cycle itself. The simple cycles span $Z$. This proof also handles loops and parallel edges.

The local rules in $K$ exclude words of weight one. Consequently the exact deficit is a sum of three nonnegative quantities,
$$
 \boxed{\frac{N_t-F_t}{C}=
 \sum_S(\rho_S-\gamma_S)
 +\mathbb E\big(2^{\dim Z}-2^{\dim K}\big)
 +2\sum_{\xi_S<0}|\xi_S| .}
$$
The first term counts the additional cost of using four ports at a special block. The second measures missing independent binary choices. The third records cancellation of signs. The fact that $K$ need not be a subspace of $Z$ is essential here. Projection supplies a dimension comparison without requiring inclusion.

## Equality and quantitative witnesses

Suppose a simple cycle $A$ contains a pair of different types at some vertex. Write $h(A)$ for the number of four-color vertices on the cycle. The event that each ordinary vertex matches the two cycle slots and every special vertex on the cycle survives has probability $3^{-h(A)}$. On that event $A$ gives a simple cycle of $G'$ outside $K$. The dimension gap is strict by the forest lemma. Thus $(N_t-F_t)/C\ge3^{-h(A)}$. When the types agree on the cycle but the product of relative signs is negative, its term is $\xi_A=-3^{-h(A)}$, and the lower bound is $2\cdot3^{-h(A)}$.

It remains to treat a vertex having different types on cyclic slots though no simple cycle uses different types there. Take a cycle through each of two such slots. These cycles use disjoint pairs of slots at that vertex, so the vertex has degree four. Their symmetric difference supplies an Eulerian set $S$ using all four slots. If any special vertex uses all four slots in $S$, the first gap term is at least $(2/3)\rho_S$. Otherwise $S\in Z$ with probability $\rho_S$. There are two distinct type pairs at the indicated ordinary vertex. The chosen matching there is incompatible with equal types with probability $2/3$, independently of $S\in Z$ since all four slots are selected. Then $S\notin K$, so the dimension gap is strict. This gives the same lower bound $(2/3)\rho_S$.

Conversely suppose the two conditions hold. Every Eulerian subset decomposes into edge-disjoint simple cycles. At each active vertex its slots all use the same type, and the sign product over all its edges is positive. Therefore $\xi_S=\rho_S$ on those subsets. The bound $\sum_S|\xi_S|\le\sum_S\rho_S$ then forces the remaining terms to vanish. This proves the claimed equality characterization.

## Interpretation

To count globally, first draw a profile with probability $N_t/(m)_s^2$, then give it weight $F_t/N_t\in[0,1]$. Its average equals the normalized count. This conclusion is conditional on the coarse profile and makes no assertion that every fine pairing weight is itself at most one. The argument also does not give the stronger triple-retention bound.

All identities concern finite graphs and can be checked using integer arithmetic after clearing factors of three and powers of two.
