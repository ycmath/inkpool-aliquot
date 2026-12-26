# Rank loss, triple sources and quadratic cancellation

This supplementary proof uses only the two-color and four-color setting of RECONSTRUCTION.md. Counts are for a fixed profile. All vector spaces and ranks below are over $\mathbb F_2$.

## Turning moments into random binary systems

At a four-color vertex pad missing slots by pinned zeros, assigning them any existing type. At an isolated vertex choose an arbitrary type. A vertex using three distinct types is called special. Its four slots have types $A,A,B,C$, where $C=A+B$ as character indices. The zero-sum rule on its bits is
$$
               x_B=x_C=x_A+x_{A'}=p_v .
$$
The three nonzero words each have absolute moment $1/3$. Activate this vertex with probability $1/3$, keeping its rule. Otherwise pin all its slots to zero.

At each other four-color vertex choose a uniform pairing of the four slots, splitting the vertex into the two chosen pairs. Require the bits of a pair to agree. If their types differ require both zero. At a two-color vertex use its unique pair. Make all choices independently. Remove edges incident to pinned slots from inactive special vertices, fixing their bits to zero everywhere else. Retain mismatched pairs as vertices in the resulting graph $G'$, with both their bits constrained to zero. Dummy slots have fixed zero bits.

For each outcome let $K$ denote the permitted binary assignments in this **random** graph. Membership of a fixed edge set in $K$ has probability equal to the magnitude of its coefficient in (1) of RECONSTRUCTION.md, taken as zero when absent. Indeed, a selected equal pair at an ordinary four-vertex is matched with probability $1/3$. All four selected pass with probability one for identical types, $1/3$ for two pairs of equal types, and zero otherwise.

Write $\nu(H)=|E(H)|-|V(H)|+c(H)$ for the cycle rank of a graph, including isolated vertices in the component count $c(H)$. Put $\nu=\nu(G')$. On $K$ define the bit
$$
 Q(x)=g\cdot x+|p(x)|/2+\sum_{v\in D}u_v(x)w_v(x)\pmod2.
$$
Here $D$ indexes ordinary four-color vertices with two types, each appearing twice, where both same-type pairs were matched. The two pair bits are $u_v,w_v$. Vertices with pins may be included with their zero factors. The number of selected triples $|p|$ is even. Equation (1) gives
$$
 \frac{F_E}{C_E}=\mathbb E\,S,\qquad S=\sum_{x\in K}(-1)^{Q(x)}.
$$
Notice that $S$ can be negative. The expectation above is nonnegative.

To express the denominator, let $\rho_X$ be the product of common-cut moment magnitudes over the vertices for the edge set $X$. It vanishes unless $X$ is even. Otherwise it is $3^{-b(X)}$, where $b(X)$ counts four-color vertices with two selected slots. If $d_4(X)$ counts special vertices with four selected slots, the probability that $X$ belongs to the cycle space of $G'$ is $\rho_X3^{-d_4(X)}$. Thus the exact deficit is
$$
 \frac{N_E-F_E}{C_E}=
 \sum_X \rho_X(1-3^{-d_4(X)})+
 \mathbb E\big[2^\nu(1-S/2^\nu)\big]. \tag{4}
$$

## Exterior bits and a quantitative witness bound

Let $A$ collect all the parity and pin equations on $G'$, so $K=\ker A$. For a spanning forest $T$, $A_T$ has independent columns. Otherwise their dependence would give a nonempty admissible forest, impossible since no admissible vertex word has weight one. Project $A_{E(G')\setminus T}$ modulo the column space of $A_T$, obtaining a matrix $H_T$. A vector of exterior bits has a unique extension precisely when it is killed by $H_T$. Consequently
$$
 \delta=\operatorname{rank}H_T=\nu-\dim K,\qquad
 \Pr(\text{extension for uniform exterior bits})=2^{-\delta}.
$$

There is also a signed local bound. Let $b$ count nonextending singleton exterior bits. Each extending singleton has a unique lift, necessarily the corresponding fundamental cycle since no attached nonempty forest can survive. Let $n$ count negative singleton lifts, and $p_2$ count unordered pairs of extending singletons with polar interaction $Q(x+y)+Q(x)+Q(y)=1$. Then
$$
       1-S/2^\nu\le b/2+n+p_2/2. \tag{5}
$$
For an exterior choice score $0$ on failure to extend, and $(-1)^{Q(x)}$ on success. Exactly one chosen nonextending singleton forces score zero. At least two such singletons cover the worst possible loss of two. With none present the sign is determined by a quadratic polynomial in the chosen singletons. Each chosen negative singleton or selected interacting pair costs at most two. Averaging independent fair exterior bits gives (5). Its coefficients are attained separately by one incompatible cycle, one negative ordinary cycle and two positive cycles meeting at an interacting two-pair vertex, respectively.

## A formula independent of the spanning forest

Split each active special vertex into three nodes, one for each type. Also split each mismatched ordinary pair into two nodes. Keep every resulting node even when isolated. Write $L$ for the resulting graph. All its components are paths, cycles or isolated points. A special vertex contributes one binary source $p_v$ to the parity equation at each of its three nodes. All other nodes require even parity.

Let $s$ be the number of active special vertices, $t$ the number of mismatched ordinary pairs, and $\ell=c(L)$. The $\ell$-by-$s$ matrix $M$ has entry $M_{iv}$ equal to the number of nodes of special vertex $v$ in component $i$ modulo two. Requiring even total source at each component is exactly $Mp=0$. It suffices as well, since sources of even total on a connected component can be joined along a spanning tree. Each compatible choice has $2^{\nu(L)}$ lifts, giving
$$
 \dim K=\nu(L)+d,\quad d=\dim\ker M,\qquad
 \delta=\beta-d,\quad \beta=\nu-\nu(L)=2s+t-\ell+c(G'). \tag{6}
$$
Thus some choices lost on splitting are recovered through compatible systems of triples. In particular, separate incompatible cycles need not contribute independent rank losses.

## Quadratic cancellation

Write $B(x,y)=Q(x+y)+Q(x)+Q(y)$ and $r=\operatorname{rank} B$ on $K$. Then
$$
 \frac{S}{2^\nu}\in\{0,\ \pm 2^{-\delta-r/2}\}. \tag{7}
$$
Indeed, square the sum and substitute $y=x+z$. The inner sum over $x$ vanishes unless $z$ lies in the radical of $B$. On that radical $Q$ is linear, giving either zero or the size of the radical. This proves (7), with zero exactly when that linear form is nontrivial. The bound improves to $2^{-\beta/2}$ in the absence of the last term in $Q$.

**Proof of the improvement.** Put $P=\ker M$, $h=\dim(P\cap P^\perp)$. The polar form of half the weight on even binary words is their dot product. Since the source map from $K$ onto $P$ is surjective, its pullback has rank $d-h$. We claim
$$
                   d+h\le\beta. \tag{8}
$$
Observe $d+h=s-\operatorname{rank}(MM^{\mathsf T})$, by restricting $M$ to the image of $M^{\mathsf T}$. Make a hypergraph whose $\ell$ vertices are the components of $L$. For each special vertex join the three components carrying its three split nodes, allowing repetition. Each mismatched ordinary pair also joins its two components. The resulting number of components is $c(G')$.

Keep only the $u$ triples of three distinct components. The remaining hypergraph has $c_0\le c(G')+s-u+t$ components, since deleting a repeated triple or a pair can raise the component count by at most one. Write $U$ for the matrix of the $u$ distinct-node columns, with repetitions of identical columns allowed. The remaining columns of $M$ are standard basis vectors. Let $J$ index those standard basis vectors occurring oddly often. Then
$$
 MM^{\mathsf T}=RR^{\mathsf T},\qquad R=[U,\ I_J].
$$
Start with the independent columns $I_J$. In each component of the remaining hypergraph not meeting $J$, start also with one reached vertex, without adding a column. Traverse triples meeting a reached vertex and containing an unreached one. Each such column adds an independent vector, and reaches at most two new vertices. It follows that $2\operatorname{rank}R\ge \ell+|J|-c_0$. The rank inequality for a product now yields
$$
 \operatorname{rank}(MM^{\mathsf T})
 \ge 2\operatorname{rank}R-u-|J|
 \ge\ell-c_0-u
 \ge\ell-c(G')-s-t.
$$
This proves (8) using (6). In the absence of interacting pairs, (7) is bounded by $2^{-\beta+(d+h)/2}\le2^{-\beta/2}$. In general, if the polar form of the last sum in $Q$ has rank $2e$, with $e\le|D|$, it can lower the rank by at most $2e$. Thus
$$
 \boxed{\ |S|/2^\nu\le\min(2^{-\delta},2^{-\beta/2+e})\ }. \tag{9}
$$

## Sharpness on the oriented path family

Use the family in RECONSTRUCTION.md, with $a\ge2$ four-color blocks and any path subdivision length. Condition on all special vertices being active. Then $L$ has one common path and one private satellite path at each block. The matrix $M$ consists of one row of ones and $a$ zero rows. Here $\nu=\beta=a$, $d=a-1$ and $\delta=1$, no matter how many vertex-disjoint incompatible cycles occur. There are no interacting two-pair vertices. The sources are exactly the vectors of even weight. The resulting signed sum is
$$
 S=\mathrm{Re}\prod_{j=1}^a(1+\mathrm i\sigma_j)
   = 2^{a/2}\cos\!\left(\frac{\pi}{4}\sum_j \sigma_j\right).
$$
With even $a$ and equally many signs of either kind, the second bound in (9) holds with equality. For example, at $a=4$ with all signs positive the sum is negative. These are conditional signed sums. The positive full profile counts after averaging are given by (3) in the other note.


## Why the interaction term in (9) matters

Take three special blocks of the same chain. Pass both chain links through one additional four-color block. The two incidences on each link there share a type, with different types between the two links. Condition on activation of all specials and selection of the same-type matching at the additional block. After the split there are again three independent satellite cycles, and the two link bits $x,y$ give
$$
 p=(x,x+y,y),\qquad |p|/2=x+y+xy\pmod2 .
$$
The extra block contributes $xy$. Reversing one satellite edge at each end contributes $x+y$. All phases therefore cancel, giving $S=4$ and $|S|/2^\nu=1/2>2^{-3/2}$. This is a valid loopless profile and a conditional comparison. In particular, simply removing $e$ from (9) would be false.

## Interpretation of the finite tests

The optional script rank_loss.py includes abstract slot connections as well as the preceding conditioned example. Its basic configurations pair all slots of layouts with A denoting a retained special vertex, B a mismatched pair, C an ordinary pair and D an interacting double pair. Abstract connections allow loops and independently assigned signs, including cases that need not be physical profiles. The rank identities and the quadratic inequalities are algebraic and continue to apply to these test systems. The explicitly constructed last example is a physical profile. Among 1,024 sign choices there, 256 require retaining the interaction correction. The integer checks also cover all-active path lengths two through thirteen, indexed by the number of negative signs.

