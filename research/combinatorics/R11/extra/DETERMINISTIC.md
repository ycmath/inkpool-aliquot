# A sharp theorem for a single exact relation

Let a law on $n$ signs have uniform marginals on every four coordinates. Write $v_S=\mathbb E\prod_{i\in S}X_i$, and $V_5=\sum_{|S|=5}v_S^2$.

**Theorem.** If some nonempty product of signs is constant almost surely, then $V_5\le2$ at $n=9$ and $V_5\le4$ at $n=10$. These bounds are attained. Equivalently, any strict improvement must have support spanning the entire affine binary cube. This is a restriction on the support of an arbitrary real probability law. Uniformity on its support is unnecessary.

The proof changes which signs play the role of the observed state. A deterministic parity identifies complementary observables. On odd-sized halves this leaves one representative at each minimal degree. On even-sized halves the middle degree has two equally short realizations, so its weight doubles. Keeping that multiplicity is essential.

## The conditional expansion

Write $X$ for the $t$ coordinates in a fixed relation and $Y$ for the remaining $u=n-t$. By reversing one sign, take $\prod X_i=1$. Necessarily $t\ge5$. If $t\le9$, $X$ is uniform on that half-cube. Indeed each nonconstant character there has a representative $A$ of size $i\le\lfloor t/2\rfloor\le4$. Its expectation is zero. The reduced characters, one for each complement pair, are an orthonormal basis.

For $J$ of size $j\ge1$ expand $m_J(X)=\mathbb E[\chi_J(Y)\mid X]$ in that basis, with coefficients $v_{A\cup J}$. They vanish for $i+j<5$. Let $w_{ij}$ sum their squares at fixed $i,j$, over all $J$ of size $j$. Then
$$
V_5=\mathbf1_{t=5}+\sum_{i+j=5}(1+\mathbf1_{2i=t})w_{ij}.
$$
Indeed the two original characters in each complement pair agree on the support. For $2i<t$ the longer character cannot contribute unless the shorter one vanishes. In particular, $\sum_i w_{ij}=\sum_{|J|=j}\mathbb E m_J(X)^2$. When $t$ is even, the global flip $X\mapsto-X$ separates the terms with $i$ odd from those with $i$ even. This gives a way to isolate the information beyond a single conditional distribution.

## Nine signs

- **$t=5$.** Conditional on $X$, the four residual signs are pairwise uniform. Their density relative to uniform is $1+C(d+\sum_i b_i y_i)$, with $C=\prod y_i$. Compare $y$ and $-y$. Positivity gives $|\sum b_i y_i|\le1+dC$. Averaging squares on each parity under uniform measure yields $\sum b_i^2\le(1-|d|)^2$. Thus $V_5\le1+\mathbb E(\sum b_i^2+d^2)\le2$.
- **$t=6$.** Each of the three residual signs is conditionally unbiased. Let $a,b,c$ be the conditional pair moments, and $d$ the conditional triple moment. All three pair moments have only $i=3$, so all change sign at $-X$. Positivity, using the two opposite sign words with the same pair products, gives $1+a\alpha+b\beta+c\gamma\ge|d|$ for every $\alpha\beta\gamma=1$. Repeating at $-X$ implies $|a|+|b|+|c|\le1$, since the two lists of pair signs and their negatives exhaust all sign triples. Averaging over two signs at a time gives $|d|\le1-M$ with $M=\max(|a|,|b|,|c|)$. Thus $V_5\le\mathbb E[2(a^2+b^2+c^2)+d^2]\le\mathbb E[2M+(1-M)^2]\le2$.
- **$t=7$.** Only the conditional pair moment can enter, with multiplicity one. This gives $V_5\le1$.
- **$t=8$.** The sole remaining sign enters with multiplicity two. This gives $V_5\le2$.
- **$t=9$.** Every five-set has a four-set complement. Thus $V_5=0$.

## Ten signs

- **$t=5$.** The five residual signs are conditionally pairwise uniform. Their density is $D=1+F_3+F_4+F_5$, where each $F_j$ is the Fourier level $j$. Adding $D(-y)$ to the sum over the five neighbors of $y$ gives $6-2F_3-2F_4-6F_5\ge0$. Average under the conditional law, so each $F_j$ becomes its sum of squares. The three levels together cost at most three, giving $V_5\le4$.
- **$t=6$.** Let $D(x,y)$ denote the joint density relative to the uniform law on the half-cube times the uniform law on four residual signs. Let $C_{e,k}$ be the uniform average of $D(x,y)D((-1)^e x,y')$, with $y'$ uniform at distance $k$ from $y$. Every $C_{e,k}$ is nonnegative. Orthogonality gives the identity
$$
\tfrac32 C_{0,1}+\tfrac12 C_{0,3}+\tfrac34 C_{1,0}+\tfrac54 C_{1,4}
 =4-4w_{1,4}-w_{2,3}-2w_{3,2}-4w_{3,4}.
$$
For a coefficient with indices $i,j$, the four multipliers before weighting are $(4-2j)/4$, $(-1)^j(4-2j)/4$, $(-1)^i$, $(-1)^{i+j}$. The two omitted classes $(2,4)$ and $(3,3)$ have zero net multiplier. The result follows since $V_5=w_{1,4}+w_{2,3}+2w_{3,2}$.
- **$t=7$.** The three residual signs are each conditionally unbiased. The largest atom of their law has probability at most $1/2$. Its density has mean square at most four under the uniform law. Subtract the constant coefficient to get $V_5\le3$.
- **$t=8$.** Let $a,b$ be the two conditional means and $c$ the pair moment. Both means have only $i=4$, hence are unchanged by $X\mapsto-X$. In both states the interval for the pair moment is $[-1+|a+b|,1-|a-b|]$. Thus $c_\mathrm{odd}=(c(X)-c(-X))/2$ has absolute value at most $1-M$ for $M=\max(|a|,|b|)$. This isolates $i=3$ for the pair. Therefore $V_5=\mathbb E[2(a^2+b^2)+c_\mathrm{odd}^2]\le \mathbb E[4M^2+(1-M)^2]\le4$.
- **$t=9$.** The last sign can contribute at most one by Parseval.
- **$t=10$.** Here $X$ need not be uniform. Relative to the uniform parity half, the density is $1+P$, with only degree five in $P$. Positivity at $x,-x$ gives $|P|\le1$. The middle degree doubles so $V_5\le2$.

## Witnesses and the first obstruction to improving them

Number the coordinates from zero and represent subsets by binary masks. At nine signs take the uniform law with positive products at masks 31 and 227. At ten signs impose masks 937, 818 and 964. The first nonzero binary span has weights $5,5,6$ and the second has weights $5,5,5,5,6,6,8$. The two laws are uniform on 128 words in both cases. Fourier expansion of the product of the factors $1+\chi_S$ verifies the marginals and objectives.

For any four-wise law with density $D$ relative to uniform, its odd part $O=(D(x)-D(-x))/2$ satisfies
$$
 V_5\le\mathbb E_{\rm unif} O^2\le\tfrac12\mathbb E_{\rm unif}D^2
       =2^{n-1}\sum_x p(x)^2 .
$$
Thus either strict improvement needs inverse collision probability strictly below 128 and no deterministic product at all. This does not exclude nonuniform distributions of larger support.

## A second obstruction from the periods of the density

Call the Fourier rank of a law the dimension over the binary field of the span of all sets with nonzero Fourier coefficient, represented by their indicator vectors. Its period space consists of the simultaneous sign reversals leaving the density unchanged. By Fourier inversion this space is the orthogonal complement of the Fourier span.

**Finite lemma.** Any law of Fourier rank at most seven at $n=9$, or at most five at $n=10$, has maximum atom at most $1/128$. Hence its fifth sum is at most 2 or 4, respectively, by the odd-part bound above. This conclusion does not need a deterministic relation.

Take $k=7$ or $5$ as stated and enlarge the Fourier span to a $k$-dimensional subspace $H$. Permute coordinates to put $H$ in graph form
$$
 H=\{(i,Bi):i\in\mathbb F_2^k\}.
$$
Sort the $k$ columns of $B$ freely by permuting the first $k$ positions. The density is constant on cosets of $H^\perp$. Passing to these cosets gives a probability law $q$ on $k$ bits whose character at index $i$ has mean $v_{(i,Bi)}$. Thus each original atom has mass $q(z)/2^{n-k}$. It suffices to show $q(z)\le2^{3-k}$, and translation reduces to $z=0$ while preserving all zero constraints.

Let $C$ consist of nonzero indices $i$ with $|i|+|Bi|\le4$. If $C$ contains the nonzero part of a subspace of dimension $k-3$, its characters must all have mean zero. The associated $k-3$ sign products are jointly uniform by Fourier inversion, which gives the required atom bound. An exhaustive scan of the sorted column multisets verifies this for 116 of the 120 matrices at $(9,7)$ and all 376,992 matrices at $(10,5)$. The recursive search picks the smallest prospective nonzero vector and then pairs vectors differing by that vector. Only the returned basis is needed, and every claimed basis is checked by expanding its full binary span.

The four remaining cases have linear certificates in lp.txt. Each line gives the seven column labels of $B$, a positive denominator $d$, then pairs of character index and integer coefficient $a_i$. The verifier checks $a_0=d$ and that all other indices lie in $C$. On every binary word $z$ of length seven it checks
$$
 \sum_i a_i\chi_i(z)\ge16d\,\mathbf1_{z=0}.
$$
Expectation gives $q(0)\le1/16$ as required. These coefficients were found by numerical linear programming and rational reconstruction. Only the independent integer checks are used for the proof.

The two obstructions are different. A strict improvement needs no fixed product and very few period symmetries. At nine signs even two independent periods prevent a strict improvement.

## Reproduction and failed approach

Run Python 3.10 or later with assertions enabled in this directory. The deterministic command is **python3 check.py | diff -u check.out -**. It uses no seed or nonstandard libraries. Outputs are written to stdout. The program checks both witnesses, the six-coefficient identity and all sorted matrices in the finite lemma. Numerical searches and failed subspace attempts are not needed for replay.

| Approach | Failure or limitation | Replacement |
|---|---|---|
| Ignore complementary multiplicity | Underestimates middle-degree information for even parity length | Keep both copies and compare at opposite observed states |
| Insist on a low-weight subspace for each rank-seven case at nine signs | Four matrix types were not covered by that test | Four explicit linear certificates over 128 words |
| Try to extend the maximum-atom method to arbitrary periods | At nine signs the same local linear bound can exceed the required cap for a single period of weight four or six | A higher rank argument must use more than a maximum-atom estimate |
