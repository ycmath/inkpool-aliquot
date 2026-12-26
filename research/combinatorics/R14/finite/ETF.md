# A sharp first denominator and an equiangular family

For n = 9, 10 let a probability law on n signs be uniform on every set of four. Denote the sum of squares of its order-five product means by $V_5$. A multiset of size $N$ represents a law by giving each entry mass $1/N$, including repetitions. Equivalently every atom is an integer multiple of $1/N$.

**Theorem.** If the law admits such a representation with $N\le128$, then $N=128$. The exact maxima in this class are
$$
 V_5=9/4\quad(n=9),\qquad V_5=4\quad(n=10).
$$
On nine signs the equality cases have an equiangular description given in §4. In particular, the unrestricted supremum on nine signs is at least $9/4$, exceeding the benchmark $2$. This proof applies to a common denominator, not merely to the number of distinct atoms.

## 1. Lift and the possible denominators

Write $m=n+1$. Lift the signs $X$ to $Y=(U,UX)$ using an independent fair sign $U$. This law on $m$ signs is antipodally symmetric and uniform on every set of five coordinates. Indeed odd products vanish and even products of order at most four reduce to nonconstant products of at most four original signs. On even coordinate sets $A$ write $a_A=E\chi_A(Y)$ and $L_i=\sum_{|A|=i}a_A^2$. Its density with respect to uniform is
$$
 D=1+F_6+F_8+F_{10},\qquad F_i=\sum_{|A|=i} a_A\chi_A.
$$
Every point of the folded cube, where a word and its opposite are identified, is equivalent to an original word. Any coordinate $r$ can be used as reference by returning $(Y_iY_r)_{i\ne r}$. The resulting $V_5$ is the sum of the $a_A^2$ for six-sets containing $r$.

Let $A$ also denote the adjacency operator on the cube when used on functions. Each level $i$ has multiplier $m-2i$. In particular
$$
 0\le E[AD(Y)]=m-(12-m)L_6-(16-m)L_8-(20-m)L_{10}.
$$
Thus $1+L_6+L_8+L_{10}\le 12/(12-m)$. The left side is $2^n\sum_x\nu(x)^2\ge 2^n/N$. Both dimensions imply $N\ge256/3$. A uniform four-coordinate marginal forces $16\mid N$, leaving $96,112,128$.

## 2. The cubic identity for every eight-set

For any eight coordinates, the density in those eight coordinates is $D_8=1+Z$ with
$$
 Z(u)=\left(\prod_{i=1}^8 u_i\right)\left(c+\sum_{i<j} b_{ij}u_i u_j\right),
$$
where $c$ is the corresponding order-eight coefficient and $b_{ij}$ the order-six coefficient omitting $i,j$. Under **uniform** averaging $E_0 Z=E_0 Z^3=0$ because three quadratic factors have degree at most six and cannot cancel the full product. The integer multiplicity at $u$ in the lifted array is $K=(N/128)D_8$. Put $q=N/128$. Expanding the cubic yields
$$
 E_0[K(K-1)(K-2)]=(1-q)(2q(1+q)-3E_0 K^2)\ge0.\tag{1}
$$

At $N=112$, $q=7/8$. Each six-coordinate multiplicity equals $\tfrac72(1\pm b_{ij})$, so $7b_{ij}$ is odd. Thus $E_0K^2\ge(49+28)/64=77/64$, while (1) gives at most $70/64$. This excludes $112$.

At $N=96$ all $3b_{ij}$ are integers by the same six-coordinate test. Since $4K=3+3Z$, also $3c$ is an integer. For any $u$, summing the eight neighboring densities gives $8-4Z(u)-4c\prod_i u_i\ge0$. Therefore $Z\le2+|c|$. If $|c|<1$ then $K\le 11/4$ and hence $K\le2$. Equality in (1) now gives $E_0K^2=7/8$ and
$$
 9(c^2+\sum b_{ij}^2)=5.
$$
If $|c|=1$ all $b_{ij}$ vanish by the low-order constraints, since each such product agrees up to sign with a pair. This gives $9$ in place of $5$.

Let $L=9L_6$, $V=9L_8$, and $f$ count eight-sets with $|c|=1$. Both $L,V$ are integers and $V\ge9f$. Sum the panel identities and apply adjacency positivity.

* For $m=10$, $6L+V=225+4f$ and $2L+6V\le90$, so $17V+4f\le45$. Hence $f=0$, $V\le2$ and $V\equiv3\pmod6$, a contradiction.
* For $m=11$, $10L+V=825+4f$ and $L+5V\le99$, so $49V+4f\le165$. Hence $f=0$, $V\le3$ and $V\equiv5\pmod{10}$, a contradiction.

This proves the first denominator claim.

## 3. What a repeated word forces

At $N=128$, (1) has right side zero. Every eight-coordinate multiplicity is therefore at most two. The folded multiplicity of a word is exactly its multiplicity at either representative in the lifted array. No word occurs three times.

Suppose a folded word $x$ occurs twice. Distinct folded words $y$ at positive mass have folded Hamming distance $d(x,y)\ge m-7$, since agreement on eight positions with either representative of $x$ would create an eight-coordinate multiplicity of at least three. Let $n_d$ count folded entries at distance $d$ from $x$, including repetitions. The first three even moments of the inner product with a fixed representative of $x$ give
$$
 \sum n_d=128,\qquad \sum n_d(m-2d)^2=128m,\qquad
 \sum n_d(m-2d)^4=128(3m^2-2m).
$$
These are the usual independent sign moments by strength four. Here $n_0=2$.

For $m=11$ the only other distances are 4 and 5. The first two equations already force $n_4=130>126$. Thus in ten original signs there is no repeated entry.

For $m=10$ the only other distances are 3, 4 and 5. The unique solution is $(n_3,n_4,n_5)=(60,30,36)$. Exactly 32 entries have the same parity as the repeated one. Parity is well-defined on this folded cube. All repeated entries must have that same minority parity. Let $d_2$ count distinct repeated entries. Then $d_2\le16$, and the absolute expectation of the full product on the lifted ten signs is $1/2$. On the original nine signs this is the absolute order-nine coefficient, for every reference.

On either original cube, with $V_i$ the level energies, one has by Fourier inversion
$$
 V_5+V_7+V_9=2^{n-1}\left(\sum_x\nu(x)^2-\sum_x\nu(x)\nu(-x)\right)
 \le 2^{n-1}(128+2d_2)/128^2.
$$
For a simple array this gives $2$ or $4$ as appropriate. For a repeated nine-sign array we obtain
$$
 V_5\le 2+d_2/32-1/4\le9/4.
$$

## 4. Equiangular holes give all nine-sign equality cases

Equality requires $d_2=16$. Change signs if necessary to make the 32 minority entries even. Their 16 distinct folded words form a set $B$. Any two have folded distance 4 by the distance condition and parity. Their odd neighborhoods of size ten are disjoint and contain no array entries. Of the 256 odd folded words, exactly 96 remain, so all are used once. The unnormalized multiplicity function is exactly
$$
 w=\mathbf 1_{\rm odd}+(2I-A)\mathbf 1_B .
$$

Conversely, any such $B$ gives nonnegative $w$ of total mass 128. Choose representatives as the rows of a $16\times10$ sign matrix $R$. Distinct rows have inner product $\pm2$. Hence
$$
 \|R^TR\|_F^2=16\cdot100+16\cdot15\cdot4=2560
 =10\cdot16^2.
$$
The diagonal alone contributes 2560, so the columns are orthogonal. All pair sums on $B$ vanish. The adjacency multiplier of $2I-A$ is $2i-8$ on even level $i$. This kills level 4 identically and level 2 is zero by column orthogonality. Level 8 also vanishes on $B$ by complementation since $B$ is even. Thus the construction has the required strength, with $V_7=0$ for every reference. The original antipodal collision term is zero because it corresponds to changing the reference sign alone, and the support of $w$ has no adjacent folded words. All inequalities giving $9/4$ are equalities.

For an explicit $B$, take the ten labels $T=\{0,1,2,4,5,6,8,9,10,15\}\subset\mathbf F_2^4$ and the 16 words $((-1)^{t\cdot a})_{a\in T}$ as $t$ ranges over four-bit vectors. The label set is the zero set of $q(a)=a_0a_1+a_2a_3$. For nonzero $t$, $\sum_{a\in T}(-1)^{t\cdot a}=\tfrac12\sum_a(-1)^{q(a)+t\cdot a}=\pm2$ by factoring into two sums, each of absolute value two. This proves the distances and parity. Every nonzero order-five moment in the resulting law is $1/2$ and there are nine of them. No nonconstant product is fixed.

On ten signs an attaining example for $4$ is uniform on the common $+1$ solutions of masks $937,818,964$. Their span has nonzero weights $5,5,5,5,6,6,8$. Character cancellation gives strength four and exactly four fixed order-five moments.

## Scope and reproduction

Run **python3 verify.py** with assertions enabled. The checker uses only the standard library. It verifies the finite identities and witnesses directly, including all reference choices and denominators on the stated range. All general proof steps are above. No random seed. A search restricting the next step to extending the particular nine-sign witness by one sign did not produce a ten-sign improvement in initial exploratory calculations. This observation is not used in the proof.
