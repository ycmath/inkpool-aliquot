# A finite certificate for the fifth mixed difference

## Result

Take five labeled rows $I$. Each assigns signs $a_i(c)$ to $2m$ distinct colors, $m$ signs of each kind per row. A matching on $U$ assigns a positive and a negative color to every row of $U$, without reusing colors. Its count is $F_U$. Use falling factorials $(m)_u$ and let $f_U=F_U/(m)_u^2$ for $u=|U|$. The empty count is one. Put

$$
 g(U)=(m-u+1)(f_U-1),\qquad
 K_I=(m)_4\sum_{U\subseteq I}(-1)^{5-u}g(U).
$$

**Theorem.** For all $m\ge5$, $K_I\ge0$. Equality holds precisely when at least four rows agree up to reversal or there are two row types at distance one. Distance means $d_{ij}=\min(\delta_{ij},m-\delta_{ij})$ for $\delta_{ij}$ the number of colors positive at $i$ and negative at $j$. Call these two families exceptional.

This is a computer-assisted proof. Its finite tests are integer inequalities on the generators of a semigroup and a reduction of fourth differences to only two unrestricted arguments. There is no bound on $m$ and no hypothesis about how many columns change sign.

### Consequences for the original gap

For any list $J$ set
$$
 H_J=g(J)+\sum_{i<j\in J}\frac{2\delta_{ij}(m-\delta_{ij})}{m^2(m-1)},\qquad
 G_J=H_J-\sum_{U\subseteq J,\ |U|=3}H_U .
$$
A direct two-row count gives $F_{ij}=(m)_2^2-2\delta_{ij}(m-\delta_{ij})$, since exactly this many first edges leave a loss of one in the number of second edges. Hence $H=0$ through size two, $G=0$ through size three, and the five-fold difference removes all pair and triple terms. We obtain the stronger inequality
$$
 G_I-\sum_{Q\subset I,\ |Q|=4}G_Q=K_I/(m)_4\ge0.
$$
Theorem 1 of the main note therefore proves $G_I\ge0$ at every size for five rows, with the same equality classification.

For any four rows $J$ and $p\ge1$ copies of a single cut $A$, with $p+4\le m$, we further have
$$
 G_{JA^p}\ge G_J + p\left(\sum_{L\subset J,\ |L|=3}G_{LA}+K_{JA}/(m)_4\right).
$$
Indeed the first increment is the parenthesis. Subsequent increments are nondecreasing. For a matching on a background of $q$ rows let $b=m-q$ and $j$ be the absolute difference between the number of used colors positive at $A$ and $q$. The next two copies see remaining sizes $b+j,b-j$. For $h=0,1,2$ its contribution to $(b-h+1)f_{\mathrm{background}\,A^h}$, apart from $(m)_q^{-2}$, is $(b-h+1)(b+j)_h(b-j)_h/(b)_h^2$. The second difference is $j^2(j^2-1)/(b^2(b-1))\ge0$. The pair and triple corrections are affine in $h$ because $H_{iAA}=0$, which follows by the same formula with one initial row and $j\le1$. Replacing the background by any list with further copies of $A$ proves the assertion.

If $JA$ was exceptional and adding copies of $A$ destroys exceptionality, then $J=B^4$ with $d_{AB}\ge2$ and $p\ge2$. Convexity first in $B$ and then in $A$, together with vanishing for one outlier, gives $G_{A^p B^4}\ge3(p-1)G_{A^2 B^2}>0$. Vanishing for one outlier and for two types at distance one follows from the same second-difference identity, since for either background consisting of copies of one type with the other type being appended, $j\le1$ in the distance-one case. In the single-outlier case start with that row and append the common cut.

## 1. The polynomial to test

Write $J=(m)_5K_I$ in the remainder of the proof. Here $J$ denotes a polynomial. For a word multiset $B$ put $w_B=|B|/2$, and $\mu_S(B)=\tfrac12\sum_{c\in B}\prod_{i\in S}a_i(c)$. In particular $\mu_\varnothing=m$ for the entire table. Let $\beta_j=(-3/2)^{\overline j}$ be a rising factorial. For $U$ of size $u$ use two labeled slots at each row and let
$$
 R_U=(-1/4)^u\sum_{\phi\ \mathrm{injective}}\prod_{i\in U}a_i(\phi(i,1))a_i(\phi(i,2)).
$$
Then
$$
 J=\sum_{U\subseteq I}\beta_{5-u}(m-u)_{5-u} R_U. \tag{1}
$$
To verify, give an ordered pair $c,d$ in row $i$ weight $(1-a_i(c)a_i(d))/4$. Its two orders together count a crossing once. Expanding the row factors gives
$$
 F_V=\sum_{U\subseteq V}(m-u)_{v-u}(m-u-1/2)_{v-u} R_U.
$$
In the five-fold difference the affine part vanishes. For $r=5-u$ and $L=m-u$, the inner sum multiplying $(m-u)_{5-u}R_U$ is
$$
 \sum_{k=0}^r\binom rk(-1)^{r-k}(L-k+1)_{r-k}(L-1/2)_k
 =(r-5/2)_r=\beta_r,
$$
by writing the signed first factorial as $(r-L-2)_{r-k}$ and applying the binomial identity for falling factorials. This proves (1). For $m<5$ define $J$ by (1). It vanishes, since either the injection is impossible or a falling factorial contains zero.

In the injection sum, expand distinctness by signed permutations on the $2u$ slots. A cycle on slot set $C$ contributes $2\mu_{S(C)}$, where $S(C)$ consists of rows occurring an odd number of times in $C$. The signs of all permutations preserving a fixed assignment sum to zero if that assignment repeats a color. Singleton cycles contribute zero by balance. Therefore $J$ has degree at most five in the additive variables $\mu_S$. Its degree-five terms contain only even moments. Its degree-four terms have at most two odd moments, counting multiplicity. Indeed two odd cycles require at least two extra slots beyond a pairing. An odd number of odd cycles is impossible.

The file terms.py expands $4^5 J$. The recursion takes the first remaining slot with any nonempty subset of the others to form a cycle, multiplying by $(-1)^{|C|-1}(|C|-1)!$ and the cycle moment. The resulting 387 monomials are stored as coefficient and five moment indices, padded with 32 for the constant one. Index zero stands for $m$.

## 2. Generating all balanced tables

Bits encode signs with bit zero positive. A block is a nonempty multiset of columns balanced on all rows. An atom is a block with no proper nonempty balanced submultiset. All blocks split into atoms by induction on size. Here is an independent finite enumeration of the five-row atoms.

Begin with the opposite pair on one row. At each new row lift the preceding atoms by all assignments of its sign. Each lift is balanced on the previous rows. Write $h$ for half the excess of ones over zeros in the new bit. For two candidates whose $h$ have opposite signs, take their multiset union $U$. If a candidate $V\subseteq U$ has $h(V)$ in the closed interval between $0$ and $h(U)$ it suffices to keep the existing list. Otherwise add $U$. Repeat until all such unions are covered. The calculation terminates at every dimension here.

For completeness, at termination any multiset balanced on the previous rows has a partition into candidates whose imbalances all have the weak sign of its own imbalance. Prove this by induction on the multiset length. A partition exists initially by projecting onto the previous rows and lifting each resulting atom. Minimize the sum of absolute imbalances among partitions into current candidates. If two parts have opposite signs, take their union $U$ and its covering candidate $V$. The remainder $U\setminus V$ is strictly smaller than the original multiset and can be decomposed by induction, with imbalances of the same weak sign as $h(U)$. This decreases the minimizing sum, a contradiction. In particular every balanced table uses only zero-imbalance candidates, so they generate all the atoms.

The algorithm in basis.py groups candidates by permutations and reversals on preceding rows and reversal of the new row. It fixes the first summand up to this action and scans every possible opposite-imbalance second summand. After each iteration all symmetries of every new candidate are present. At termination the program also checks closure under the group. Multiset containment uses five bits per word count, with each count checked to be below 16. Setting the high bit of every count in $U$ before subtraction makes each resulting high bit test its own comparison without borrowing across fields. At each dimension the final zero-imbalance list is invariant under all row symmetries and every orbit representative is tested for balance and absence of proper subblocks.

| Rows | Atoms | Signed row orbits |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 1 |
| 3 | 6 | 2 |
| 4 | 48 | 3 |
| 5 | 3,192 | 11 |

At five rows, masses $1,2,3,4,5$ occur $16,200,1184,1472,320$ times respectively.

## 3. Fourth differences from two arbitrary atoms

For labeled atom occurrences define
$$
 L(B_1,\ldots,B_k)=\sum_{S\subseteq[k]}(-1)^{k-|S|}J\left(\bigsqcup_{i\in S}B_i\right).
$$
Möbius inversion writes $J$ as the sum of $L$ over all sublists. Expanding each additive moment, the summands of $L$ are exactly the assignments of the factors of each monomial to all $k$ labels surjectively. Thus $L=0$ for $k>5$.

Write $P(c)$ for the pair of the column $c$ and its negative. Replacing $B_i$ by the random $P(c)$ for $c$ uniform in $B_i$ preserves every normalized even moment $\mu_S(B_i)/w_{B_i}$ in expectation. At $k=5$ the difference divided by $\prod w_{B_i}$ is multilinear in those normalized even moments. Hence it is the average of $L$ on five independently sampled pairs.

At $k=4$ keep actual blocks on $S\subseteq[4]$ and use independent random pairs at the remaining positions. Let $D(S)$ be the expectation of $L$ divided by the product of masses actually used in that evaluation. As a polynomial in the four membership bits, $D$ has degree at most two. Indeed a degree-five monomial assigned surjectively to four positions has one doubled position and only even moments. Only the doubled position can distinguish actual from sampled. A degree-four monomial uses every position once, with at most two odd moments. Only those positions can distinguish actual from sampled. Also $D(\varnothing)=0$ by the mass cutoff. It follows that
$$
 D([4])=\sum_{i<j}D(\{i,j\})-2\sum_i D(\{i\}).
$$
For two arbitrary atoms $A,B$ and two opposite pairs $P,Q$, define the integer
$$
 Z(A,B,P,Q)=3L(A,B,P,Q)
 -\sum_{c\in A}L(P(c),B,P,Q)-\sum_{c\in B}L(A,P(c),P,Q).
$$
Averaging and clearing the masses gives the identity
$$
 12L(B_1,B_2,B_3,B_4)=\sum_{i<j}\ \sum_{c\in B_k,\ d\in B_l}
 Z(B_i,B_j,P(c),P(d)),\qquad \{k,l\}=[4]\setminus\{i,j\}. \tag{2}
$$
Indeed, after division by $4\prod w_{B_i}$ the summand indexed by $i,j$ becomes $3D(\{i,j\})-2D(\{i\})-2D(\{j\})$. This is the essential reduction. Four arbitrary arguments would have required more than $10^{14}$ ordered tuples.

## 4. Integer certificate and equality

The verifier checks the following statements for all listed tuples, allowing repetitions. In the first three rows the tested value is $L$. In the fourth it is $Z$. In the last it is $L=J$ on pairs.

| Inputs | Representatives | Ordered inputs covered | Ordered zeros | Least positive tested value |
|---|---:|---:|---:|---:|
| One atom | 11 | 3,192 | 2,872 | 720 |
| Two atoms | 2,256 | 10,188,864 | 84,544 | 120 |
| Three atoms | 2,283,821 | 32,522,853,888 | 157,696 | 216 |
| Two atoms and two pairs | 426,452 | 2,608,349,184 | 65,536 | 216 |
| Five pairs | 969 | 1,048,576 | 2,016 | 368 |

In the first four tests the value vanishes exactly at total mass below five. In the last test equality is checked exactly against the exception criterion in the statement. By (2) a list of four atoms including a nonpair has $L>0$, since some $i,j$ include a nonpair and all contributions are nonnegative. In fact $L\ge216$ there because at least three choices of $i,j$ containing a fixed nonpair each have at least four summands in (2). All fifth differences are nonnegative by the independent-pair identity.

If there is a nonpair in a decomposition of a table with $m\ge5$, choose it together with others up to the first total mass of at least five. At most four atoms suffice, so $J>0$. In the all-pair case equality requires every choice of five pair positions to be exceptional. If three rows are distinct up to reversal, orient all rows to agree on a reference column pair. Two further pair positions suffice to distinguish those three binary strings. Pad to five positions to obtain a nonexceptional restriction. With two row types each occurring at least twice and distance at least two, choose two positions of agreement and two of disagreement and pad to five. Conversely every exceptional list admits an all-pair decomposition, since the counts of the four sign patterns of two balanced rows agree within opposite patterns. Every restriction to five pair positions stays exceptional. This proves the theorem.

### How the verifier covers all tuples

The program verify.cpp constructs the full group of 3,840 signed row permutations acting on the atom indices. At each position it chooses one representative from each orbit under the stabilizer of the ordered prefix. It retains only prefixes whose unrestricted single-atom orbit minima are nondecreasing within each argument kind. This sorting is valid by symmetry of $L$ and the separate symmetries of $Z$. The multiplicity of an ordered representative is the group order divided by the final stabilizer size, times the number of permutations of the sequence of orbit kinds. For the fourth test this latter factor is just one or two since all pairs have the same kind. The summed multiplicities are checked against the unrestricted ordered counts.

Each polynomial evaluation involves total mass at most 15. Thus the absolute sum of the contributions to $4^5 J$ is at most $15^5$ times the sum of absolute coefficients, which is $1{,}577{,}361{,}600{,}000$ after multiplication. The program uses signed 64-bit accumulation and checks divisibility by $4^5$. Values stored in 32-bit caches have their bounds checked. The mixed-difference arithmetic uses 64-bit integers.

In certificate.txt each data record after the first line gives the test name, representative count, total multiplicity, zero representative count, zero multiplicity, negative multiplicity, minimum, least positive value, maximum, and indices of a witness attaining the minimum. Indices are zero-based in atoms.txt.

## Reproduction

From this directory run **bash replay.sh** with Python 3.10 or newer and a C++17 compiler named g++. Use assertions. There are no third-party runtime packages, random choices or network calls. The launcher uses a fresh temporary directory and compares six output files. The included check.py is an additional diagnostic that compares the polynomial with direct counts on 76 lists and verifies (2) on 11 lists. Those examples are separate from the finite certificate.

| Attempt | Issue | Resolution |
|---|---|---|
| Replace all four arguments by opposite pairs | Their mixed difference is zero by mass, losing the effect of repeated and odd moments | Keep a degree-two function of which arguments remain exact |
| Enumerate all ordered quadruples | More than $10^{14}$ inputs | Use identity (2) and the stabilizer enumeration |
| Extend the fifth-order statement to the whole unrestricted row count | Sixth and higher terms are not tested here | Use only the five-row inequality and the repeated-row extension proved above |

