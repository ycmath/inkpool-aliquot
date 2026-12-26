# A profile comparison for arbitrary balanced rows

Read this first, then LOCAL_FINAL.md and SIX.md. These results use more general sign patterns than the character reconstruction problem.

## Combined result

A profile is a finite multigraph of even-sized color blocks. Each labeled edge uses one color at each end, distinct from all other choices within that block. Each incidence has a fixed balanced sign row and an edge must have opposite signs at its ends. If a loop is present its slots use the same row, and the two colors on that loop are unordered. At vertex $v$ write $n=n_v$ for the number of colors and $d=d_v\le n_v$ for the number of incidences, counting loops twice. Let $F$ count assignments, and $N$ count them when all slots at each block use a common row there. We have $F\le N$ if **at each vertex** at least one of the following holds.

* $n\le8$.
* $d\le6$.
* $n\ge5(d-1)$.

The first clause and parts of the second are retained from R5. The third is analytic. The second additionally needs the eight finite cases of SIX.md. Other local rules satisfying the comparison below can also be mixed in.

Let $\mu_v(A)$ be the expected product on the specified slots under a uniform injection. Set $a_v(A)=|\mu_v(A)|$. The common-row moment vanishes for odd size and has magnitude $r_n(2j)=\binom{n/2}{j}/\binom n{2j}$ with sign $(-1)^j$ otherwise, by the coefficient of $(1-z^2)^{n/2}$. Put $r_n(2j+1)=0$. With $\ell$ loops let $C=2^{-|E|-\ell}\prod_v(n_v)_{d_v}$. For an edge subset $S$ let $S_v$ be its slots at $v$. Expand the opposite-sign indicators to get

$$
 F/C=\sum_S(-1)^{|S|}\prod_v\mu_v(S_v)
 \ \le\ \sum_S\prod_v a_v(S_v)
 \ \le\ \sum_S\prod_v r_{n_v}(|S_v|)=N/C.
$$

The extra loop factor forgets the ordering. The common-row signs cancel for even subgraphs. We now justify the middle inequality.

## Forest argument

Independently at each vertex, pin some slots to zero and split the rest into groups. In each group allow a set of binary words containing the zero word, with no two differing in a single bit. Write $K$ for the global admissible edge subsets with an edge given the same bit at both ends. Write $Z$ for the result of replacing each group rule by even parity. Delete pinned edges and split vertices into their groups, keeping the other ends of deleted edges at zero. Two distinct elements of $K$ cannot differ only on a fixed spanning forest, since their difference would have a leaf. In $Z$ every outside assignment extends uniquely by sums of fundamental cycles. Thus $|K|\le |Z|$.

If equality holds, each simple cycle $D$ belongs to $K$. Extend $D$ with one edge omitted to a spanning forest. The unique lift in $K$ of that outside singleton must be $D$ since a proper nonempty part would have a leaf, and an attached nonempty tree would have one too. Apply the same argument to $K$ translated by any of its members. It follows that $K$ is closed under adding each simple cycle, so $K=Z$.

It suffices that local acceptance probabilities dominate $a_v$ and local parity probabilities are bounded above by $r_{n_v}$. Taking expectations compares the two sums through $\mathbb E|K|\le\mathbb E|Z|$. The activation argument of LOCAL_FINAL.md constructs exactly these probabilities.

## Small block certificates

The directory small/ contains the needed, unchanged subset of the R5 certificate. Pad the list to $n$ slots with arbitrary balanced rows and pin unused bits to zero. With probability $q$ keep a single group of all slots. With respective unconditional probabilities $p_M$ use partial matchings $M$ instead, pinning all unmatched slots and enforcing equal bits in each pair. Any unspent probability pins all slots. On nonempty even $A$ write $c(A)=q+\sum_{M:A\text{ is a union of pairs}}p_M$.

The certificate checks $q+\sum p_M\le1$, $a(B)\le q$ for odd $B$, and $a(A)+a(B)\le c(A)\le r_n(|A|)$ for every nonempty even $A$ and adjacent odd $B$. In the single-group case draw a uniform threshold in $[0,q)$, admitting odd $B$ below $a(B)$ and every even word having no admitted odd neighbor. Singleton moments vanish. This realizes the required comparison because the forbidden thresholds for an even $A$ have total length $\max_{B\sim A}a(B)$. Omit the single-group case if $q=0$.

For $n=2,4,6,8$ the program small/src/orbits.cpp enumerates row multisets up to permutation of colors, identifying a row with its complement. Appending a row to every preceding representative and reducing to a canonical representative preserves coverage by deleting a row. It computes absolute moments by a permanent with the unused rows filled with ones, divided by $n!$. It records worst single magnitudes and worst sums for adjacent supports by multiplicity pattern and removal type. The respective full-size orbit counts are 1, 4, 27 and 4,710. The checker small/src/check.py verifies the reported witness values independently by injections, counts orbits by Burnside's formula and tests the rational probabilities in small/run/certificates.json against every required constraint. The replay recompiles the enumeration before using the archived maxima.

## Equality

Equality holds exactly when the cyclic slots at each vertex all have one type up to sign, and the product of the relative signs on every simple cycle is positive. Here cyclic means lying on a simple cycle, allowing loops and digons.

In equality every step of the comparison is tight, including $K=Z$ almost surely. Term by term, every even edge set must then attain its reference magnitude with a positive total sign. The two-slot moment is minus the mean product of the two rows divided by $n-1$, so a simple cycle forces the type agreement along its two slots and the sign condition. If two cycles used different types at a shared vertex, their symmetric difference uses four slots there with two copies of each type up to sign. For the single-color mean product $r$ of these types the absolute fourth moment is

$$
 \frac{|n(1+2r^2)-6|}{(n-1)(n-2)(n-3)} < r_n(4).
$$

Indeed summing over distinct colors by signed permutations as in SIX.md leaves the three pairings and the six four-cycles. The strict bound uses $|r|<1$ and $n\ge4$. Every other vertex has even magnitude at most its reference, so this is impossible. Conversely every even subgraph splits into simple cycles and thus already supplies its reference term under the two conditions. The absolute bound leaves no contributions from other terms.

The comparison is independent of the triple correction in core/CORE.md. Knowing the upper bound for each profile does not alone establish the latter lower bound.
