# How many rules must one anonymous failure test touch?

## Model

There are $m$ labelled rules, each the product on an unknown subset of at most $w$ of $n$ coordinates. A probe on a set $J$ of rules flips one uniformly random coordinate and reports whether **any** of those rules changed sign. The changed coordinate is anonymous. Probes are independently reset with no persistent hidden coordinate. The exact oracle reports the probability, or equivalently the number of positions that would trigger a change. That count is the union size of the selected rule supports. It can also be measured exactly by a full pass of $n$ flips without replacement with state restoration. One random flip independent of the word preserves all zero low moments.

The goal is reconstruction up to a common coordinate permutation. Physical placement of a non-invariant shift requires additional label access. ACTIVE.md exhibits a sharp separation. Reusing the same hidden position across several questions can also evade the arity lower bound here by effectively querying larger groups.

## Reconstruction

Let the incidence signature of a coordinate record its membership in all $m$ rules. For a subset $S$ of rules, inclusion-exclusion recovers its intersection count from union counts on its subsets. If two signature multisets differ, take a smallest set of $k$ rows with different intersection counts, including the empty count $n$ among the known constants. On these $k$ rows, Möbius inversion gives a difference $(-1)^{k-|B|}h$ for each exact signature $B$ on the projection, with $h$ a nonzero integer. In any fixed row there are $2^{k-2}$ positive and as many negative differences for $k\ge2$. Consequently $w\ge2^{k-2}|h|$. Arity $\lfloor\log_2 w\rfloor+2$ always suffices.

For width 5 four rows suffice. In fact optimal worst-case query count for exact recovery at this arity is $\Theta(m^2)$ over all $n$.

- For each anchor row there are at most five incident columns with multiplicity. Residual counts conditional on the anchor and prescribed values of at most two other bits are available by inclusion-exclusion after subtracting signatures already recovered at this anchor. Scan all fresh bits for the presence of a split, using at most four rows per count. If any bit splits the group, follow the smaller nonempty side. Two splits suffice since sizes go from 5 to at most 2 to 1. If there is no split, the scan gives the full signature with its current multiplicity. Subtract it from the anchor's residual multiset and repeat. Reconcile nonempty signatures across anchors and fill the zero signature from $n$. This takes at most five runs of at most three scans per anchor. Each count uses only a bounded number of union queries.
- For $n=5m$, compare disjoint rows with the alternative where a single hidden pair shares one position and one position goes unused. On the disjoint answer path, each queried group covers at most six possible pairs. If some pair is uncovered the alternative is indistinguishable. At least $\binom m2/6$ queries are necessary even for the pair damage table of R11, which distinguishes disjoint from one shared position.

## Identical proper records and opposite feasibility

Simultaneously fixing products to $+1$ while keeping four-wise uniformity is possible exactly when every nonzero symmetric difference of the rule supports has weight at least 5. Necessity follows by multiplying fixed products, sufficiency by taking uniform measure on the common positive slice. Character averaging gives that law's coefficient 1 on the binary span and 0 elsewhere.

Take four rules and twelve coordinates. For one world take as incidence columns all eight even 4-bit patterns once each, plus all four singleton patterns once more. For a second world replace the eight even patterns by the eight odd ones. Any proper set of rows has identical incidence multiset up to permutation, because any proper projection of either parity slice is uniform and the singleton padding is the same. For $k=1,2,3$ selected rows the XOR weight equals $4+k$. All four rows give XOR weight 4 in the even world and 12 in the odd world. Thus identical proper records permit a contradiction or a valid fourth rule. No number of adaptive queries of arity three distinguishes them, even if each query discloses that entire projected incidence multiset. One four-row union count does distinguish them, since the unused all-zero position occurs only in the even world. Replicating on disjoint blocks produces independent unresolved ambiguity bits.

A smaller three-row ambiguity uses ten coordinates. Let $A=\{1,2,3,4,5\}$, $B=\{1,2,6,7,8\}$. Take $C=\{3,4,6,7,9\}$ in the first world and $\{1,3,6,9,10\}$ in the second. Every pair overlaps twice, hence has the same anonymous behaviour. The full XOR has weight 3 versus 7. In the valid second world the uniform joint slice has exactly three fixed five-products and $V_5=3$.

## Replay

Run python3 anon.py using standard Python 3.10 or later. It tests the full projected multisets on both examples, the exact XOR obstruction and the anchor reconstruction on those four instances and three deterministic cyclic families. The recorded numbers are counts of distinct nonempty union queries. The asymptotic and impossibility claims are proved above. No random samples or external packages are used.
