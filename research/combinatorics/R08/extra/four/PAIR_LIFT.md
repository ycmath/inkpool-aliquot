# A sharp comparison after random replacement by opposite pairs

Use the four-row notation and the blocks of FOUR.md. Fix any decomposition into the indicated 48 blocks. Replace each block of size $2w$ with $w$ independent antipodal pairs, choosing each pair by sampling a color of the block uniformly with replacement and adjoining its opposite. Let $J'$ be the scaled gap on the resulting random table of the original size.

**Theorem.** $J\ge(8/11)\mathbb E J'$ with the constant best possible. Outside the equality families of FOUR.md, for $m\ge7$,

$$
 J\ge\frac49(m/2-2)(m/2-3)D.
$$

For $m\ge12$ this gives $J\ge m^2 D/36$. The two estimates use different comparisons.

### Why the factor 1 fails

For blocks numbered 10 and 19 in the zero-based list of four.json, we get $J=32$ and $\mathbb E J'=44$. At four distinct original blocks, the mixed differences agree exactly by the multilinearity argument of FOUR.md. The defect occurs when two or more selected positions come from a single block. Such collisions can be included in the comparison.

### Certificate for collisions

Call the $m$ positions occupied by the random pairs the new positions. For a set $S$ of original blocks, let $V(S)$ be the expected sum of the four-pair differences from FOUR.md over all four-element subsets of new positions using exactly the original blocks in $S$. Define $U(S)$ by replacing each difference with the assignment count from the same note. Recall the original mixed difference $L(S)$.

$$
 11L(S)\ge8V(S),\qquad 3L(S)\ge4U(S).
$$

For four blocks $L(S)=V(S)$ and the assignment estimate is already in FOUR.md. For at most three blocks, pair_lift.py checks the displayed claims using the 168 previously listed orbits. It chooses four new positions in every possible way using each block, considers every outcome of their independent color draws weighted by its exact rational probability and looks up the four-pair orbit. This defines every row of pair_lift.json, ordered as block indices, $L$, $V$, $U$. Larger sets contribute zero. Summing over $S$ proves the first claim since only four-pair differences contribute to $J'$.

### Keeping all positions for the distance estimate

For a partition $P|Q$ of rows into pairs, again orient each pair to minimize its distance. At each new position $i$ let $p_i,q_i$ be the respective probabilities of disagreement, constant within its original block. Their sums are $d_P,d_Q$. Independence at distinct positions and the second certificate show that $J$ is at least $4/3$ times the sum, over partitions and ordered **distinct** new positions $i,j,k,l$, of

$$
 p_i(1-p_j)q_k(1-q_l).
$$

Fix $i,k$. After excluding them, the sum of $1-p_j$ is at least $m/2-2$. After also excluding $j$, the sum of $1-q_l$ is at least $m/2-3$. The remaining weight from the two disagreement positions is

$$
 d_Pd_Q-\sum_i p_iq_i.
$$

At least half the product survives if the larger distance is at least two. When both distances are one, the probabilities for each pair are concentrated uniformly on one original block of $w$ positions since the block disagreement sums are integers. At least half again survives unless both concentrate on the same single antipodal block. As proved in FOUR.md, off equality this exceptional unit forces a different pairing product at least four, so at least $D/3$ survives across the partitions. This proves the second claim.

### Reproduction

Run beside four.py and four.json. No random draws are used in the certificate.

~~~sh
out=$(mktemp -d)
python3 pair_lift.py > "$out/pair_lift.json"
cmp pair_lift.json "$out/pair_lift.json"
~~~
