# Five equality types on nine signs

In the range of LATTICE.md, maximizers on nine signs split into exactly five classes under sign changes and permutations of the nine original coordinates. The lifted reference coordinate is fixed. The same classification applies to the nondegenerate branch in rigid.md.

## From lines to blocks

Translate one of the sixteen doubled words in ETF.md to zero in the folded cube. Choose the unique representative of each remaining doubled word of weight four. Two of the resulting fifteen blocks intersect in one or two points by their folded distance four.

If $r_i$ counts blocks through point $i$ and $\lambda_{ij}$ counts blocks containing both $i,j$, column orthogonality gives $r_i+r_j-2\lambda_{ij}=8$. Summing over $j\ne i$ gives $8r_i+60-6r_i=72$, hence $r_i=6$ and $\lambda_{ij}=2$. This is a $2$-$(10,4,2)$ design. Conversely, adding the empty block to any such system with intersections of size one or two recovers the required folded set.

The folded translation is realized by changing original signs. The map $x\mapsto(x_i+x_r)_{i\ne r}$ in binary notation is an isomorphism from the folded cube to nine bits taking translations to translations. The doubled atoms determine the law.

## Cubic graph and nine more blocks

Call the reference point 9. Use each of the six blocks through 9 as a vertex of a graph. Each of the other nine labels lies on exactly two such blocks, making an edge between them. No edges repeat because two blocks meeting at 9 have at most one further common point. The graph is cubic because each of these six blocks has three additional points. Its complement is a simple 2-regular graph on six vertices, either a 6-cycle or two triangles. Thus the original graph is the triangular prism or $K_{3,3}$.

Fix one labeling of the nine edges for each graph. Each remaining block is a four-edge subset meeting every vertex in degree one or two. Two such blocks share one or two edges. Two different edges need one further common block when incident, and two otherwise. These are all constraints. In classes.py a search picks a pair of edges with remaining demand and tries every possibility for the first chosen block containing that pair. It reduces the demands the block covers. Earlier blocks containing the pair can be discarded on that branch. Nine blocks consume the complete demand. The numbers of completions for the two fixed edge labelings are 22 and 4.

## Equivalence preserving the reference

For each solution try all sixteen choices of translated origin. At each choice use every permutation of the six blocks through the reference. Sort edge labels by their endpoint pairs. Record the sorted list of endpoint pairs and the sorted nine remaining block masks in the corresponding edge order. These records contain the complete design since the first six blocks are recovered from the incident edges. Two solutions are equivalent exactly when their minima over these records coincide. An equivalence taking zero to another doubled atom is accounted for by translation, and a permutation preserving the new origin and the reference induces a vertex permutation of the six-block graph. The converse follows by reading the records backwards.

Run **python3 classes.py** to obtain the following counts. The second column counts completions of the two fixed labeled graphs represented in the class, not the full orbit size. Moment magnitudes follow from $|a_S|=|\sum_{x\in B}\chi_S(x)|/32$ at lifted order six. In each original order-five product append the reference before evaluating this sum.

| Type | Completions | Zero | Magnitude $1/4$ | Magnitude $1/2$ |
|---|---:|---:|---:|---:|
| 1 | 9 | 105 | 16 | 5 |
| 2 | 12 | 99 | 24 | 3 |
| 3 | 1 | 117 | 0 | 9 |
| 4 | 1 | 99 | 24 | 3 |
| 5 | 3 | 93 | 32 | 1 |

All rows give $V_5=9/4$. Types 2 and 4 agree on the entire histogram of absolute five-fold means although the designs are inequivalent.
