# Two balanced blocks and the limit of fixed profile choices

## Scope

A profile specifies the two unordered endpoint blocks at each label. Each block is split equally by every cut. A choice of pairing based only on this profile must work for every ordered pair of injections refining it. On two four-color blocks, even an optimal such choice can leave a weight of two.

## Construction

Take the incidence profile consisting of three labels joining blocks A and B. Give A the four words +++, +--, -+-, --+ and give B their negatives. At each block each of the three labels gives a different split into two equal parts. The three pairings inside the block are in bijection with the labels. Call the label whose same-sign colors are paired the mark. Exactly one endpoint occurrence per block has equal signs on its pair.

The paired vertices form either a three-edge path or a double-edge cycle and a single edge. A path has two orientations. Its weight is the number of valid color choices at its vertices divided by two. Every internal vertex uses both of its colors. For any fixed directed assignment this convention agrees with the two-state matrix product.

If the marks agree, put the marked edge in the middle of a path. Its two chosen pairs can have opposite constant signs, so both choices at either internal vertex work. The outer edges then determine the leaf colors. There are four choices in all, of weight two.

If the marks differ, put each marked incidence at a leaf of a three-edge path, and place the third label on the central edge. At a given block the product of signs on all three incidences is the common word product of its four colors. Indeed, if the leaf has constant sign r, the other pair has marked sign -r. On that pair the product of the two good signs at the same color is the word product times -r. Using the two distinct colors reverses this last sign. Multiplying by r gives the stated product. The two blocks have opposite word products. The two end edges therefore force the middle edge to cross as well. The leaf choices are free and the internal choices forced. The weight is again two.

If both blocks have the same word product, the latter configuration fails. With distinct marks, an excess could occur only if both marked occurrences were the leaves of the same path. To see this, an edge with both ends good propagates either initial binary choice uniquely. On a segment with a marked occurrence at each outer end and good occurrences throughout its interior, both end constraints must agree. A consistent segment of this form supplies one redundant equation. With two distinct marks on opposite blocks, such a segment must have odd length at least three. With three labels that consumes the entire path. Thus equal word products allow a choice with no excess.

## Why this case is minimal

Two four-color blocks require at least eight colors. At eight colors, two labels leave an unmarked pairing at each block. With three labels, any block lacking three distinct incident types admits a pairing with no mark. At the other block at most one marked occurrence is needed since at most four endpoints use it. One marked occurrence always gives weight at most one. To force a mark at both blocks with three labels, each block needs three distinct labels. This forces three parallel inter-block edges. Up to relabeling colors the two blocks in this case each contain all four words of one common word product. This follows by encoding each color by its first two signs. The third split must be the product of those signs or its negative.

At four labels each paired vertex has degree two. Choose a pairing with at most one marked occurrence per block. A cycle with no mark has weight zero or one. A cycle with a mark has a rank-one matrix factor of sum two if precisely one endpoint of that edge is marked. Its weight with one mark is one half. With two marks the trace is at most two, either by multiplying the rank-one factors with intervening permutations or because one edge with two marked ends has an all-zero or all-one matrix. The weight stays at most one. Hence the opposite-product three-label case is the only obstruction on two four-color blocks at eight colors.

## Exact counts

There are 96 injection pairs in the three-edge profile. The A-to-B direction occurs once or twice, giving six direction patterns. Within each direction pattern each of the four choices of source or target block has two possible injections, for 16 refinements. The counts below are per choice of marks.

| Block products | Marks | Weight 0 | Weight 1/2 | Weight 1 | Weight 2 | Weight sum | Sum of positive deficits |
|---|---|---:|---:|---:|---:|---:|---:|
| Opposite | Same | 48 | 0 | 16 | 32 | 80 | 48 |
| Opposite | Different | 0 | 48 | 40 | 8 | 80 | 24 |
| Equal | Same | 56 | 0 | 16 | 24 | 64 | 56 |
| Equal | Different | 8 | 48 | 40 | 0 | 64 | 32 |

The opposite-product example has true loss 16 and minimum positive-deficit sum 24. Its total mass does satisfy the profile bound. Restricting the choice to depend on block directions alone in addition to the undirected profile also fails to give an exact weight-at-most-one representation. In each of the six direction classes, every choice keeping all weights at most one gives mass 12. That totals 72, whereas the exact count is 80. A direction-dependent choice is not justified by conservation for the undirected profile.

## An extension without global antipodal pairing

The eight-color example has a common pairing across blocks. For a variant with no common pairing, add a pair of colors with sign words ++++ and ----, and give the new fourth edge both endpoints in this new block. For the original colors extend the word by repeating the first sign in A and reversing the first sign in B. The eight original words no longer occur in opposite pairs. Adding a complementary pair preserves this mismatch. The forced loop contributes one. The same 96 refinements and the same weights result. The first two cuts differ by at least two exchanges even after reversal, so the shared positive core of size four is absent as well.

## Replay

Run the following with standard Python 3.10 or later. No randomness is used. The program compares actual list counts per undirected graph against independent enumeration of binary states on each directed refinement. It checks all nine pairings in each of the three instances and all directional subtotals used above. Indices begin at zero.

~~~sh
python3 obstruction.py > replay_obstruction.json
cmp replay_obstruction.json obstruction.json
~~~
