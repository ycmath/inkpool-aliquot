# Flags of up to three product constraints

These results use fixed, translation-based replacement tables, with old products known and preserved, and all four-coordinate marginals uniform. A cost is the mass before normalization per unit input. Dividing only at the very end gives the same final law and the same product of step multipliers as normalizing after every stage. A table's q is its total replacement mass per unit of violations.

## Lift and one-step criterion

Use N=n+1 coordinates modulo simultaneous reversal. A subset of original coordinates lifts to an even subset by adding the reference coordinate when necessary. This is a linear bijection, and degrees one to four are exactly even masks of weight 2 or 4. Flipping the reference coordinate flips every original sign. Products fixed to +1 form a subspace H of even masks with all nonzero weights at least 6. More generally, for signed constants one can translate the input by a fixed sign word to reset compatible signs.

When adding T, the shift kernel K has support on H+ and T-. A necessary and sufficient condition is Khat(A)=1 for each even mask A of weight 2 or 4 satisfying min over h in H of wt(A+T+h) >= 6. This is the R11 criterion in lifted coordinates. Necessity follows by taking the uniform input with the old products and the extra product A+T both fixed. Sufficiency follows by splitting the A coefficient into the positive and negative T slices. Throughout, addition of masks denotes symmetric difference.

## An unused coordinate can correct every missing product

More generally take strength p and least even w>p. Suppose z>=1 of the N lifted coordinates are unused by H. The average weight in T+H is

    (N-z)/2 + number of unused coordinates selected by T.

Thus if N+z < 2w+2, every addable T contains every unused coordinate. Flip any one unused slot on each T- input. This preserves H. Every possible nonconstant Fourier mode on the old H+ slice of an admissible law must itself be addable, hence contains that slot. More explicitly, for each such mode A outside the new span the new coefficient is v_(A+T). The latter must vanish since A+T misses that slot. Equivalently, folding adds the density to its translate and cancels all free terms on the T+ slice. The resulting distribution is exactly uniform on the new slice. If there are two distinct addable cosets A,T modulo H then A+T has a nonzero low representative B. B+T belongs to A+H, forcing Khat(B)=1 and q>=1. Therefore this unit-cost table is optimal. The strict threshold is sharp for a universal criterion in N,z. At N=11,z=3,w=6 the rank-one old product of lifted weight 8 followed by a weight 6 product with sum weight 6 costs 11/2.

## Why three products in ten rows have just one geometry

In rank k the sum of all nonzero weights equals 2^(k-1) times the number of used coordinates. At N=10 rank 3 is impossible (42>40). At N=11 rank 4 is impossible (90>88). For rank 3 and N=11 that sum is at least 42, at most 44 and divisible by 4. Thus it is 44. There are six weight-six words and one weight-eight word h. All coordinates are used. For an ordered basis the seven nonzero binary triples occur as columns, each with multiplicity 1+(h dot column mod 2) by Fourier inversion of the weights. The zero column is absent. This determines the geometry up to coordinate permutation, allowing the reference coordinate to move.

A rank-two plane with weight profile 666 has two unused slots and three blocks of size 3. The extension coset has one word of weight 8. It selects both unused slots and two slots from each block because toggling any pair of blocks decreases its weight by two. Thus there are 27 addable cosets. For a plane 668 there is one unused slot and the three blocks have sizes 2,4,4. Every word in the extension has weight 6, picking the unused slot and half of each block. There are 2*6*6/4=18 cosets. Hence the third step always has optimal q=1. The analogous rank-one old product of weight 8 at N=10 has 35 addable cosets, and weight 10 at N=11 has 126. All other cost values are verified in order.py.

## Hidden constant products after two steps

For arbitrary input define F as the span of all originally constant products (either sign). If T has both signs and q>0, the new span is exactly

    F' = span(T) + (F intersect annihilator(span supp K)).

Indeed the output support is the union of the T+ part of the old support and the sum of the T- part with the shift support. A constant product on this union is constant on each original slice. Its values either agree or differ, so either it or its sum with T was constant originally. On the shifted part it must match the first value, which is exactly the stated annihilator condition for the original constant. If the input has T- only, an old constant survives only if K is constant on it. When T+ holds initially, the table is inactive.

A stronger fact at n=9,10 is that after fixing independent T then R, if at least one step actually had positive violation mass and each table is universal for its prescribed old span, **no further constant product of either sign is possible**, regardless of q. If the initial law already obeyed both products, the output is unchanged. At n=9 rank three is impossible, so consider the hypothetical rank-three case at n=10. Write B for a further constant. The masks T,R,B are independent and must have the rank-three geometry above.

If the second table was active, fix any one input word it replaced. For B to be constant in the output, all replacement shifts must have constant B. This is impossible. Choose S=B or B+T so that wt(R+S)=6, possible since there is only one weight-eight word. Select two coordinates with patterns (T,R,S)=(1,1,0) and (1,0,1). Both occur. Let A be that pair and A'=A+R+S, of weight four. Both are required low moments. Indeed toggling A preserves each weight of R,R+T,S,S+T since exactly one selected coordinate lies in each. Also A'+R=A+S. Hence both kernel moments equal one. On shifts T+,R- the two tested products have opposite signs if B+, so integrating their sum shows that mass on B- is at least one. Repeating with B+R replacing B proves that mass on B+ is also at least one. This contradicts a constant replacement sign. The extra shield.py certificates give the sharper minima when q is optimal.

If only the first table was active, its shift support would need a constant B. For either C=B or C=B+T consider the symmetric difference T+C. If its size is six, let A contain one coordinate each from T-only and C-only, and A'=A+T+C. If its size is eight, T,C have size six, so instead pick two of each type and use the same formula. Again A,A' are low and adding T to either gives weight at least six. The sum of the two required kernel moments shows mass at least one on C-. Both choices of C rule out a constant B. The same argument proves that no independent third product can remain in the active case, even for kernels with very large total mass. No assumption about how likely a violating word was is needed.

The presence or absence of a hidden product after just one step can vary when the plane is not extendible. Take disjoint five-sets at n=10. R11 gives a q=11 kernel fixing the first with zero loss on the second. The balanced kernel here also has q=11 but loss 11/2 there. Starting with uniform law conditioned on the second, one table retains both constants and the other loses the second. Uniform unconditioned input is different: all steps then send uniform to uniform on the prescribed slice, and no extra relation emerges for any kernel.

## Uniform and worst-case costs for a prescribed flag

For an ordered pair T,R write q1,q2 for the minimal masses at each step. The third step if present has q3=1. Under the uniform start total multiplier is (1+q1)(1+q2)/4 because each shift sends the uniform violating slice to the uniform accepted slice. This formula generally fails for other starts. For any old violation probability z, the stage multiplier is 1+(q-1)z. The raw updated moment for B is [(1+Khat(B))v_B+(1-Khat(B))v_(B+T)]/2.

The exact worst-case multiplier minimized over fixed tables is q1(1+q2)/2. Lower bound by the uniform T- input, itself four-wise uniform, which necessarily becomes uniform on T+ after the first step. For the matching upper bound choose an optimal first table with Khat(R)=0, verified by the certificates. Each T- word then contributes exactly q1(1+q2)/2, regardless of its R sign. The T+ words cost at most q2, which is no larger than this bound in every row of found.csv. A third step with q3=1 never changes the mass. A full-support requirement does not change the supremum since a small uniform mixture approaches the worst case. The argument presumes a fixed table for all admissible inputs at each prescribed stage.

At n=10 rank-three flags have (q1,q2,q3) = (11,7,1), (11,28/3,1), (15,11/2,1), giving uniform multipliers 24,31,26 and minimax values 44,341/6,195/4. In particular, two pairwise similar short choices need not have the same second cost. For a disjoint pair of original five-sets, a cheapest single first rule leads to (11,11) and costs 36 or 66. Their ten-product synthesized as the first rule gives (15,1) and costs only 8 or 15. For overlapping five-sets sharing one coordinate, ordering their sum first gives 26 rather than 31. In the full rank-three case the best flag avoids that plane entirely.

## Certificates and reproduction

Use Python 3.10+ without -O. Standard-library replay reads proof.json and shield.json. The two reference outputs are found.csv and shield.csv.

    python3 order.py | diff -u found.csv -
    python3 shield.py | diff -u shield.csv -

No sampling or random seed. Candidate discovery only used scipy.optimize.linprog and fraction recovery. To regenerate use --find on copies in an empty work area, as that option writes new JSON files. In each certificate the primal weights distribute evenly among all shifts with the indicated block counts. The dual applies to the unrestricted unbalanced problem for order.py, so the mass of the balanced solution proves both optima simultaneously. Averaging over within-block permutations preserves every feasibility condition and cost. The dual check is columnwise. For shield.py the column blocks are indexed by the binary triples from 000 through 111. The heavy-word field uses masks 4,2,1 for T,R,B. The six rows include all positions of h modulo replacing R by R+T and B by B+T. Replacing B by B+R exchanges the two signs and can also be used when testing the upper endpoint. No conclusion requires numerical optimality of any solver.
