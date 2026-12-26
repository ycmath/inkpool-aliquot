# Six distinct cuts on twelve points

**Claim.** For six balanced cuts, all distinct up to reversal, the six-row remainder at half-size six is strictly positive. There are no equality cases in this class. The proof uses the van der Waerden permanent theorem and elementary counting. The code is a separate check.

## Normalization

Write the cuts as signs $a_i(c)$, six of each sign in every row. Let $F_J$ count the injections from the slots $(i,+),(i,-)$ for $i\in J$ to points of the prescribed sign. Write $F$ for the full count and $(6)_r$ for a falling factorial. Define
\[
 p_{ij}=\tfrac12\sum_c a_i(c)a_j(c),\quad
 z_{ijk}=\tfrac12\sum_c a_i(c)a_j(c)a_k(c),\quad
 h_{ij}=(36-p_{ij}^2)/2.
\]
Set
\[
 H_J=\sum_{i<j\in J} h_{ij}/180
       -(7-|J|)\big(1-F_J/(6)_{|J|}^2\big),\qquad
 G=H_{[6]}-\sum_{|J|=3} H_J .
\]
For a triple let $p,q,r$ denote the three pair moments and $z$ its third moment. The elementary three-row identity is
\[
 F_{ijk}=14400-20\sum_{\rm triple} h
          +108-3(p^2+q^2+r^2)+pqr-z^2 .
\]
One way to verify this expansion is to use six commuting square-zero slot variables $x_{i,\pm}$. For $v\in\{\pm1\}^3$, put
\[
 b_v=(6+p v_1v_2+q v_1v_3+r v_2v_3+z v_1v_2v_3)/4,
 \qquad X_v=\sum_{i=1}^3 x_{i,v_i}.
\]
Sign inversion gives exactly $b_v$ points of type $v$. Taking the full monomial in
$\prod_v(1+b_vX_v+\binom{b_v}2X_v^2+\binom{b_v}3X_v^3)$ counts the injections. Expanding gives $13428+7(p^2+q^2+r^2)+pqr-z^2$, the displayed identity.

Every pair belongs to four triples, so substitution yields
\[
 518400G=F-144(360+L),\qquad
 L=\sum_{\rm triples}\left[pqr-z^2-\tfrac12(p^2+q^2+r^2)\right].
\]
The twelve-by-twelve allowed-slot matrix has all line sums six. Dividing by six and applying the van der Waerden theorem gives $F\ge12!/2^{12}$. Hence it suffices that
$L<12!/(144\cdot2^{12})-360=28935/64$.

## A graph on six vertices

Join two cuts when $|p|=4$, equivalently when one exchange suffices after orientation. Distinctness implies $|p|\in\{0,2,4\}$. Write $n$ for the edge count and $t_j$ for the number of vertex triples spanning $j$ edges. In each triple the number of all-positive points is $(6+p+q+r+z)/4$. Thus $z^2\ge4$ when $6+p+q+r\equiv2\pmod4$. Maximizing the summand of $L$ using just these restrictions gives the following bounds.

| $j$ | maximizing absolute moments | upper bound |
|---|---|---:|
| 0 | 2,2,2 | 2 |
| 1 | 4,2,2 | 0 |
| 2 | 4,4,2 | 14 |
| 3 | 4,4,4 | 36 |

Using $\sum t_j=20$ and $\sum j t_j=4n$ gives
\[
 L\le 2t_0+14t_2+36t_3
   =40+24n+16t_3-8t_1 .
\]
For $n\le11$ there are at most ten triangles. To see this, add edges up to eleven and delete a minimum-degree vertex. Its degree $d$ is 1, 2 or 3. The remaining graph has $11-d$ edges on five vertices and at most 10, 7 or 5 triangles, respectively. In the last case the two missing edges destroy at least five triangles. Adding back at most $\binom d2$ triangles proves the bound. At eleven edges only a five-clique with one leaf attains ten triangles. This graph has $t_1=6$, giving $L\le416$. For the other graphs with $n\le11$ the bound is at most $448$.

## The dense cases

Now $n\ge12$. Choose a vertex of maximum degree as center and let $A$ be its positive side. Orient neighbors as one exchange from $A$. They correspond to distinct edges in the bipartite graph $A\times A^c$. Two neighbors are adjacent precisely when their exchanges share an endpoint.

**Degree five.** At least seven of the ten pairs of exchanges must meet. Some endpoint has degree at least four. Indeed, if both sides have maximum degree at most two there are at most four meeting pairs. If one side has maximum degree three and the other at most two there are at most $4+2$ meeting pairs. If both have maximum degree three, each side uses at least three endpoints, giving at most $3+3$ pairs. Interchanging sides if needed, the possibilities are a star of five or a star of four with its fifth edge attached to one leaf.

* For a star of five, $L\le20\cdot36=720$. There are five common positive points, one common negative point and six other points, one positive in each row and negative elsewhere. Exactly one of the latter fills a positive slot. Choosing it and assigning the five common positives gives $6\cdot5!$ ways. The negative slots have five forbidden positions in distinct rows and columns. Thus
\[
 F=6\cdot5!\sum_{i=0}^5(-1)^i\binom5i(6-i)!=222480>144(360+720).
\]
* For the four-edge star with an extra edge, the cut graph is a five-clique plus a vertex joined to two clique vertices. Thus $(t_3,t_2,t_1)=(11,6,3)$ and $L\le480$. Four points are common positive and two common negative. With center 0 and extra exchange 5, the remaining six points have positive supports
\[
 \{0,5\},\quad Y=\{0,1,2,3,4\},\quad\{1,5\},\quad\{2\},\quad\{3\},\quad\{4\}.
\]
Count only injections using $Y$ for a positive slot. The second variable positive point can have support size two or one. In the first case the two positive points have $2(5\cdot2-1)=18$ assignments. The four other variable points have at least $4\cdot4\cdot3\cdot2=96$ negative assignments by choosing first the point with four allowed rows. In the second case there are $3(5-1)=12$ positive assignments and at least $4\cdot3\cdot3\cdot2=72$ negative assignments by choosing first the two points with four allowed rows. The common points fill the remaining slots. Hence
\[
 F\ge4!2!(18\cdot96+12\cdot72)=124416>144(360+480).
\]

**Degree four.** All six vertices have degree four. The cut graph is a complete graph minus a perfect matching, so $t_3=8,t_2=12$ and $L\le456$. The four neighbors induce a four-cycle, so their four exchanges form a rectangle. Indeed consecutive exchanges meet while opposite exchanges are disjoint. The sixth cut has distance two from $A$ since there is a length-two path but no adjacency. Orient it to differ at four points. Its symmetric difference with each neighbor has size at most six, hence exactly two by adjacency. Its four changed points therefore contain both endpoints of every exchange, giving exactly the rectangle's four points.

There are four common positives and four common negatives. On the rectangle the six rows realize the six two-element subsets as positive sides. Choose two rectangle points to fill positive slots. Each has three allowed rows, with exactly one common row, so there are eight ordered assignments. The same count applies independently to the two negative points. Thus
\[
 F=\binom42 8^2(4!)^2=221184>144(360+456).
\]
This proves strict positivity in every case.

## Separate exact check

Run `python3 -B check6.py` in this directory, using Python 3.10 or later and the standard library. The deterministic run has no random seed. Its recorded output is `check6.out`. To reproduce without overwriting it, run `python3 -B check6.py | diff -u check6.out -`.

The check covers every case having a vertex of degree at least four, including many cases disposed of by the graph bound. Fix the center, select four neighbors and encode their exchanges by two words of length four. Independently relabel each word's endpoints in order of first appearance. Sort out equivalent edge orders by keeping the lexicographic minimum over all 24 permutations. No interchange of the bipartition is required. Each of the 16 resulting roots admits 457 further cuts, represented by positive sides containing point zero. Repetition among the 7,312 extensions is harmless. For each extension compute $E=\sum pqr-2\sum p_{ij}^2$ and $L=E-\sum z^2$. Only 113 extensions need a permanent after the van der Waerden bound. For these the code counts injections by their sets of occupied points. The three distinct output lines report multiplicities of tested extensions, not orbit counts.
