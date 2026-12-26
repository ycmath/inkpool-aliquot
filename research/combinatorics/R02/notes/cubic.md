# A sharp pairwise bound for three balanced cuts

Take $2m$ colors, $m\ge3$. Each of three labeled cells $A,B,C$ partitions the colors into two equal halves. An edge assigned to a cell must cross its partition. Write $F(A,B,C)$ for the number of choices of three pairwise disjoint edges in cell order, each edge internally unordered. The choices of signs representing the two halves are immaterial.

For any list of $s\le m$ cuts, the largest possible number of disjoint assignments is $(m)_s^2$, where $(m)_s=m(m-1)\cdots(m-s+1)$. After $j$ choices the next cut has $a,b$ colors left on its sides, with $a+b=2(m-j)$. There are $ab\le(m-j)^2$ continuations. Equal cuts attain equality at every step. Two distinct cuts placed first give strict inequality at step two by choosing an edge that crosses the first cut but misses the second. In an application where these assignments count failures, the sign of their effect on successes is reversed.

## Identity and bounds

Use balanced sign vectors $a,b,c\in\{-1,1\}^{2m}$. Write $u=\frac12\sum a_i b_i$, $v=\frac12\sum b_i c_i$, $w=\frac12\sum c_i a_i$ and $t=\frac12\sum a_i b_i c_i$. Write $h_{AB}$ for the number of edges crossing $A$ but not $B$. Counting in the four intersection classes gives $h_{AB}=(m^2-u^2)/2$. Let $S=h_{AB}+h_{BC}+h_{CA}$ and $\Delta=(m)_3^2-F(A,B,C)$. Then
$$
\Delta=(m^2-4m+2)S+m^3-uvw+t^2,
$$
$$
(m^2-10m/3+2)S\ \le\ \Delta\ \le\ (m-1)(m-2)S .
$$
The upper bound is attained if and only if at least two cuts coincide up to sign. For $m=4$, the sharp range is $14S/3\le\Delta\le6S$. If the three cuts are pairwise distinct, the exhaustive eight-color calculation sharpens the upper coefficient to $16/3$.

## Counting proof

Write $E_A$ for the edge set crossing $A$, and similarly for the other cuts. Put $d_e=(c_i+c_j)/2$ for $e=\{i,j\}$. An edge $e$ crossing $A$ leaves $(m-1)^2-1_{e\notin E_B}$ choices for $B$. After two disjoint choices $e,f$, there are $(m-2)^2-(d_e+d_f)^2$ choices for $C$. Hence
$$
\Delta=(m-2)^2 h_{AB}+\sum_{e\in E_A,\ f\in E_B,\ e\cap f=\varnothing}(d_e+d_f)^2.
$$

Let $J=|E_A\cap E_B\setminus E_C|$. The $d_e^2$ contribution is $((m-1)^2-1)h_{AC}+J$, by counting the extra choice when $e\in E_B$. The $d_f^2$ term is analogous. The unrestricted mixed sum vanishes because $\sum_{e\in E_A}d_e=0$ and similarly for $B$. Subtracting pairs meeting at a vertex and restoring the identical edge counted twice yields the mixed contribution
$$
-2\sum_i L_A(i)L_B(i)+2J,
\qquad L_A(i)=\sum_{e\in E_A:\ i\in e} d_e=(mc_i-wa_i)/2,
\qquad L_B(i)=(mc_i-vb_i)/2.
$$
The sum multiplied by $2$ is $m^3-m(v^2+w^2)+uvw$. Expanding
$$
J=\frac1{16}\sum_{i,j}(1-a_i a_j)(1-b_i b_j)(1+c_i c_j)
=\frac14(m^2+u^2-v^2-w^2+t^2)
$$
and substituting proves the identity.

## The missing sign comes from a Gram determinant

Normalize the sign vectors by the inner product $\langle a,b\rangle=\sum_i a_i b_i/(2m)$. Let $G$ be the Gram matrix of $a,b,c$. Then
$$
(m-1)(m-2)S-\Delta=\frac{m^3}2\det G-t^2 .
$$
The pointwise product $ab$ is a unit vector orthogonal to both $a,b$ by balance. Its inner product with $c$ is $t/m$. The four-vector Gram determinant is nonnegative, hence
$$
\det G\ge(1-u^2/m^2)t^2/m^2.
$$
For distinct cuts $A,B$, $|u|\le m-2$ and $1-u^2/m^2\ge4(m-1)/m^2>2/m$. For identical cuts up to sign, $t=0$ and $\det G=0$. Thus the upper bound follows. Equality with all three cuts different is impossible. Indeed equality would require $t=0$ and $c=\alpha a+\beta b$, and the presence of both agreeing and disagreeing coordinates forces $|\alpha+\beta|=|\alpha-\beta|=1$. Hence one coefficient vanishes and two cuts coincide.

For the lower bound put $g=(u^2+v^2+w^2)/3\le m^2$. Then $uvw\le g^{3/2}\le mg$, so $m^3-uvw\ge 2mS/3$. For eight colors equality at nonzero $S$ is attained when the three cuts are orthogonal and $t=0$.

## Same pairwise overlaps, different cubic result

Take $A=0123$, $B=0145$ on colors $0,\ldots,7$, writing one side of each cut. Taking $C=0246$ gives $u=v=w=t=0$ and $F=464$. Taking $C=0167$ also gives $u=v=w=0$, but $t^2=16$ and $F=448$. Pairwise overlaps alone therefore lose information. The difference persists even though a sharp envelope depending on the pair distances is possible.

The script verify_triples.py fixes $A$ by color symmetry and enumerates all $35^2=1225$ ordered choices for $B,C$, including repetitions. It counts all disjoint edge assignments directly and independently checks the identity, both bounds and the equality criterion. The exact summary is in triples.json.
