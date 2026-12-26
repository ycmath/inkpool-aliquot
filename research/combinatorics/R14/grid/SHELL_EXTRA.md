# Optional refinement using the second distance shell

Combining the weighted estimate in OVERLAP.md with a second-shell test from the previous round gives $M_{10}<11247/2000=5.6235$. The improvement over $45/8$ is small. This argument is independent of the packing inequality for radius-three shells.

Suppose $\Delta=6-V_5\le753/2000$. Then $5\Delta+V_9/3>19/10$ implies $y=V_9>21/400$. Lift the ten signs using a fresh reference sign to eleven, and denote the lifted density by $D=1+F_6+F_8+F_{10}$. Let $Z,D_2$ sum D on distance-one and distance-two shells, respectively. Set $z=\mathbb E Z$, $v=\mathbb E F_8=V_7+V_8$, $u=V_{10}$ for the original law, and $w=\mathbb E F_{10}=y+u$. The distance-one multipliers $11,-1,-5,-9$ and distance-two multipliers $55,-5,7,35$ give
$$
D_2=5Z+32F_8+80F_{10},\qquad z+4v+10y+8u\le2\Delta\le753/1000.
$$
The inequality follows from the identity at the end of OVERLAP.md with $Z=A+B$. In particular $w\le753/8000$.

Write $P$ for the full product. Then $F_{10}=P\sum_i d_i Y_i$ with $\sum_i d_i^2=w$. Let $H=F_{10}/\sqrt w$. Uniformity through degree five gives $|H|\le10/3$, $\mathbb E H^2=1$, $\mathbb E H^4\le3$ and $\mathbb E F_8 H=0$. Also $\mathbb E F_8^2\le(11/3)v$: multiply by P to turn the eighth products into triples, choose a uniform coordinate and retain triples containing it scaled by $11/3$. They are orthonormal since they share this coordinate. Jensen proves the assertion. Cauchy–Schwarz thus gives $\mathbb E F_8 H^2\le v+\sqrt{22v/3}$.

Expanding the third power of $F_{10}$, repeated-index contributions are $3w^2-2\sum_i d_i^4$ and distinct-index contributions are at most $6\sqrt{v\sum_{i<j<k}d_i^2d_j^2d_k^2}\le\sqrt{6vw^3}$. Thus $\mathbb E F_{10}H^2\le3w+\sqrt{6vw}$. Test the nonnegative quantity $\mathbb E D_2(H-3)^2$. With $A_*=1805/9=5(10/3+3)^2$ this yields
$$
0\le A_*z+320v+960w-480\sqrt w+148\sqrt v.
$$
Indeed $32\sqrt{22/3}<87$ and $80\sqrt{6w}<61$. Substitute the budget bound for z, discard the negative coefficient of u and use $\sqrt{w}>229/1000$. With $B_*=4A_*-320=4340/9$, the resulting upper bound is
$$
A_*(753/1000-10\cdot21/400)+960\cdot21/400-480\cdot229/1000+148^2/(4B_*)<-2.
$$
Here $148\sqrt v-B_*v\le148^2/(4B_*)$. This contradiction proves the refinement.
