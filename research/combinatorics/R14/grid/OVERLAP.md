# Using all ten deletions at once

Under the hypotheses of GRID_PROOF.md, a weighted refinement of the nine-coordinate estimate gives

$$
\boxed{3-V_5+V_9/3>19/100\quad(n=9)},\qquad
\boxed{M_{10}<45/8=5.625}.
$$

## A change of budget

Keep the notation of the nine-coordinate proof, in particular $w=V_9$ and $\delta=3-V_5$. Suppose $\delta+w/3\le19/100$. Then $\delta\le19/100$ and $v/45\le19/4500<1/225$, so the eight-set with smallest eighth-moment magnitude still satisfies the hypothesis of the row inequality. The argument with signs, graph duals and clipping radii therefore needs no change.

Section 1 of GRID_PROOF.md gives
$$
v+\tfrac{10}3w+\mathbb E Z/4\le \delta+w/3 .
$$
For each slope take
$$
K=\max\{4-12\ell,\;3(16-24\ell)/10\},\qquad c=K/12 .
$$
This ensures $36\mathbb E(e^2-\ell e+ch)\le K(\delta+w/3)$. Both branches obey $3c+\ell\le2$, $0<c<1$, $1/2\le T<1$ on the slope range. The same interpolation and box test now have $\tau=19/100$ and establish $\delta+w/3>19/100$. The script boost.py applies this single change of budget and target with the same grid and slopes.

## The overlap estimate

For a ten-coordinate law set $\Delta=6-V_5$ and let $V_j^{(i)}$ be the energy after omitting position $i$. Then
$$
\sum_{i=1}^{10}\big(3-V_5^{(i)}+V_9^{(i)}/3\big)
=5\Delta+V_9/3>19/10.
$$
Here each size-five set survives five deletions, whereas a size-nine set survives just one.

For the original ten coordinates let $D$ be the density, $A(x)=D(-x)$ and $B(x)$ the sum of D over all ten single-sign flips of x. Expanding in characters,
$$
2\Delta=\mathbb E(2A+B)+6V_7+4V_8+10V_9+8V_{10}\ge10V_9.
$$
Indeed $2A+B$ has multipliers $2(-1)^j+10-2j$ on level j. Thus
$$
(5+1/15)\Delta\ \ge\ 5\Delta+V_9/3\ >\ 19/10,
$$
so $\Delta>3/8$. Compactness gives $M_{10}<45/8$.

This is a case where the weaker price of a single coordinate mask improves the joint result after counting its lower multiplicity. The check of the row inequality in rows.py is shared. Run boost.py with Python 3.10+ and assertions enabled. The reference output is boost.out, no seed is used.
