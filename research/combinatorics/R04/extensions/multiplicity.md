# Exact convexity in the number of copies of a cut

On $2m$ colors write $F_R$ for the count of valid labeled crossing pairs on a list $R$ of $r$ balanced cuts, and $S_R$ for the sum of the pair distances $h_{ij}$ in the main note. Define
$$
 g_R = S_R - m^2(m-1)(m-r+1)
 \left(1-\frac{F_R}{(m)_r^2}\right).
$$
The target bound is $g_R\ge0$. The normalizing factor is essential. Write $\Delta_A g_R=g_{R+A}-g_R$ for the effect of appending a cut.

## Mixed differences

Fix a list with $M=m-r\ge2$. Write $\widetilde{\mathbb E}_R$ for summation over valid lists of disjoint edges for $R$, divided by $(m)_r^2$. Its total mass is $F_R/(m)_r^2$. For two further cuts $A,B$ use signs $a,b$ on the $2M$ unused colors. Let $x,y,z$ denote half the sums of $a,b,ab$ on those colors. Define
$$
 E_M=\frac{M^2-z^2}{2}-(M-\tfrac12)(x^2+y^2)+2xyz-x^2y^2.
$$
Then
$$
 \Delta_A\Delta_B g_R
 =h_{AB}-m^2(m-1)\widetilde{\mathbb E}_R
            \frac{E_M}{M^2(M-1)}.
 \tag{1}
$$
Indeed the normalized conditional counts for one extra cut are $f_A=1-x^2/M^2$, $f_B=1-y^2/M^2$. The joint normalized count is
$$
 f_{AB}=1-\frac{x^2+y^2}{M(M-1)}-\frac{E_M}{M^2(M-1)^2}.
$$
To check this, for an edge $u,v$ crossing $A$ put $D=(b(u)+b(v))/2$. The number of choices for $B$ after this edge is $(M-1)^2-(y-D)^2$. Over edges crossing $A$, the two sums are $\sum D=My-xz$ and $2\sum D^2=M^2-x^2+y^2-z^2$ by multiplying the sizes and sign sums of the two sides. Expanding gives the joint count. Substitution into $(M-1)f_{AB}-M(f_A+f_B)+(M+1)$ gives (1).

## Consequences

For $A=B=C$, the initial distance is zero and the residual parameters satisfy $y=x,z=M$. Thus
$$
 \boxed{\ \Delta_C^2 g_R=
  m^2(m-1)\widetilde{\mathbb E}_R
   \frac{x^2(x^2-1)}{M^2(M-1)}\ge0\ }.
$$
The last step uses the integrality of $x$. The identity shows exactly when adding another copy causes strict curvature. There must be at least one valid choice for the prefix leaving imbalance at least two in absolute value.

For any $p\ge1$ with $r+p\le m$, summing first differences now gives
$$
 g_{R+pC}\ \ge\ p\,g_{R+C}-(p-1)g_R.
 \tag{2}
$$
In particular, if $g_R\ge0$ and $\Delta_C g_R\ge0$, then all admissible multiplicities are covered.

**Application using Research Note 3.** With $A_t=(m)_t(m+1)_t$ and $K_T$ the subset transform from that note, $g_R=m^2(m-1)(m+1)\sum_{T\subseteq R,\ |T|\ge3}K_T/A_{|T|}$. In $\Delta_C g_R$ only subsets containing the new label remain. Nonnegativity of $K_3,K_4$ proves the target bound at every order whenever one type has at least $s-3$ copies. When at most four other labels remain and two of those labels have the same type, the repeated-type result for $K_5$ in Research Note 3 gives the same conclusion. Any proof of $K_5\ge0$ on arbitrary lists immediately removes the repetition proviso in that last statement. Only cases with the displayed subset sizes at most $m$ are needed.

The convexity and the mixed difference (1) use no prior finite certificates. The application uses the stated positivity results. Neither convexity in one coordinate nor (1) by itself proves that every mixed difference is nonnegative.

## Keeping the normalized triple slack

For a labeled list put $b_R=g_R-\sum_{T\subseteq R,\ |T|=3}g_T$. Every triple containing two copies of the same cut has zero slack by the two-type equality case. Thus the subtracted sum is affine in the multiplicity of each type separately. It follows that $\Delta_C^2 b_R=\Delta_C^2 g_R\ge0$, so (2) holds for $b$ as well.

The subset expansion of $b$ starts with terms of size four. If $|R|\le3$, then $b_R=0$ and $\Delta_C b_R\ge0$ by $K_4\ge0$. If $|R|=4$ and $R+C$ has a repeated type, then $b_R\ge0$ and $\Delta_C b_R\ge0$ by $K_4\ge0$ and the repeated-type $K_5$ check. In each case $b_{R+pC}\ge0$ for every admissible $p$. This proves retention of every normalized triple contribution in the stated ranges.
