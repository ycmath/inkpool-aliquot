# Comparing two different new cuts

Use the notation of MULTIPLICITY.md. Let $q=|J|$ and $b=m-q\ge2$. For each matching $M$ of $J$ compute three numbers on the $2b$ remaining colors. Use $\alpha,\beta$ for signs of cuts $A,B$.

$$
 x=\tfrac12\sum\alpha,\qquad y=\tfrac12\sum\beta,\qquad z=\tfrac12\sum\alpha\beta.
$$

The mixed difference, which adjoins one copy of each cut, is
$$
\begin{aligned}
 G_{JAB}-G_{JA}-G_{JB}+G_J
 &=\frac{2\delta_{AB}(m-\delta_{AB})}{m^2(m-1)}
  -\sum_{i\in J} H_{ABi}
  +\frac{\sum_M R_M}{(m)_q^2 b^2(b-1)},\\
 R_M&=(b-\tfrac12)(x^2+y^2)+x^2y^2-2xyz-\tfrac12(b^2-z^2).
\end{aligned}
$$

To prove it, count the disjoint extensions of each $M$. There are $(b^2-x^2)(b^2-y^2)$ choices before disjointness. Subtract $\sum_v(b-x\alpha_v)(b-y\beta_v)$ for shared endpoints. This subtracts each edge crossing both cuts twice, so add back $(b^2-x^2-y^2+z^2)/2$, obtained by summing the two crossing indicators over ordered pairs and dividing by two. Normalize the four counts as in the definition of $G$ and cancel terms. For $A=B$ this immediately gives the multiplicity formula since $x=y,z=b$.

When the cuts differ, $R_M$ can be negative even for an empty background. There is an exact separation into a nonnegative part and the overlap term $-(b^2-z^2)/2$. Indeed
$$
 R_M+\tfrac12(b^2-z^2)
 =(b-\tfrac12)(|x|-|y|)^2+|xy|(|xy|-1)+2(b|xy|-xyz)\ge0.
$$
All summands are nonnegative by integrality and $|z|\le b$. This is a potential route to lower bounds via average residual overlap. Discarding all three terms can leave too little. For example, $m=4$ and $J$ two copies of the same cut $C$, with $A,B,C$ the three independent coordinate cuts on eight words, give $\delta_{AB}=2$, $H_{ABC}=1/9$. Thus the first two terms of the mixed difference already sum to $1/6-2/9<0$. The full mixed difference is positive by (2) in MULTIPLICITY.md.

For deterministic checks, run the following in this directory with assertions enabled.

~~~bash
out=$(mktemp -d)
PYTHONDONTWRITEBYTECODE=1 python3 mixed.py > "$out/mixed.json"
cmp mixed.json "$out/mixed.json"
~~~

The signs on these few samples are exploratory. The formula and the nonnegative decomposition are analytic. General mixed nonnegativity remains open in this note.
