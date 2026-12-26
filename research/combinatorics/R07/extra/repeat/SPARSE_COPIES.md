# An unbounded number of copies at low occupancy

Use the notation of sections 2 and 3 of REPEATED.md. On the moving cube there are $r\ge2$ singleton axes and $\ell$ rows reading the last bit, with fixed complements permitted and no other rows. On the background $X$ the $\ell$ rows are arbitrary balanced signs. Write $B=2^{r+1}-2r$ and $n=|X|+B$.

**Theorem.** If $n\ge12\ell$, the bracket $S=A_{b-r}+A_{b+r}-2A_b$ in (2) is strictly negative. Consequently the second difference has strict sign $(-1)^{r+1}$. The number of copies is unrestricted. No claim of an optimal factor 12 is intended.

For $\ell=1$ the bracket is $-2r^2$. For $\ell=2,3$ section 3 already works at $n\ge2\ell$. Assume $\ell\ge4$, so $n\ge48$.

## Majorizing the correction terms

In (3), divide $4^\ell S$ by $2c_2\ell(n-2)_{2\ell-2}>0$. The term from singletons $J$ is $-1$. For pairs the absolute total after division is at most
$$
 \frac{(\ell-1)(3n+4)}{(n-2)(n-3)}
 \le \frac{4\ell}n \le\frac13 .
$$
Indeed each pair contributes the coefficient $6c_4/c_2-n-2G_{ij}=2r^2+4-n-2G_{ij}$ before scaling, and $r^2\le B\le n$.

For larger sets we need an absolute power-series majorant. Write $\preceq$ to mean every coefficient in absolute value is bounded by the corresponding coefficient on the right. Put $z=\sum_i v_i$. By the vanishing of the linear term in $\log Q$ and the expansions from section 3,
$$
 Q(v)\preceq \exp\left(n\sum_{k\ge2}z^k/k\right),\qquad
 \frac{H(z)}{c_2 z^2}
 \preceq \exp\left(\frac{(r-1)(r-2)}3 z^2\right)(1-z^2)^{-r}.
$$
The second inequality uses $\binom{r}{2j+1}/r\le ((r-1)(r-2)/6)^j/j!$, obtained by bounding pairs of falling factors and using $(2j+1)!\ge6^j j!$. Thus, with $M=7n/4$,
$$
 Q(v) H(z)\preceq c_2 z^2 E(z),\qquad
 E(z)=\exp\left(M\sum_{k\ge2}z^k/k\right).
$$
Here the required multiplier for the exponent is at most $n+2(r^2+2)/3\le M$.

## An elementary coefficient estimate

Put $a_j=[z^j]E(z)$. Then $a_0=1$, $a_1=0$ and
$$
 k a_k=(k-1)a_{k-1}+M a_{k-2}\qquad(k\ge2)
$$
by differentiating. Let $P_j=(5n/4)^j/j!$. Induction for $0\le j\le\ell-1$ gives
$$
 a_{2j}\le P_j,\qquad a_{2j+1}\le (10/3)P_j.
$$
Indeed the even step needs $(2j-1)10/3+M\le 5n/2$, which follows from $j\le n/12$. For the odd step divide by $P_j$ and use $MP_{j-1}/P_j=7j/5$ to get the bound $[2j+(10/3)(7j/5)]/(2j+1)\le10/3$.

For $|J|=j+1\ge3$, the coefficient of the required squared monomial in $z^{2j+2}$ is $(2j+2)!/2^{j+1}$. Thus the total absolute contribution at this size after division is at most
$$
 \frac{\binom{\ell}{j+1}}{\ell}
       \frac{(2j+2)!\,P_j}{2(n-2)_{2j}}
 \le \frac{(2j+2)!}{2j!(j+1)!}\left(\frac{5\ell}{4n}\right)^j .
$$
For the last inequality, each factor $(\ell-a)/[(n-2a)(n-2a-1)]$ with $1\le a\le j$ is at most $\ell/n^2$ because $(4a+1)/n\le a/\ell$.

The coefficients $(2j+2)!/(2j!(j+1)!)$ have generating function $(1-4x)^{-3/2}$, by differentiating the central binomial series. Summing from $j=2$ at $x=5/48$ bounds the tail by
$$
 (12/7)^{3/2}-1-5/8<2/3 .
$$
Together with the pair estimate, the absolute corrections are strictly smaller than one. This proves the theorem.

## Additional checks

The numerical examples in sparse_copies.py use the direct slot recurrence for the three values defining $S$. They separately verify the truncated coefficient bounds by exact rational arithmetic. These checks illustrate the analytic argument. They are not needed to prove the theorem.

~~~sh
out=$(mktemp -d)
python3 sparse_copies.py > "$out/sparse_copies.json"
cmp sparse_copies.json "$out/sparse_copies.json"
~~~
