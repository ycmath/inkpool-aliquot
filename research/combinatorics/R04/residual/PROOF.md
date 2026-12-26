# A finite correction table and an isolated recovery layer

The R3 notation is used throughout. The inequality holds for all balanced cuts when $2\le s\le m\le38$. The separate table at 37 needs only single deletions. The result at 38 uses two deletions at one layer and one deletion elsewhere. All arithmetic needed for the certificate is integral.

## Residual inequality

At $2n$ remaining colors and $k$ remaining labels, let $x_i$ be the half sum of cut $i$ and $z_{ij}$ the half dot product. Write
$$
E_n(x,y,z)=\tfrac12(n^2-z^2)-(n-\tfrac12)(x^2+y^2)+2xyz-x^2y^2 .
$$
For $k\ge3$ use the table $D_n$ and set $D_{n,2}=0$. Put $W=E+D$ and
$$
L=\frac{\sum_i x_i^2}{n}+\frac{\sum_{i<j}W_n(x_i,x_j,z_{ij})}{n^2(n-1)},\qquad
Q=(n-k+1)\left(1-\frac{F}{(n)_k^2}\right).
$$
Omit the second term of $L$ for $k=1$. Then $L=Q$ for $k=1,2$. At balanced starts $D$ vanishes. To certify the target it suffices to prove $L\ge Q$ on the residual domain $k\le n\le B$, $|x_i|\le B-n$.

Write $\mathcal B$ for the average over the $k$ labels $i$ of the quantity
$$
\frac{(n-k+1)x_i^2+\sum_{e\ \mathrm{crossing}\ i}L'(i,e)}{n^2}.
$$
The same recursion fixes $Q$. For each triple $R$ use the conservative slack
$$
d_n(R)=(n-1)\sum_{\{a,b\}\subset R}\left[(n-2)E_n(a,b)+nD_n(a,b)\right]
-\sum_{i\in R}\sum_{e\ \mathrm{crossing}\ i}(E_{n-1}+D_{n-1})(R-i\mid e).
$$
Here the child uses the full table even at two remaining labels. Since $D_n\ge0$, replacing $k/(k-2)$ by $n/(n-2)$ and keeping the full child correction can only lower the R3 triple slack. Thus
$$
L-\mathcal B L\ge c_{n,k}\sum_R d_n(R),\qquad
c_{n,k}=\frac1{kn^2(n-1)^2(n-2)} .
$$
For $k=3$ one may omit the child $D_{n-1}$, because the next state has two labels.

## How the table is constructed

Use the fixed scale $10^9$ for $D$, $E$, and $d$. Orient and sort each pair to have $x\ge y\ge0$, changing the sign of $z$ when exactly one column is reversed. When an imbalance is zero the correction is zero. At $n=2$ initialize the full table to zero. At each larger $n$, start the new table from zero and process all triples of cuts with $x_1\ge x_2\ge x_3\ge0$ in two passes. The first uses $x_3=0$, the second $x_3>0$. Freeze the table at the beginning of each pass.

For a scaled shortfall $U=-10^9d_n(R)>0$ use the integer weights
$$
w_n(x,y,z)=
\begin{cases}
0&nxy=z,\\
x^2y^2(2n+z)&\text{otherwise}.
\end{cases}
$$
For each of its three pairs the requested increase in the scaled table is
$$
\left\lceil\frac{U w_n}{n(n-1)\sum_{\rm three\ pairs}w_n}\right\rceil.
$$
If all weights are zero, record the obstruction. At the end of the pass add the maximum requested increase per pair. Repeated appearances are counted in the denominator and their increases can be applied simultaneously. Every permitted increase is nonnegative, so earlier successful tests at this layer remain successful. The first pass fixes all constraints with at most one active pair before the three-pair allocation. The weight and ordering were chosen exploratorily. The proof checks the resulting table independently of the generation rule.

## Where the second deletion is needed

For $B=38$ there are four failed triple records. All occur at $n=33$ and are equivalent under signed permutations to the sign counts $(0,28,5,0,5,0,28,0)$, with bit $i$ of a mask equal to 1 for a negative sign on label $i$. Their imbalances are $(5,0,0)$. For each, omitting the child correction already gives a nonnegative test at $k=3$.

For $k\ge4$ expand $L-\mathcal B^2 L$. Split the first sum over triples equally among the $k-3$ containing quartets. The fourth label of each child triple is exactly the label deleted first. After removing the positive multiplier $c_{n,k}/(k-3)$, the contribution of a quartet $U$ is bounded below by
$$
\sum_{R\subset U,\,|R|=3}d_n(R)+
\frac{k-3}{(k-1)(n-2)(n-3)}
\sum_{i\in U}\sum_{e\ \mathrm{crossing}\ i}d_{n-1}(U-i\mid e).
$$
At the preceding layer $n-1=32$ all child slacks are nonnegative. Thus only quartets containing a failed parent triple require testing. For each, use $(k-3)/(k-1)\ge1/3$ and verify
$$
3(n-2)(n-3)\sum_{R\subset U,\,|R|=3}d_n(R)
+\sum_{i\in U}\sum_{e\ \mathrm{crossing}\ i}d_{n-1}(U-i\mid e)\ge0 .
$$
Every possible fourth cut is represented by splitting each of the eight sign counts into two nonnegative counts and retaining $|x_4|\le5$. All 10,194 extensions pass with strict inequality. In other layers the one-step bound suffices. Strong induction on $k$ now proves $L\ge Q$. This does not require the one-step slack itself to be nonnegative on the exceptional layer.

## Exhaustiveness and files

The constructor enumerates all triples from the eight sign counts. The independent verifiers use $v_0=(+++),v_1=(+--),v_2=(-+-),v_3=(--+)$ and their opposites. For fixed sorted $x$ and triple half product $t\in[-n,n]$, the excess counts satisfy $2b_j=v_j\cdot x+t$. Integral excesses give counts $r_j+(b_j)_+$ and $r_j+(-b_j)_+$, where $r_j\ge0$ and $2\sum r_j=2n-\sum|b_j|$. These are exactly the possible count tables. For the pair table, all four counts $(n+ix+jy+ijz)/2$ with $i,j=\pm1$ must be nonnegative integers. For each deletion, retain the product of the two class sizes as its multiplicity. Both verifiers use signed 128-bit arithmetic for sums, with checked signed 64-bit table entries. The tests do not require an assumption on the number of distinct cut types.

- build.cpp produces the two correction tables and logs. The construction logs report all-weight-zero shortfalls. The verifier recomputes all inequalities from the final tables.
- verify.cpp checks the single-deletion proof at 37 with 27,925 pair rows, 59,362,322 triple tests and 13,138 zero lower bounds.
- recover.cpp checks 30,795 pair rows and 71,707,140 triple records at 38, then all necessary quartets. The last column gives the minimum of the final displayed expression times $10^9$ at the recovery layer.
- A22.cpp is a separate check of R3 correction A at $B=22$ with the exact two-label boundary. Its 16 failed triple records at $n=14$ reduce to four representatives. The same two-deletion argument works for all 24,868 extensions. The last row gives the count, failures and minimum after multiplication by $\prod_{j=0}^2 [300(n-j)^5]$.
- obstructions.py uses exact fractions to show why no automatic two-step theorem for either unmodified R3 schedule follows. Both counterexamples are reachable from balanced starts. The file obstructions.json includes the actual residual values, each quartet contribution, and the separate positive slack at the balanced start.

No random seed is used. Run the following commands from the directory of this note. The correction files already suffice for the proof, without running the construction.

~~~sh
g++ -std=c++17 -O3 verify.cpp -o verify
./verify 37 < correction37.tsv > check37.tsv
cmp check37.tsv verify37.tsv
g++ -std=c++17 -O3 recover.cpp -o recover
./recover 38 < correction38.tsv > check38.tsv
cmp check38.tsv recover38.tsv
g++ -std=c++17 -O3 A22.cpp -o a22
./a22 > checkA.tsv
cmp checkA.tsv A22.tsv
python3 obstructions.py > check_obstructions.json
cmp check_obstructions.json obstructions.json
g++ -std=c++17 -O3 build.cpp -o build
./build 37 > table37.tsv 2> log37.tsv
./build 38 > table38.tsv 2> log38.tsv
cmp table37.tsv correction37.tsv
cmp table38.tsv correction38.tsv
cmp log37.tsv build37.tsv
cmp log38.tsv build38.tsv
~~~


## Reachable failures of unconditional recovery

For the original A correction take 15 copies of A and one of B. On 32 colors use 17 signs $(+,-)$, nine $(-,+)$ and six $(-,-)$. Thus $x_A=1$, $x_B=-7$. The 15 copies of A require all 15 negative A colors. The B edge must use a positive B endpoint, which is also negative at A. Hence $F=0$. Add 14 colors positive at B, six of which are positive at A. A new column C is positive on 16 original colors and alternates on the 14 new colors. Add seven labels C. This makes all columns balanced and allows seven successive deletions of the new pairs. At the residual state the two-step gap equals $-2044957760833/4934556712960000$. Every AAAB quartet gives $-157304443141/172709484953600000$, and all AAAA quartets give zero.

For B use residual counts $(0,18,4,0,4,0,18,0)$ on 44 colors and multiplicities $(1,10,11)$. Add four pairs with words $(-,+,+)$ and $(-,-,-)$, and four B labels. This restores balance. The two-step gap equals $-27228/492848125$. The ABBC and ABCC quartets are negative. Other quartets include positive values, but do not restore the sum. The table in obstructions.json shows the separate three-step gaps are positive in both examples. Neither failure concerns the target balanced inequality.

The exploratory rows of failures.csv concern variants of the allocation weight. They record what happened during selection of the final construction. The proof uses only the fixed final tables and the exhaustive sign-count verifiers.
