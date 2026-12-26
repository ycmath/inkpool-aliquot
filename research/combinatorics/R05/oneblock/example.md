# An example outside the earlier structural cases

Take $m=45$, $s=n=m-2=43$. Give the block names $0,1,2,3$, and the ordinary colours names $P_j,M_j$ for $0\le j<n$. In row $i=0,\ldots,n-1$ the positive colours are
$$
 \{0,1+(i\bmod 3)\}\cup\{P_j:j\ne i\}\cup\{M_i\}.
$$

All $n$ ordinary pairs are separated. On the first three rows each of the four block sign words has product $+1$. The ordinary pairs cancel in the difference between counts of opposite words, so a full separated pairing is impossible even allowing pairs between the block and ordinary colours. The exchange distance between rows is two when their block types agree and three otherwise. All rows are distinct even up to complement. Their distances rule out orienting the rows to share a common positive core of size $m-1$. The example also lies beyond $s\le28$, $m\le38$ and $m\ge256s$.

## Exact calculation independent of the cycle method

Each row has one positive and one negative slot. The first stage processes rows and chooses whether each slot receives a block colour and which one. Each such choice must respect its prescribed sign and the set of block colours previously used. Store that set and three counts $t,u,v$ of rows still needing both slots, only the positive slot, only the negative slot respectively. Transition counts use integers.

The remaining ordinary directions are symmetric under simultaneous permutation of row names and ordinary pair names. A positive slot can use $P_j$ unless $j$ is its own index, in which case it may only use $M_j$ from that pair. Negative slots have the reverse rule. Call a slot reversed when it takes the exceptional colour with its own index. Among the $t$ rows needing both slots choose $i$ reversed in both, $j$ reversed only in the positive slot, $k$ reversed only in the negative slot and $r=t-i-j-k$ in neither. Choose $a$ reversals among the $u$ positive-only rows and $b$ among the $v$ negative-only rows.

Write $A(N,p,h)=\sum_{\ell=0}^{h}(-1)^\ell\binom h\ell(N-\ell)_{p-\ell}$ for the number of injections from $p$ slots into $N$ colours avoiding $h$ disjoint forbidden positions, with value zero for $p>N$. Once the reversed slots are fixed, the two remaining pools are independent. The count is
$$
 \sum_{i,j,k,a,b}
 \binom{t}{i,j,k,r}\binom ua\binom vb
 A(n-i-k-b,r+k+u-a,r+u-a)
 A(n-i-j-a,r+j+v-b,r+v-b).
$$
For instance a negative reversal consumes a $P$ colour, making the diagonal prohibition unnecessary for any remaining positive slot of its own row. This gives the third argument of the first factor. Multiplying by the first-stage frequencies and summing gives the exact count $F$.

The same computation with three rows gives all triple contributions. Only the multiset of their block types matters, since every selected row still has a distinct ordinary pair. The code also checks the Gram expression for each triple as a consistency test. Its use is unnecessary for the lower bound.

| Quantity | Result at $m=45,s=43$ |
|---|---:|
| $\sum h_{ij}$ | $204596$ |
| $\sum H_J$ for triples | $1331771/10536075$ |
| Pair lower bound on $F/(m)_s^2$ | $15676/66825\approx0.234582866$ |
| Triple lower bound, omitting the overlap term | $8746519/31608225\approx0.276716551$ |
| Independently counted fraction | $\approx0.600112805$ |

The exact integers and rational fraction are in example.json. The comparison for $m=5,6,7,8$ additionally counts all valid lists directly via a bit mask of used colours. All four small counts agree. Generate the output with Python 3.12 using only the standard library.

~~~sh
python3 example.py > check_example.json
cmp check_example.json example.json
~~~
