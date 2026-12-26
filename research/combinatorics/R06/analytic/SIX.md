## Extra corollary, six slots for all even block sizes

The profile comparison also holds at vertices with at most six slots for every even $n$. For $n\le8$ use the small blocks in Note 5. For $n\ge26$ use the analytic theorem. The remaining eight cases $10\le n\le24$ have short *finite* certificates. Pad to six slots with arbitrary balanced rows.

Use the activation law above for $n\ge12$. At $n=10$ instead activate all six slots with probability $1/21$, or activate exactly the pair $P$ with probability $4/63$ for each of the fifteen choices of $P$. Total probability equals one. The inclusion probabilities $m_j$ then have $m_2=1/9$ and $m_3=m_4=m_5=m_6=1/21$. In particular $m_4=r_{10}(4)$ and $m_6=r_{10}(6)$ as required.

For $j=|D|\le4$ write
$$
        w_c(D)=\frac{(j+1)\nu_c(D)}{(n-j-1)m_{j+2}}.
$$
The pair formula (2) always holds with $w$ in place of $v$, since this expression follows directly from the star identity before applying the recurrence. When $n\ge12$, $w=v$. At $n=10$ the multipliers of $\nu_c(D)$ for $j=0,1,2,3,4$ respectively are $1,21/4,9,14,21$.

It therefore suffices to check
$$
     \sum_c |w_c([j])\pm w_c([j-1])|\le n,
         \qquad 1\le j\le4,
$$
for every ordered quadruple of balanced rows, by relabeling rows. The program `six.cpp` splits the $n$ colors into the sixteen possible sign patterns in all ways with balanced row sums. Each new row refines each existing cell by choosing its count of negative entries, subject only to total $n/2$ negatives. All column multisets occur.

**Exact computation.** For each omitted color $c$, let $q(A)$ be the sum over the remaining colors of the product of rows in $A$. The unnormalized injection sum $T(D)=(n-1)_j\nu_c(D)$ obeys
$$
 T(\varnothing)=1,\qquad
 T(D)=\sum_{i\in B\subseteq D}(-1)^{|B|-1}(|B|-1)!q(B)T(D\setminus B),
$$
with $i$ fixed in $D$. This is inclusion-exclusion on equal colors. Indeed in the signed sum over permutations with colors constant on each cycle, the sign sum of permutations preserving an assignment vanishes if it has repeated colors, and equals one otherwise. Split off the cycle containing $i$ to get the recurrence.

For $n\ge12$ the multipliers of $T$ for $j=0,1,2,3,4$ are
$$
  1,\quad \frac{\pi}{(n-1)b_n},\quad \frac1{n-2},\quad
  \frac{\pi}{2(n-1)(n-3)b_n},\quad \frac{1}{3(n-2)(n-4)},
$$
where $b_n=\pi m_1$ satisfies $b_2=2$ and $b_{n+2}=n b_n/(n+1)$ by integrating powers of cosine. Replace $\pi$ in the odd multipliers by the upper bound $355/113$. For fixed rows the maximum over both signs of the sum of absolute values is an even convex function of the odd multiplier, hence nondecreasing for nonnegative values. Clearing denominators therefore gives a sufficient integer check.

The ordered table counts for $n=10,12,14,16,18,20,22,24$ respectively are $5{,}368$, $17{,}308$, $49{,}832$, $130{,}739$, $317{,}216$, $720{,}264$, $1{,}544{,}576$, $3{,}151{,}812$. In every case all four maxima equal the scaled bound. Exact results are in `six.csv`. No random seed is used.

~~~sh
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined six.cpp -o six
./six > results.csv
cmp results.csv six.csv
~~~
