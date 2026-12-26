# A positive activation law and an analytic profile comparison

## Result

At a vertex let $n$ be the even number of colors and $d\le n$ the number of endpoint slots. Prescribe an arbitrary balanced function $f_i:[n]\to\{-1,1\}$ for each slot. A loop uses two slots. Unused colors remain available. Then the local comparison of Research Note 5, equation (2), holds whenever
$$
                         n\ge 5(d-1).
$$
The number of slots is unbounded. Any number of such vertices can be mixed with previously proven local rules. The profile inequality, its absolute version and equality classification all follow. The proof is analytic with no computation required.

The general mechanism is to interpolate the common-cut even moments by a positive law on all subsets. A pair contraction can be made to avoid any one prescribed slot. This makes it possible to control two neighboring moments at once.

## 1. An interpolation that gives a probability law

Let $t>0$ have density proportional to $(1+t^2)^{-1-n/2}$ and put $m_j=\mathbb E t^j$ for $0\le j\le n$. Substituting $t=\tan\theta$ changes the density to a multiple of $\cos^n\theta$ on $(0,\pi/2)$. Integration by parts yields
$$
 m_0=1,\qquad m_{j+2}=\frac{j+1}{n-j-1}m_j,\qquad
 m_{2j}=\frac{\binom{n/2}j}{\binom n{2j}}.
$$
In particular the even moments coincide with the common-cut magnitudes.

For $n\ge2d$ define a random set $U$ of slots by the exact masses
$$
              \Pr(U=S)=\mathbb E[t^{|S|}(1-t)^{d-|S|}].
$$
One cannot literally use $t$ as a random inclusion probability. To see why these masses are nonnegative, fold the integral over $t>1$ onto $(0,1)$ by $t\mapsto1/t$. For $j=|S|$ the new numerator on this interval is
$$
       (1-t)^{d-j}\big(t^j+(-1)^{d-j} t^{n-d}\big).
$$
This is nonnegative as $n-d\ge j$. The binomial identity shows total mass one and $\Pr(A\subseteq U)=m_{|A|}$ for every set $A$. 

For a uniform injection $\pi$ of the slots into the colors put
$$
 \mu(A)=\mathbb E\prod_{i\in A} f_i(\pi(i)),\quad
 u(A)=\mu(A)/m_{|A|}.
$$
The target is the local adjacent bound
$$
              |u(A)|+|u(B)|\le1,\qquad |A\triangle B|=1. \tag{1}
$$
It suffices for the forest argument. Use just the one group $U$, pinning other slots to zero. Draw an independent number $z$ uniformly on $[0,1)$. Inside $U$ allow an odd word with support $A$ when $z<|u(A)|$. Allow each even word unless one of its odd neighbors is allowed. No allowed words differ in one bit. The zero word is allowed because singleton moments vanish. The local acceptance probability of $A$ is exactly $|\mu(A)|$ if $A$ is odd and at least $|\mu(A)|$ if $A$ is even, by (1). Under replacement by even parity the probability is $m_{|A|}$ on even sets and zero on odd sets, exactly the common-cut reference.

## 2. Pair contraction with a protected slot

For color $c$ write $\nu_c(A)$ for the expectation over injections omitting $c$, and set $v_c(A)=\nu_c(A)/m_{|A|}$. Averaging in $c$ gives $u(A)$. For $k=|A|\ge2$ and distinct $i,j\in A$ write
$$
 L_A(i,j)=\mathbb E_c\, f_i(c)f_j(c)\nu_c(A\setminus\{i,j\}).
$$
For each fixed $i$, conditioning on all other assigned colors and using $\sum_c f_i(c)=0$ gives
$$
       (n-k+1)\mu(A)=-\sum_{j\in A\setminus\{i\}}L_A(i,j).
$$
The symmetric array $L_A$ thus has equal sums on every star. The mean of all its unordered entries equals the mean over pairs avoiding any single specified slot, if $k\ge3$. Indeed the deleted star has exactly the mean of the whole array. Dividing by $m_k$ and using the recurrence gives
$$
 u(A)=-\mathbb E_{\{i,j\},c}\, f_i(c)f_j(c)\,
              v_c(A\setminus\{i,j\}).                         \tag{2}
$$
Here the pair can be uniform on the full set, or can avoid one specified slot.

Consequently, if $B=A\cup\{b\}$ and $|A|\ge2$, we may use the very same pair in both recursions by protecting $b$ in the larger set. To prove (1) it suffices that for all adjacent $D,D'$ of sizes at most $d-2$ and arbitrary signs,
$$
                \mathbb E_c |\pm v_c(D)\pm v_c(D')|\le1.       \tag{3}
$$
The two smaller cases of (1) use $\mu(\varnothing)=1$, $\mu_1=0$ and $\mu(\{i,j\})=-\mathbb E_c f_i(c)f_j(c)/(n-1)$. In particular the theorem is immediate at $d\le2$, with a direct equality gate on a pair of slots used with probability $1/(n-1)$ for $d=2$. Assume $d\ge3$ in the rest.

## 3. A coupled color-omission argument

Condition on whether a specified color $c$ is used. If $|D|=j>0$ we get
$$
 v_c(D)=\frac{n}{n-j}u(D)
          -\lambda_j\,\mathbb E_{i\in D} f_i(c)v_c(D\setminus\{i\}),
 \qquad
 \lambda_j=\frac{j m_{j-1}}{(n-j)m_j}=\frac{m_{j+1}}{m_j}.
$$
For $j=0$ omit the second term. By Cauchy–Schwarz and the moment recurrence, whenever $1\le j\le d-2$,
$$
 \lambda_j\le \sqrt{\frac{j+1}{n-j-1}}\le\frac12 .
$$

Establish (3) by induction on the larger size of its adjacent sets. For $D=\varnothing$, $D'=\{b\}$ it holds since $v_c(D)=1$, $v_c(D')=-\lambda_1 f_b(c)$ and the latter has mean zero and magnitude less than one. At the step $|D|=k\ge1$, $D'=D\cup\{b\}$, the preceding cases of (3) imply (1) for this pair and all smaller pairs by (2), including the direct base cases of (1).

Write $A=n/(n-k)$. For all adjacent sets $P,Q$ of sizes at most $k$ one has pointwise
$$
                        |v_c(P)|+|v_c(Q)|\le 2A.
$$
Indeed the first terms of the omission recursion sum in magnitude to at most $A$ by (1). For the second terms couple the deletions. Delete a uniform slot $i$ from $P$ of size $p$ and delete that same slot in $Q=P\cup\{j\}$ with probability $p/(p+1)$, otherwise deleting $j$. The marginals are uniform and the remaining sets adjacent. Induction on the larger size now bounds the sum of the two second-term magnitudes by $(1/2)\cdot2A$. The case $p=0$ is immediate.

Fix two signs and put
$$
 V(c)=\varepsilon v_c(D)+\varepsilon'v_c(D'),\quad
 U=\mathbb E_cV(c),\quad
 H_1=A\varepsilon u(D),\quad H_2=\frac{n\varepsilon' u(D')}{n-k-1},\quad
 H=H_1+H_2.
$$
Reverse both signs if necessary so that $H\ge0$. Write $R=H-V$ for the combined second terms. The pointwise estimate above gives $|R|\le A$.

**The $L^1$ gain.** For the coupled deletion with the same slot removed in both sets, the row factor $f_i(c)$ multiplies both terms and cancels inside the absolute value. Applying (3) at the preceding size bounds the mean absolute value of their combination by $1/2$. In fact (3) holds for arbitrary two coefficients of magnitude at most one by convexity, and both $\lambda$ coefficients are at most $1/2$. When different slots are removed, apply the triangle inequality and (3) to each term separately, obtaining one as an upper bound. Thus
$$
           \mathbb E|R|\le \frac12\left(1+\frac1{k+1}\right)\le\frac34.
$$

If $H\ge A$, all $V(c)$ are nonnegative and $\mathbb E|V|=U\le1$ by (1). Otherwise
$$
 \mathbb E|V|= U+2\mathbb E(R-H)_+
 \le U+(1-H/A)(\mathbb E|R|+H-U).
$$
Here $(R-H)_+\le(1-H/A)R_+$ holds pointwise. Because $U=H/A-H_2/n$ and $-H_2=H_1-H\le A-H$, we have $U\le H/A+(A-H)/n$. Substitute this estimate into the preceding bound. With $x=H/A\in[0,1]$ it gives
$$
 \mathbb E|V|\le x^2+(1-x)\left(Ax+\frac{Ax}{n}+\frac34\right)
 =1-(1-x)\left(\frac14-\frac{k+1}{n-k}x\right)\le1 ,
$$
since $n\ge5(k+2)$ implies $(k+1)/(n-k)\le1/4$. This proves (3) and hence (1) for every adjacent pair through size $d$. The activated-set construction of section 1 applies unchanged.

The strengthened bound allows, for example, arbitrary signs on $d=101$ slots in a block of $500$ colors. The numerical factor 5 is sufficient, and no optimality is asserted.

## 4. Numerical cross-check

The separate script analytical_check.py uses integer injection sums, rational arithmetic and the classical bounds $333/106<\pi<355/113$ in six matrices with three through eight slots. It verifies the activation masses, all inclusion moments, the adjacent inequalities and each star contraction on those inputs. Run with Python 3.12 and assertions enabled.

~~~sh
python3 analytical_check.py > checks.json
cmp checks.json analytical_check.json
~~~

The examples are deterministic. Their results are cross-checks independent of the analytic proof, which requires no finite base enumeration.
