# The 13 percent corollary

Continue with (6) of LOCAL.md. Put $\alpha=Z^{\mathsf T}{\bf1}$. The linear loss in (2) can also be obtained from $-2\langle f,\eta\rangle$, where $f$ is $9/2$ on $B$ and $3/2$ on $O$. Thus
$$L=-2(f_A-\tfrac32{\bf1}+3\alpha)-C,\qquad L^{\mathsf T}a=0.$$
The triples $(C_x,D_x,L_x)$ take the values $(6,7,3),(6,9,1),(4,6,-2),(18,15,-9)$ with multiplicities $96,144,144,16$ on each support. In particular $D+(3/5)L\le (48/5){\bf1}$ entrywise.

When $1/8\le\xi\le13/100$, use $D^{\mathsf T}a\le(48/5)\xi$. The result for smaller $\xi$ is already stronger. We obtain
$$
 V_5(X,W)\le15/4+(48/5)\xi(8\xi-1)+(16-19439/4000)\xi^2
 \le159527609/40000000<4.
$$
The middle expression is increasing on this interval. The optional checker `python3 radius13.py` verifies the four triples and the final rational arithmetic.
