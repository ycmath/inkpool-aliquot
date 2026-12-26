from fractions import Fraction as F
from math import comb,log2

def marked(H,r,T,z):
    def conv(x,y):
        return [sum(comb(j,i)*x[i]*y[j-i] for i in range(j+1)) for j in range(r)]
    m=[1]*r
    y=[1]+[0]*(r-1)
    for _ in range(H):
        y=conv(m,y)
        m=[1]+[z*v for v in conv(m,m)[1:]]
    return y[-1]/((r-1)**(r-1)*z**(T+r-1-H))
