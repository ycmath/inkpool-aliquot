from joint import *
from itertools import permutations
import json
base=json.loads(open("packet/joint.jsonl").read().splitlines()[-1])
assert base['n']==10 and base['B']==[937,818,964]
sizes,sh,co,_,_=main(10,base['B'])
H=span([x|((x.bit_count()%2)<<10) for x in base['B']])
blocks=sorted(set(tuple(h>>i&1 for h in H[1:])for i in range(11)))
BB=list(zip(*blocks))
perms=[p for p in permutations(range(7)) if all(sizes[i]==sizes[p[i]] for i in range(7)) and all(tuple(h[i] for i in p)in BB for h in BB)]
print(len(perms))
def orb(x):
 def r(z):return min(z,tuple(s-i for s,i in zip(sizes,z)))
 return sorted({r(tuple(x[i]for i in p))for p in perms})
orbs=sorted(set(tuple(orb(x))for x in sh))
def sign(a,x):return (-1)**sum(i*d for i,d in zip(a,x))
def ids(x):return tuple(sign(j,x)for j in BB)
classes=sorted(set(ids(x)for x in sh))
A=[[sum(prod(K(s,i,d)for s,i,d in zip(sizes,a,x))for x in o)for o in orbs]for a in co]
D=[[sum(ids(x)==j for x in o) for o in orbs]for j in classes]
z=linprog([0]*len(orbs),A_eq=A+D,b_eq=[-1]*len(A)+[F(27,7)]*len(D))
print(z.message)
m=[F(float(u)).limit_denominator(100000)for u in z.x]
assert all(sum(v*w for v,w in zip(r,m))==b for r,b in zip(A+D,[-1]*len(A)+[F(27,7)]*len(D)))
print([(o[0],len(o),str(q)) for q,o in zip(m,orbs)if q])
base.update(kind="max",K=[[*x,str(q)] for q,o in zip(m,orbs) if q for x in o],cost='27/7',Y=[],extra=[],bound='from_uniform')
with open("packet/joint.jsonl","a")as file:file.write(json.dumps(base)+'\n')
