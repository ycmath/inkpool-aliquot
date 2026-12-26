"""Optional exact corollary of LOCAL.md. Run after verify_local.py."""
import gzip,json
from pathlib import Path
from fractions import Fraction as Q
from verify_local import fwht,mul,cubic,chi
from collections import Counter
def radius(B):
    O=[y for y in range(512) if y.bit_count()%2==1 and all((y^b).bit_count()not in (1,9)for b in B)]
    A=[x for x in range(512)if x not in B+O]
    w=fwht([2*int(x in B)+int(x in O) for x in range(512)])
    f=fwht([w[x]if x.bit_count()==5 else 0 for x in range(512)])
    R=[[64*(x==b)+10-2*(x^b).bit_count() for x in B]for b in B]
    T=mul([[cubic((x^b).bit_count()) for b in B]for x in A],R)
    data=Counter()
    for x,z in zip(A,T):
        alpha=Q(sum(z),7680)
        C=Q(9,2)+(chi(511,x)-2)*Q(f[x],128)
        D=8+8*((511^x) in B)-2*(alpha+int(not x.bit_count()%2))
        L=-2*(Q(f[x],128)-Q(3,2)+3*alpha)-C
        data[C,D,L]+=1
        assert D+Q(3,5)*L<=Q(48,5)
    assert data=={(6,7,3):96,(6,9,1):144,(4,6,-2):144,(18,15,-9):16}
for row in json.loads(gzip.decompress(Path(__file__).with_name('local_duals.json.gz').read_bytes())):
    radius(row['B'])
x=Q(13,100)
assert Q(15,4)+Q(48,5)*x*(8*x-1)+(16-Q(19439,4000))*x*x==Q(159527609,40000000)<4
print('Joint exclusion radius 13/100 verified')

