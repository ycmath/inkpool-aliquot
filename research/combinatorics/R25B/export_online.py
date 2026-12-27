"""Optional regeneration with R24C at 5f12a5060140230da449a0a4cfb7f07d5dc7f96f.
Print to a fresh path and compare with online_data.json.
"""
from adaptive import table,templates,answer,energy,certificate,tree
import json

D=[]
for i in range(28):
    R,Q,W=table(*templates(),i)
    k,e,_=answer(R)
    df,tf=tree(R,Q,W,'first')
    dr,tr=tree(R,Q,W,'route')
    plans=certificate(R,W,tf,'first') if df<dr else certificate(R,W,tr,'route')
    D.append([R,[bytes(p).hex() for a,b,p in W],k,str(energy(R)+e),df,dr,plans])
print(json.dumps(D,separators=(',',':')))
