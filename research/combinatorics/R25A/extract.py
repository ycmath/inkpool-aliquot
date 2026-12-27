"""Optional export from the source24 directory in R25B or the pinned R24C.
Invocation: PYTHONPATH=/path/to/R24C python3 -B extract.py
No files are modified. The JSON on stdout is the delivered cases.json.
"""
import json
from adaptive import templates,table

def exported():
    records=[]
    for i in range(28):
        _,Q,W=table(*templates(),i)
        T=sorted(set(w[0] for w in W))
        J=[j for j in range(len(Q)) if len({a[j] for a in T})>1]
        records.append(dict(id=i,questions=[Q[j] for j in J],
                            replies=[''.join(str(int(a[j])) for j in J) for a in T]))
    return records


if __name__=='__main__':
    print(json.dumps(exported(),indent=1))
