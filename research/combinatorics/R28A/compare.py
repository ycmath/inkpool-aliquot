"""Optional provenance check. Pass R25B/online_data.json and R27A/cases.json."""
from model import *
import hashlib
import json
import sys
from pathlib import Path

def read(path,expected):
    raw=Path(path).read_bytes()
    digest=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    assert digest==expected
    return json.loads(raw)[27]

if __name__=='__main__':
    r,p,*_=read(sys.argv[1],"f5c9caa2d321a7c633e84d8e676af66f2d1816f3")
    assert tuple(map(tuple,r))==R
    assert len(p)==256 and {key(bytes.fromhex(v)) for v in p}==set(map(key,W))
    case=read(sys.argv[2],"03ef556631f1e0d5168f374b8996877ba1dc0adb")
    assert tuple(map(tuple,case['questions']))==Q
    assert sorted(''.join(str(int(q in s)) for q in Q) for s in S)==sorted(case['replies'])
    print("R25B 256 labelled matrices, R27A 16 columns and 16 rows")
    print("PASS")
