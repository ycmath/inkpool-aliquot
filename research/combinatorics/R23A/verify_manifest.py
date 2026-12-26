"""Check the delivered files without examining any extra reproduction directory."""
from pathlib import Path
from hashlib import sha256
here=Path(__file__).resolve().parent
rows=(here/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
for row in rows:
    h,name=row.split('  ',1)
    p=(here/name).resolve()
    assert here in p.parents and p.is_file()
    if h!=sha256(p.read_bytes()).hexdigest():raise ValueError(name)
print('SHA256 matched',len(rows),'files')
