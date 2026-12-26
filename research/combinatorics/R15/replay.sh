#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
out="$(mktemp -d)"
echo "Output directory $out"
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
if Path('SHA256SUMS').exists():
    for line in Path('SHA256SUMS').read_text().splitlines():
        h,f=line.split('  ',1)
        assert sha256(Path(f).read_bytes()).hexdigest()==h,f
    print("File hashes verified")
PY
for f in verify lattice classes cross; do
    (cd base && python3 "$f.py") >"$out/$f.out"
    diff -u "base/$f.out" "$out/$f.out"
done
(cd base && python3 extensions.py) >"$out/ext.json"
cmp base/ext.json "$out/ext.json"
python3 joint.py >"$out/joint.json"
cmp checks/joint.json "$out/joint.json"
python3 chain.py >"$out/chain.out"
diff -u checks/chain.out "$out/chain.out"
python3 matchings.py >"$out/match.out"
diff -u checks/match.out "$out/match.out"
python3 construct.py 5 --matching 26 >"$out/example.csv"
cmp checks/example.csv "$out/example.csv"
python3 - <<'PY'
from construct import build, score
for m in range(7):
    print('step',m,score(m,build(m,26 if m>=5 else 0,order=tuple(reversed(range(8))),flip=(m==6))))
PY
(cd den && python3 verify.py) >"$out/den.out"
diff -u den/verify.out "$out/den.out"
(cd local && python3 verify_local.py) >"$out/local.out"
diff -u local/local.out "$out/local.out"
(cd local && python3 radius13.py)
echo "Core checks passed"
if test "${1:-}" = "--full"; then
    (cd grid && python3 verify.py) >"$out/grid.out"
    diff -u grid/expected.out "$out/grid.out"
    echo "Continuous bounds passed"
fi
