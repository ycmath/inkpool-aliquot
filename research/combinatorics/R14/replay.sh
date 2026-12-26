#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
tmp="$(mktemp -d)"
echo "Results in $tmp"
if test -f SHA256SUMS; then
  python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
for line in Path("SHA256SUMS").read_text().splitlines():
    h,f=line.split("  ",1)
    assert sha256(Path(f).read_bytes()).hexdigest()==h,f
print("Manifest verified")
PY
fi
python3 cross.py >"$tmp/cross.out"
diff -u checks/cross.out "$tmp/cross.out"
python3 extensions.py >"$tmp/ext.json"
cmp checks/ext.json "$tmp/ext.json"
python3 neighborhood.py >"$tmp/neighborhood.out"
diff -u checks/neighborhood.out "$tmp/neighborhood.out"
for f in verify lattice classes; do
  (cd finite && python3 "$f.py") >"$tmp/$f.out"
  diff -u "finite/$f.out" "$tmp/$f.out"
done
(cd grid && python3 rows.py) >"$tmp/rows.out"
head -2 grid/checks.out | diff -u - "$tmp/rows.out"
python3 - <<'PY'
from fractions import Fraction as Q
A=Q(1805,9);B=4*A-320
assert B==Q(4340,9) and 960<8*A
assert Q(87)**2>32**2*Q(22,3) and Q(61)**2>80**2*6*Q(753,8000)
assert 3*(Q(19,10)-5*Q(753,2000))==Q(21,400)>Q(229,1000)**2
assert A*(Q(753,1000)-10*Q(21,400))+960*Q(21,400)-480*Q(229,1000)+Q(148**2,4)/B==-Q(79343,32550)<-2
print("Core checks passed")
PY
if test "${1:-}" = "--full"; then
  (cd grid && python3 boost.py) >"$tmp/boost.out" &
  pid=$!
  (cd grid && python3 boxes.py) >"$tmp/boxes.out"
  wait "$pid"
  cat "$tmp/rows.out" "$tmp/boxes.out" > "$tmp/checks.out"
  diff -u grid/checks.out "$tmp/checks.out"
  diff -u grid/boost.out "$tmp/boost.out"
  echo "Both continuous box bounds verified"
fi
