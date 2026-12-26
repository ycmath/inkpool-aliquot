#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
echo "Fresh output directory $out"
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1
for i in bridge endpoints profile; do
    python3 "checks/$i.py" > "$out/$i.json"
    cmp "checks/$i.json" "$out/$i.json"
    echo "$i replayed"
done
cp extra/dense/verify_dense.py "$out/"
python3 "$out/verify_dense.py" > "$out/dense.stdout"
cmp extra/dense/dense_checks.csv "$out/dense_checks.csv"
python3 - "$out" <<'PY'
from pathlib import Path
import json,sys
a,b=(json.loads(q.read_text()) for q in (Path("extra/dense/dense_run.json"),Path(sys.argv[1])/"dense_run.json"))
for record in a,b:record.pop("python")
assert a==b and a["checks"]==5075
print("dense replayed")
PY
for i in four/four switch/switch_check spectrum/equality spectrum/verify; do
    d=$(dirname "$i")
    q=$(basename "$i")
    j=$q
    if [[ "$q" == verify ]]; then j=results; fi
    python3 "extra/$i.py" > "$out/$j.json"
    cmp "extra/$d/$j.json" "$out/$j.json"
    echo "$i replayed"
done
echo 'All eight checks agree.'
