#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1
export PYTHONUTF8=1
unset PYTHONOPTIMIZE
if [ "$#" -eq 0 ]; then out="$(mktemp -d ./replay.XXXXXXXX)"; else out=$1; mkdir "$out"; fi
echo "Output: $out"
for f in base row_counterexample tiles witness crossing square_cert stars star7 paths access switch strata; do
    python3 -B "$f.py" > "$out/$f.out"
    cmp "checks/$f.out" "$out/$f.out"
    printf 'PASS  %s\n' "$f"
done
python3 -B verify_manifest.py
