#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
out=$(mktemp -d "$PWD/replay.XXXXXX")
echo "output=$out"
python3 -V
for name in base audit boundary barrier squares local_four twist
do
    python3 -B "$name.py" > "$out/$name.out"
    cmp "checks/$name.out" "$out/$name.out"
    echo "PASS $name"
done
echo "PASS 7/7"
