#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
out=$(mktemp -d)
echo "Fresh output directory $out"
if [ -f SHA256SUMS ]; then sha256sum -c --quiet SHA256SUMS; fi
python3 -c 'import sys, sympy; assert sys.version_info >= (3,10) and __debug__'
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all checks/four.cpp -o "$out/four"
"$out/four" > "$out/four.txt"
cmp "$out/four.txt" checks/four.txt
python3 checks/identity.py > "$out/identity.json"
cmp "$out/identity.json" checks/identity.json
g++ -std=c++17 -O3 checks/slot.cpp -o "$out/slot"
python3 checks/examples.py "$out/slot" > "$out/examples.json"
cmp "$out/examples.json" checks/examples.json
echo "Quartet bound, cycle identities and independent slot examples agree."
for t in fifth_opt/classify.out switch/switch3.json six/check6.out full/full_check.json small/finite.log small/eleven.log; do
    (cd "extra/$(dirname "$t")" && python3 "$(basename "$t" | cut -d. -f1).py") > "$out/$(basename "$t")"
    cmp "extra/$t" "$out/$(basename "$t")"
    echo "$t agrees."
done
bash extra/five/replay.sh
cp -R extra/endpoint "$out/endpoint"
(
 cd "$out/endpoint"
 sh run.sh > replay.log
 cmp exact.log replay.log
 python3 audit_columns.py > replay_columns.log
 cmp columns.log replay_columns.log
)
echo "All finite full-occupancy and column checks agree."
echo "R10 replay passed."
