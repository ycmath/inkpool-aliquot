#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1
export PYTHONUTF8=1
unset PYTHONOPTIMIZE
if [ "$#" -eq 0 ]; then
    out="$(mktemp -d ./replay.XXXXXXXX)"
else
    out=$1
    mkdir "$out"
fi
out="$(cd "$out" && pwd)"
echo "Output: $out"
python3 -B verify_manifest.py
cmp words.txt Balanced_Cuts_R19/words.txt
sh Balanced_Cuts_R19/replay.sh "$out/r19"
for f in gate projected_cost transfer lower lower_words equality switching; do
    python3 -B "$f.py" > "$out/$f.out"
    cmp "checks/$f.out" "$out/$f.out"
    printf 'PASS  %s\n' "$f"
done
echo "All 12 parent checks and 7 current checks matched."

