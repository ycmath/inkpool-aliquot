#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [ "$#" -eq 0 ]; then
    out=$(mktemp -d ./replay.XXXXXXXX)
elif [ "$#" -eq 1 ]; then
    out=$1
    mkdir "$out"
else
    echo 'usage: sh replay.sh [new-output-directory]' >&2
    exit 2
fi
printf 'Output directory %s\n' "$out"
python3 -B verify_manifest.py
export PYTHONPATH="$PWD/source24"
python3 -B export_online.py > "$out/online_data.json"
cmp "$out/online_data.json" online_data.json
echo 'PASS regenerated inputs'
for f in obstruction contract online square; do
    python3 -B "$f.py" > "$out/$f.out"
    cmp "$out/$f.out" "checks/$f.out"
    printf 'PASS %s\n' "$f"
done
