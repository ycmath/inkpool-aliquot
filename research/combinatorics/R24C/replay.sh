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
    echo "usage: sh replay.sh [new-output-directory]" >&2
    exit 2
fi
printf 'Output directory %s\n' "$out"
python3 -B verify_manifest.py
for f in blind choose refine policy adaptive fixed factor memory_codes identity_queries; do
    python3 -B "$f.py" > "$out/$f.out"
    cmp "$out/$f.out" "checks/$f.out"
    printf 'PASS %s\n' "$f"
done

