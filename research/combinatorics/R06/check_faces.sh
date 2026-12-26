#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/margins"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
echo "$out"
python3 faces.py > "$out/faces.json"
cmp "$out/faces.json" faces.json
echo 'Matched margins/faces.json'
