#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
fresh=$(mktemp -d)
echo "Output $fresh"

python3 run.py "$fresh"/core
python3 third.py > "$fresh"/third.json
python3 signed.py > "$fresh"/signed.json
python3 dyadic.py > "$fresh"/dyadic.json
g++ -O3 -std=c++17 cap4_h8.cpp -o "$fresh"/cap4
"$fresh"/cap4 > "$fresh"/cap4_h8.txt
diff -r results/core "$fresh"/core
diff results/third.json "$fresh"/third.json
diff results/signed.json "$fresh"/signed.json
diff results/cap4_h8.txt "$fresh"/cap4_h8.txt
diff results/dyadic.json "$fresh"/dyadic.json
echo PASS
