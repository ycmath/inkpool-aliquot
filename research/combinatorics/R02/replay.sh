#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
out="${1:-replay}"
mkdir "$out"
g++ -O3 -std=c++17 src/local.cpp -o "$out/local"
"$out/local" "$out/hist.csv" > "$out/local.csv" 2>"$out/local.log"
rm "$out/local"
python3 src/certify.py "$out"
python3 checks/split_audit.py "$out" > "$out/split_audit.log"
python3 checks/verify_triples.py > "$out/triples.json"
python3 checks/verify_four.py > "$out/four.json"
python3 checks/five_fast2.py > "$out/five.json"
python3 checks/crossing.py "$out/crossing_checks"
python3 checks/pilot.py "$out/out"
python3 checks/higher.py "$out/higher_checks"
g++ -O3 -std=c++17 checks/verify_five.cpp -o "$out/five"
"$out/five" > "$out/five.tsv"
rm "$out/five"
python3 checks/contrast.py "$out" > "$out/contrast.json"
diff -qr results "$out"
echo "Verified all reference files."

