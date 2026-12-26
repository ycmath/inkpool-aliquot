#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-replay}
mkdir "$out"
build() { g++ -std=c++17 -O3 -ftrapv "$@"; }
build src/cones.cpp -o "$out/cones"
"$out/cones" 18 22 100 4 > "$out/cones.csv"
cmp run/cones.csv "$out/cones.csv"
echo 'Unbounded cones verified'
status=0
"$out/cones" 19 22 100 4 > "$out/limit19.csv" 2> "$out/limit19.txt" || status=$?
test "$status" = 1
cmp run/limit19.csv "$out/limit19.csv"
cmp run/limit19.txt "$out/limit19.txt"
build potential/verify_potential.cpp -o "$out/bounded"
"$out/bounded" > "$out/potential.tsv"
cmp potential/potential.tsv "$out/potential.tsv"
build -DTEST_LIMIT potential/verify_potential.cpp -o "$out/boundary"
status=0
"$out/boundary" > "$out/limit22.tsv" 2> "$out/limit22.txt" || status=$?
test "$status" = 1
cmp run/limit22.tsv "$out/limit22.tsv"
cmp run/limit22.txt "$out/limit22.txt"
echo 'Bounded profiles and both local failures verified'
build src/blocks.cpp -o "$out/blocks"
"$out/blocks" "$out/diffs.csv" > "$out/blocks.csv"
cmp run/blocks.csv "$out/blocks.csv"
python3 -c 'import gzip,sys; sys.stdout.buffer.write(gzip.open("run/diffs.csv.gz").read())' | cmp - "$out/diffs.csv"
build profile/anchor.cpp -o "$out/anchor"
"$out/anchor" > "$out/anchor.csv"
cmp profile/anchor.csv "$out/anchor.csv"
echo 'Block and anchor differences verified'
python3 analytic/verify_analytic.py > "$out/analytic.json"
cmp analytic/analytic.json "$out/analytic.json"
python3 profile/slot_identity.py > "$out/slots.txt"
cmp run/slots.txt "$out/slots.txt"
build profile/sweep.cpp -o "$out/sweep"
"$out/sweep" 16 > "$out/sweep16.csv"
cmp profile/sweep16.csv "$out/sweep16.csv"
if [[ ${FULL:-0} == 1 ]]; then
  "$out/sweep" 34 > "$out/sweep34.csv"
  cmp profile/sweep34.csv "$out/sweep34.csv"
fi
python3 src/linear.py > "$out/linear.json"
cmp run/linear.json "$out/linear.json"
python3 src/examples.py > "$out/examples.json"
cmp run/examples.json "$out/examples.json"
python3 src/obstruction.py > "$out/obstruction.json"
cmp run/obstruction.json "$out/obstruction.json"
echo 'All selected reference outputs matched.'
