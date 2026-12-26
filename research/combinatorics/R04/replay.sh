#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
out=${1:-replay}
mkdir "$out"
out=$(cd "$out" && pwd)
jobs=${JOBS:-3}
case "$jobs" in ''|*[!0-9]*|0) echo "JOBS must be a positive integer" >&2; exit 2;; esac
build(){ g++ -std=c++17 -O3 "$@"; }
match_py(){ python3 "$1" > "$out/$3"; cmp "$out/$3" "$2"; }
match_py src/cycle_four.py run/cycle_four.csv cycle_four.csv
match_py src/check_theorem.py run/check_theorem.json check_theorem.json
match_py src/transfer.py run/transfer.json transfer.json
match_py src/switch.py run/switch.json switch.json
match_py src/r3_baseline.py run/r3_baseline.json r3_baseline.json
match_py residual/obstructions.py residual/obstructions.json obstructions.json
match_py extensions/verify_star.py extensions/star_checks.json star_checks.json
match_py prior/verify_analytic.py prior/analytic.json analytic.json
echo 'Python checks and exact examples matched.'
if [[ ${QUICK:-0} == 1 ]]; then exit 0; fi
build src/cones28.cpp -o "$out/cones"
seq 3 28 | xargs -P "$jobs" -n 1 bash -c 'set -e; "$1/cones" "$2" >"$1/k$2.csv"' worker "$out"
( head -n 1 "$out/k28.csv"; for k in $(seq 28 -1 3); do tail -n +2 "$out/k$k.csv"; done ) > "$out/cones28.csv"
cmp "$out/cones28.csv" run/cones28.csv
echo 'Infinite color range verified.'
build residual/recover.cpp -o "$out/recover"
"$out/recover" 38 <residual/correction38.tsv >"$out/recover38.tsv"
cmp "$out/recover38.tsv" residual/recover38.tsv
echo 'Bounded pairs, triples and recovery layer verified.'
build prior/blocks.cpp -o "$out/blocks"
"$out/blocks" "$out/diffs.csv" >"$out/blocks.csv"
python3 -c 'import gzip,sys; sys.stdout.buffer.write(gzip.open("prior/diffs.csv.gz").read())' | cmp - "$out/diffs.csv"
cmp "$out/blocks.csv" prior/blocks.csv
echo 'Small-order certificates verified.'
if [[ ${FULL:-0} == 1 ]]; then
  build residual/build.cpp -o "$out/build"
  build residual/verify.cpp -o "$out/verify"
  build residual/A22.cpp -o "$out/check22"
  "$out/check22" >"$out/A22.tsv"
  cmp "$out/A22.tsv" residual/A22.tsv
  for b in 37 38; do
    "$out/build" "$b" >"$out/correction$b.tsv" 2>"$out/build$b.tsv"
    cmp "$out/correction$b.tsv" "residual/correction$b.tsv"
    cmp "$out/build$b.tsv" "residual/build$b.tsv"
  done
  "$out/verify" 37 <residual/correction37.tsv >"$out/verify37.tsv"
  cmp "$out/verify37.tsv" residual/verify37.tsv
  echo 'Independent construction and intermediate horizons matched.'
fi
echo 'All selected checks passed.'
