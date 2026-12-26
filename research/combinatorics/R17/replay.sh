#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
dir=$(mktemp -d "$PWD/replay.XXXXXX")
echo "out=$dir"
python3 -V
for name in base local near triple_extremes four_points twist ten_circuit fano tilings
do
  python3 -B "$name.py" >"$dir/$name.out"
  cmp "checks/$name.out" "$dir/$name.out"
  echo "PASS $name"
done
for name in gates dimension distortion
do
  python3 -B "frame/$name.py" >"$dir/$name.out"
  cmp "frame/$name.out" "$dir/$name.out"
  echo "PASS frame/$name"
done
echo "PASS 12/12"
