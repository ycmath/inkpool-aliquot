#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=${1:-replay}
mkdir "$root"
out=$(cd "$root" && pwd)
export PYTHONDONTWRITEBYTECODE=1
compile_and_run(){
    g++ -std=c++17 -O3 "src/$1.cpp" -o "$out/$1"
    "$out/$1" >"$out/$2" 2>"$out/$1.stderr"
    cmp "$out/$2" "run/$2"
    echo "$2 matched"
}
compare_py(){
    python3 "$1" > "$out/$3"
    cmp "$2" "$out/$3"
    echo "$3 matched"
}
compile_and_run orbits envelopes.csv
compare_py src/check.py run/certified.json certified.json
compile_and_run five five.csv
compile_and_run spectrum spectrum.csv
compare_py src/check16.py run/cert16.json cert16.json
compare_py obstruction/obstruction.py obstruction/obstruction.json obstruction.json
compare_py four/profile_check.py four/profile_check.json profile_check.json
compare_py oneblock/local.py oneblock/local.json local.json
compare_py oneblock/example.py oneblock/example.json example.json
echo 'All reference computations matched.'
