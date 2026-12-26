#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
echo "Fresh output directory $work"
cp "$base"/{basis.py,terms.py,check.py,verify.cpp} "$work/"
cd "$work"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
python3 basis.py > basis.txt
python3 terms.py > degree.txt
python3 check.py > check.json
g++ -std=c++17 -O3 verify.cpp -o verify
./verify > certificate.txt
for f in basis.txt atoms.txt degree.txt terms.txt check.json certificate.txt; do
    cmp "$f" "$base/$f"
done
cat certificate.txt
echo 'All five-row files agree.'
