#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
out=$(mktemp -d "${TMPDIR:-/tmp}/BalancedR13.XXXXXXXX")
echo "Output $out"
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
python3 verify_projection.py > "$out/verified.txt"
diff -u checks/verified.txt "$out/verified.txt"
python3 observe.py > "$out/examples.txt"
diff -u checks/examples.txt "$out/examples.txt"
python3 split.py > "$out/split.txt"
diff -u checks/split.txt "$out/split.txt"
python3 synthesis.py > "$out/synthesis.txt"
diff -u checks/synthesis.txt "$out/synthesis.txt"
python3 census.py > "$out/census.jsonl" 2> "$out/census.log"
diff -u checks/census.jsonl "$out/census.jsonl"
python3 auxiliary/adaptive.py > "$out/adaptive.json"
diff -u auxiliary/adaptive.json "$out/adaptive.json"
python3 auxiliary/packing.py > "$out/packing.out"
diff -u auxiliary/packing.out "$out/packing.out"
( cd bound; python3 rows.py && python3 exact.py ) > "$out/bound.out"
diff -u bound/checks.out "$out/bound.out"
if [[ "${1:-}" = "--discover" ]]; then
    python3 discover.py "$out/census.jsonl" > "$out/new.jsonl"
    python3 verify_projection.py "$out/new.jsonl" > "$out/discovery.txt"
fi
cat "$out/verified.txt" "$out/examples.txt" "$out/bound.out"
echo 'PASS'
