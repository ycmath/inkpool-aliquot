#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 -B - <<'PY'
from pathlib import Path
import hashlib
for row in Path('SHA256SUMS').read_text().splitlines():
    digest, name = row.split('  ', 1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)
print("PASS manifest")
PY
out=$(mktemp -d "${TMPDIR:-/tmp}/timing.XXXXXXXX")
printf 'Output directory %s\n' "$out"
python3 -B check_phase.py > "$out/phase.out"
python3 -B check_multiphase.py > "$out/multi.out"
cmp "$out/phase.out" checks/phase.out
cmp "$out/multi.out" checks/multi.out
printf 'PASS both byte comparisons\n'
