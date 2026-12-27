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
out=$(mktemp -d "${TMPDIR:-/tmp}/observation.XXXXXXXX")
printf 'Output directory %s\n' "$out"
python3 -B verify.py > "$out/verify.out"
cmp "$out/verify.out" checks/verify.out
printf 'PASS verification and byte comparison\n'
