#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 -B - <<'PY'
from pathlib import Path
import hashlib
for folder in (Path('../R28A'),Path('.')):
   for row in (folder/'SHA256SUMS').read_text().splitlines():
       digest, name = row.split('  ', 1)
       if hashlib.sha256((folder/name).read_bytes()).hexdigest() != digest:
           raise ValueError(name)
print("PASS manifest")
PY
out=$(mktemp -d "${TMPDIR:-/tmp}/R28B.XXXXXXXX")
printf 'Output directory %s\n' "$out"
for name in loops height overwrite; do
  python3 -B "$name.py" > "$out/$name.out"
  cmp "$out/$name.out" "checks/$name.out"
  printf 'PASS %s\n' "$name"
done
