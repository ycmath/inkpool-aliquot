#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export PYTHONPATH="$PWD/../R29D:$PWD/../R29B:$PWD/../R28A"
python3 -B - <<'PY'
from pathlib import Path
import hashlib
for row in Path('SHA256SUMS').read_text().splitlines():
    digest, name = row.split('  ', 1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)
for name,sha in {
    'model.py':'2d1755efd10ecf20e28467650d1162a540f3ed41b9239c636705117520185338',
    'paths.py':'15d98db3fc217ed0b6e7bc2cad0cd435fa9752cae2818b4a26b6730ffba9f162',
    'point.py':'5158033e58889c0b95d113eb856868164d9537993bc70fffc987c2b03662c05e'
}.items():
    assert hashlib.sha256((Path('../R28A')/name).read_bytes()).hexdigest()==sha
assert hashlib.sha256(Path('../R29B/atlas.py').read_bytes()).hexdigest() == (
    '6257c50ca6a58a55ea12107ca50efe8ed32ba36f7372a5d836efc52391b83938')
assert hashlib.sha256(Path('../R29D/partitions.py').read_bytes()).hexdigest() == (
    '58acef90957a0c26fb4c8fd52122a3762c5db083d9f1e83e1e79c12333220fe0')
print("PASS manifest")
PY
out=$(mktemp -d "${TMPDIR:-/tmp}/R30A.XXXXXXXX")
printf 'Output directory %s\n' "$out"
for name in inverse erasure separated; do
  python3 -B "$name.py" > "$out/$name.out"
  cmp "$out/$name.out" "checks/$name.out"
  printf 'PASS %s\n' "$name"
done
