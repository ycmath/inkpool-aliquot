#!/usr/bin/env bash
set -euo pipefail
base="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
echo "Discovery output $tmp/packet"
cd "$tmp"
mkdir packet
cp "$base"/{opt.py,trib.py,joint.py} .
cp "$base"/../{repair.py,certify.py} packet/
python3 opt.py
python3 trib.py
python3 - <<'PY'
from opt import main
for n in [9,10]:
 for k in [5,7,9]:
  main(n,[(1<<k)-1])
PY
mkdir verify
python3 packet/certify.py verify
diff -u "$base"/../joint.jsonl packet/joint.jsonl
