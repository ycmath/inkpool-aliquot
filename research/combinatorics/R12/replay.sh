#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ -f SHA256SUMS ]]; then
 if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS
 else shasum -a 256 -c SHA256SUMS; fi
fi
dest="$(mktemp -d "$PWD/replay.XXXXXX")"
echo "$dest"
python3 repair.py >"$dest/demo.txt"
python3 certify.py "$dest"
python3 feedback/recover.py >"$dest/recover.txt"
python3 feedback/active.py >"$dest/active.json"
python3 feedback/anon.py >"$dest/anon.json"
python3 order/order.py >"$dest/found.csv"
python3 order/shield.py >"$dest/shield.csv"
python3 bound/weak6.py >"$dest/weak6.out"
for f in feedback/active.json feedback/anon.json order/found.csv order/shield.csv bound/weak6.out; do
 diff -u "$f" "$dest/$(basename "$f")"
done
python3 exhaust.py "$dest" >"$dest/worlds.txt"
for f in checks/*; do diff -u "$f" "$dest/$(basename "$f")"; done
cat "$dest/demo.txt" "$dest/weak6.out" "$dest/recover.txt" "$dest/worlds.txt"
echo "Replay passed."

