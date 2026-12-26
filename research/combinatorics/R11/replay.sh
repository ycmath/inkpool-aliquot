#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -e SHA256SUMS ]]; then
  if command -v sha256sum >/dev/null; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
fi
newdir="$(mktemp -d "$PWD/replay.XXXXXX")"
printf '%s\n' "$newdir"
python3 verify.py "$newdir" >"$newdir/report.txt"
python3 words.py "$newdir"
for f in checks/*; do diff -u "$f" "$newdir/$(basename "$f")"; done
python3 extra/check.py >"$newdir/rank.out"
diff -u extra/check.out "$newdir/rank.out"
printf '%s\n' 'Exact replay passed.'
