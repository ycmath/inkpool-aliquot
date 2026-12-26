#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dst="$(mktemp -d "$PWD/replay.XXXXXX")"
echo "outputs $dst"
python3 base.py >"$dst/base.out"
python3 verify.py >"$dst/primary.out"
python3 saturated.py words.txt >"$dst/saturated.out"
python3 tilings.py >"$dst/tilings.out"
g++ -std=c++17 -O3 -Wall -Wextra transport.cpp -o "$dst/transport"
"$dst/transport" >"$dst/transport.out"
for test in base primary saturated tilings transport; do
  cmp "checks/$test.out" "$dst/$test.out"
  echo "$test OK"
done
