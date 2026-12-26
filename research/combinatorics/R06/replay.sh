#!/usr/bin/env bash
# Use a new directory. Tracked inputs and frozen outputs are never overwritten.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [ "$#" = 0 ]; then
  out=$(mktemp -d)
else
  mkdir "$1"
  out=$(cd "$1" && pwd)
fi
printf 'Fresh results in %s\n' "$out"
if test -f SHA256SUMS; then sha256sum -c SHA256SUMS > "$out/integrity.log"; fi
runpy(){
  (cd "$1" && python3 "$2.py" > "$out/$3" && cmp "$out/$3" "$4")
  printf 'Matched %s/%s\n' "$1" "$4"
}
runpy margins verify margins.json results.json
runpy margins curvature curvature.json curvature.json
runpy margins descent descent.json descent.json
runpy characters moments moments.json moments.json
runpy characters binary binary.json binary.json
runpy graph reconstruction reconstruction.json reconstruction.json
runpy graph rank_loss rank_loss.json rank_loss.json
runpy analytic analytical_check analytical_check.json analytical_check.json
runpy core audit audit.json audit.json
runpy core top_audit top_checks.json top_checks.json
g++ -std=c++17 -O3 analytic/small/src/orbits.cpp -o "$out/orbits"
"$out/orbits" > "$out/envelopes.csv" 2>"$out/orbits.log"
cmp "$out/envelopes.csv" analytic/small/run/envelopes.csv
runpy analytic/small src/check certified.json run/certified.json
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all analytic/six.cpp -o "$out/six"
"$out/six" > "$out/six.csv"
cmp "$out/six.csv" analytic/six.csv
printf 'Matched six.csv\n'
for b in 2 3 4; do
  g++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -DPOSITIVES="$b" core/check_core.cpp -o "$out/check$b"
  "$out/check$b" > "$out/core$b.csv"
  cmp "$out/core$b.csv" "core/core$b.csv"
  printf 'Matched core%s.csv\n' "$b"
done
echo 'ALL OUTPUTS MATCHED'
