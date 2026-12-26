#!/usr/bin/env bash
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
run_check(){
    (cd "$1"; python3 "$2.py" > "$out/$3"; cmp "$3" "$out/$3")
    printf 'MATCH %s/%s\n' "$1" "$3"
}
for x in threshold distinct same_size anchors scaling roots; do
    run_check exact "$x" "$x.json"
done
run_check extra/gap gap gap.json
run_check extra/gap enumerate_trades trades.jsonl
run_check extra/parallel parallel parallel.json
run_check extra/parallel inertia inertia.json
run_check extra/repeat repeated repeated.json
run_check extra/repeat sparse_copies sparse_copies.json
echo 'ALL 12 OUTPUTS MATCHED'
