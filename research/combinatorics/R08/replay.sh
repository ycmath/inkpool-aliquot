#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if test "$#" = 0; then
    out=$(mktemp -d)
else
    mkdir "$1"
    out=$(cd "$1" && pwd)
fi
printf 'Fresh results in %s\n' "$out"
if test -f SHA256SUMS; then sha256sum -c SHA256SUMS > "$out/integrity.log"; fi
compare_output() {
    (cd "$1"; python3 "$2.py" > "$out/$2.json"; cmp "$2.json" "$out/$2.json")
    printf 'MATCH %s/%s.json\n' "$1" "$2"
}
for job in four pair_lift; do compare_output extra/four "$job"; done
for job in spectral bounds crosscheck example; do compare_output checks "$job"; done
for job in multiplicity mixed; do compare_output extra/multiplicity "$job"; done
compare_output extra/joint joint
printf 'ALL 9 OUTPUTS MATCHED\n'
