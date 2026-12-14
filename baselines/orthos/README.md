# Pinned Orthos Heritage Baseline Ledgers (`baselines/orthos/`)

This directory contains pinned, read-only JSON benchmark and red-team ledgers from the `Orthos` Post-RSA & Non-ECC cryptographic heritage suite (`Orthos-KEM` and `Orthos-Sign`), vendored into this repository so all eight comparison matrix verifiers (`P1`–`P8`) run 100% self-contained from a clean checkout on Linux, macOS, and Windows without external sibling-directory dependencies.

## Provenance & Line-Ending Normalization Note

- Zero numerical values, keys, or strings were modified from the original upstream `Orthos` benchmark outputs; none of the five files contained host paths or session identifiers.
- Four files (`orthos_benchmarks.json`, `orthos_sign_benchmarks.json`, `redteam_benchmarks.json`, `orthos_sign_redteam.json`) were normalized from Windows `CRLF` (`\r\n`) to canonical `LF` (`\n`) to match `.gitattributes` (`* text=auto eol=lf`); `track3_rust_ct_benchmarks.json` was already `LF`.
- Canonical `LF` SHA-256 digests are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt):
  - `orthos_benchmarks.json` (`7,808 B`): `c21f22f188abf47c80122a58cea16ee5c00ef37c009351c9aa1eec59666d6f98`
  - `orthos_sign_benchmarks.json` (`5,041 B`): `957fa33bb9bfe3d9128e19553ca0dacb040d3780f163f90e9a6ed25cdd10568d`
  - `track3_rust_ct_benchmarks.json` (`4,673 B`): `64d1471c9640c4dca29799fe8e2aa44c47757411330581dc444f2ef86af2e62c`
  - `redteam_benchmarks.json` (`12,011 B`): `8522d2140fcb4bb045d72dd19066797541b6b97145241297ca13d11c2f6f7792`
  - `orthos_sign_redteam.json` (`3,756 B`): `29aa39ea151adf586a6c6cabd53836e50b4d3aa04f562da1431892cd0402c72b`
