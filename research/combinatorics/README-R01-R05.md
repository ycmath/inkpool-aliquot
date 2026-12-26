# Colored covers and the first balanced cuts

R01 and R02 treat caps on colored trees. R03 through R05 switch to matchings across cuts. The large orbit table in R03 and R04 is gzip-compressed and the replay scripts compare its decompressed bytes.

These are mathematical working papers. Numerical discovery is separate from the exact checks. The notes do not extend the protocol assumptions or the verified Lean results.

| Round | Result and scope |
| --- | --- |
| [R1](R01/) | Equal mean costs can conceal reversals at different caps. For eight colors at height 20, interaction orders 2, 3 and 4 first appear at caps 105, 90 and 75 as the cap decreases. |
| [R2](R02/) | Among minimum-mean eight-color layouts at height 20, cap 35 is the sole exception to aligned optimality through cap 100. |
| [R3](R03/) | Pairwise disagreements bound the matching loss for four cuts. The sparse range $m\ge256s$ also retains a positive fraction of the triple correction. |
| [R4](R04/) | For a common pairing, successful permutation cycles account for the full triple correction at every size. |
| [R5](R05/) | Counting after fixing block choices gives a profile bound even when a finer orientation-by-orientation bound fails. The supplement treats four exceptional colors. |

## Reproduction

Run `bash replay.sh` inside one round at a time in a fresh copy. Use the round README for dependencies, optional switches and coverage. Compare the shipped files with `sha256sum -c SHA256SUMS` from that same directory. Keep assertions enabled. The original draft dates and parent archive digests refer to the discovery history. The per-directory manifests describe the files in this export.

A successful replay checks the encoded calculations. It does not check every step of the written proof.
