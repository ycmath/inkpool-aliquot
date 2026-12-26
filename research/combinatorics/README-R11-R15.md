# Four-wise uniform distributions and five-coordinate extensions

The Korean papers include the analytic steps. The projection certificate in R13 is losslessly compressed with xz. The default verifier reads it using Python lzma. Discovery is optional.

These are mathematical working papers. Numerical discovery is separate from the exact checks. The notes do not extend the protocol assumptions or the verified Lean results.

| Round | Result and scope |
| --- | --- |
| [R11](R11/) | With the replacement table fixed, two five-coordinate product constraints have different repair costs at overlaps 0, 1 and 2. |
| [R12](R12/) | Binary comparisons recover the span of the tested product rules under the stated access assumptions. Joint and sequential repair can have different mass costs. |
| [R13](R13/) | For two independent four-rule assignments, near saturation of eight specified means bounds the ten-sign score by 4. The choice of assignments matters. |
| [R14](R14/) | For equal-weight sample size $N<192$ counting repetitions, the nine- and ten-sign maxima are $9/4$ and 4. The size restriction matters. |
| [R15](R15/) | On a specified 128-row, 15-sign base, optimal five-sign extensions correspond to 705 perfect matchings with block assignments. |

## Reproduction

Run `bash replay.sh` inside one round at a time in a fresh copy. Use the round README for dependencies, optional switches and coverage. Compare the shipped files with `sha256sum -c SHA256SUMS` from that same directory. Keep assertions enabled. The original draft dates and parent archive digests refer to the discovery history. The per-directory manifests describe the files in this export.

A successful replay checks the encoded calculations. It does not check every step of the written proof.
