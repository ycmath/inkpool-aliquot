# Matching counts across balanced cuts

The English papers give the proofs, including a separate full-occupancy note in R10. The Korean memos record the scope and negative results.

These are mathematical working papers. Numerical discovery is separate from the exact checks. The notes do not extend the protocol assumptions or the verified Lean results.

| Round | Result and scope |
| --- | --- |
| [R6](R06/) | When all proper margins agree, a difference of squared signed injection sums determines the difference in matching counts. |
| [R7](R07/) | The same minimal 16-cell trade preserving triple margins can increase or decrease the matching count in both directions, depending on the background. |
| [R8](R08/) | The full triple correction holds for four cuts, for at most three exceptions to one repeated cut, and under the two stated sparsity inequalities. |
| [R9](R09/) | The asymptotic lower bound covers every density for sufficiently large $m$. The argument gives no explicit threshold. |
| [R10](R10/) | The supplement covers full occupancy $s=m\ge4$ at every size. The main text explains how fifth-order moments distinguish configurations after four-row optimization. |

## Reproduction

Run `bash replay.sh` inside one round at a time in a fresh copy. Use the round README for dependencies, optional switches and coverage. Compare the shipped files with `sha256sum -c SHA256SUMS` from that same directory. Keep assertions enabled. The original draft dates and parent archive digests refer to the discovery history. The per-directory manifests describe the files in this export.

A successful replay checks the encoded calculations. It does not check every step of the written proof.
