# Six-coordinate extensions and optimal paths

Start with R17 for the static optimum. R18 is retained as a historical example of a false rowwise estimate. Its header carries a warning. Read the corrected argument in R20/Balanced_Cuts_R19, including the counterexample on page 20. R20 retains the exact directory layout and hashes of its original replay package.

These are mathematical working papers. Numerical discovery is separate from the exact checks. The notes do not extend the protocol assumptions or the verified Lean results.

| Round | Result and scope |
| --- | --- |
| [R16](R16/) | With $\gamma$ free the maximum score is 77. Its interval $[76,76.6]$ at $\gamma=0$ is superseded by R17. |
| [R17](R17/) | At $\gamma=0$ the score is at most $76-3\Delta/2$, with 76 attainable. Relaxing pair optimality can nevertheless increase $H$. |
| [R18](R18/) | **Historical draft.** The endpoint constructions distinguish final loss from path cost. The rowwise estimate on p. 16 fails. Use R19 for the corrected argument. |
| [R19](R20/Balanced_Cuts_R19/) | The minimum final loss for $H>4$ is $1/4$. The minimum peak loss along a continuous path from pair optimality is $3/8$. Page 20 gives the R18 counterexample. |
| [R20](R20/) | Under that peak budget, starting at $H=4$ with zero loss and ending above 4, the optimal minimum along a path is $(387-270\sqrt{2})/784$. The ratio $128/137$ is sharp for switching at a fixed folded allocation. |

## Reproduction

Run `bash replay.sh` inside one round at a time in a fresh copy. Use the round README for dependencies, optional switches and coverage. Compare the shipped files with `sha256sum -c SHA256SUMS` from that same directory. Keep assertions enabled. The original draft dates and parent archive digests refer to the discovery history. The per-directory manifests describe the files in this export.

A successful replay checks the encoded calculations. It does not check every step of the written proof.
