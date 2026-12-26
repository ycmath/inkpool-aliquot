# Balanced cuts · R6

Start with Balanced_Cuts_R6.pdf for the mathematical argument and Balanced_Cuts_R6_KO.md for its interpretation, scope and open problem. Both papers are working drafts for author review. Their LaTeX sources are included.

## Map

| Question | Proof | Evidence |
|---|---|---|
| What information is lost by deleting a row? | Main paper pp. 1–5 | margins/verify.py |
| How do the two highest orders interact? | Main paper pp. 6–7 | margins/curvature.py |
| Which tables can be excluded at a minimum? | Main paper pp. 8–9 | margins/descent.py and faces.py |
| How many edges must be observed for fixed binary blocks? | characters/Balanced_Cuts_R6_Profiles.pdf | characters/moments.py and binary.py |
| Can equal small subprofile counts hide a large ratio? | graph/RECONSTRUCTION.md | graph/reconstruction.py |
| How do joint parity constraints affect the rank? | graph/RANK_LOSS.md | graph/rank_loss.py |
| Can the R5 profile comparison handle more slots? | analytic/PROFILE.md, LOCAL_FINAL.md, SIX.md | analytic/six.cpp, analytical_check.py, small/ |
| Does the triple correction hold with at most eight variable colors? | core/CORE.md | core/check_core.cpp and audit.py |
| Is there an analytic explanation for the highest support orders? | core/TOP.md | core/top_audit.py |

The graph notes use a relative sign bit before incorporating the crossing requirement. Their bit equals the companion PDF offset plus one in the binary field. In the core notes H is the corrected pair expression, denoted by B in the Korean guide. In the main paper H is the signed sum over single choices. Local symbols are defined afresh in each proof.

## Replay

Use a new extraction and run both commands in its root. They use the Python standard library, a C++17 compiler with signed 128-bit support, the indicated GCC sanitizers and ordinary GNU command-line utilities. No network access, training, numerical optimization or random sampling is needed.

~~~sh
bash replay.sh
bash check_faces.sh
~~~

The first command checks SHA256SUMS, then recompiles the exact enumerations, regenerates the JSON and CSV files in a new directory and compares their bytes. The second checks the added face identity in a second fresh directory. Output directories are printed. Run configuration, output filenames and parent provenance are in run_config.json. Check failures and scope boundaries in FAILURES.csv. REPLAY.txt records the final checks.

For typesetting, copy each TeX file to a fresh directory and run Tectonic there. The PDFs were inspected separately. Typesetting can require cached fonts or a first download, and creation timestamps can change. The computation does not depend on the PDF toolchain.

## Status

The mathematical claims are scoped to the models defined in the corresponding proofs. The eight-color result and the six-slot extension include finite exhaustive certificates. The main paper has analytic proofs, with enumerations as additional checks. The conditional rank examples include some abstract binary systems explicitly described in the graph notes. There is no formal proof assistant run or claim of originality relative to the entire literature.

The small block certificate subset is copied from R5 without changing its contents. The original materials are preserved.
