# Counting matchings across balanced cuts at every density

R9 · 24 December 2026 · Author review draft

The manuscript contains an analytic argument for the density profile and its equality criterion. Read the first three pages for the normalization, page 25 for the profile, and pages 26–31 for its minimization. Sections 10–19 treat the limit of full occupancy. The proof uses subsequences and provides no numerical onset of positivity.

## Files

- Balanced_Cuts_R9.pdf and Balanced_Cuts_R9.tex contain the English draft and its complete typesetting source. The graph is embedded in TeX and uses the tabulated profile values.
- Balanced_Cuts_R9_KO.md gives the Korean reading guide and decision memo.
- checks/ contains exact examples and independent checks of the new identities.
- extra/dense/ gives a separate version of the bounded-slack proof and a direct count on small lists.
- extra/spectrum/ treats a stronger operator question on individual sign matrices. Its finite certificates are used only there.
- extra/switch/ treats repeated cuts and two free rows at all feasible sizes. Its all-size corollary uses the four-row result included in extra/four/ from R8.
- failures.csv records obstructions, how they changed the argument and what is still open.
- run_config.json lists every command, recorded output and seed. REPLAY.txt records the clean run. SHA256SUMS covers the package except itself.

## Reproduction

Use a fresh extraction and Python 3.10 or newer with assertions enabled. The checks use only the standard library. Run from the extracted root.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh
~~~

The script prints a new temporary output directory. It compares every generated calculation with the included files. In dense_run.json it ignores only the interpreter version field. The numerical examples and the profile data are exploratory checks of the main argument. They cannot certify an infinite regime. The optional spectral and four-row supplements distinguish finite proof certificates from examples.

To typeset in a separate directory with Tectonic and the usual LaTeX packages, use the following commands.

~~~sh
out=$(mktemp -d)
tectonic --outdir "$out" Balanced_Cuts_R9.tex
~~~

The PDF may contain build metadata. Its binary hash is supplied for the distributed copy only. No Lean build, external submission or repository modification was performed.

## Provenance

The normalization, several sampling identities and definitions in Sections 01–05 and 07–08 carry forward the R8 working draft. The present argument no longer needs a finite spectral cutoff or a four-row certificate for the asymptotic theorem. The prior archive has SHA-256 3e272219d733c0c976a14fd57b090a2de54756059506d115de5ca934f24713a1. The earlier independent paper remains separate. No claim about security assumptions or priority is made.
