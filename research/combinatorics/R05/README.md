# Balanced cuts · research note 05

Start with Balanced_Cuts_R5.pdf and the Korean overview. The main proof bounds counts on fixed profiles. The self-contained companion in oneblock treats a lower bound on the total count under a different hypothesis. Both papers are author-review drafts. All inputs in this archive are local. The previous archive is not needed.

## Reproduce

Run from the extracted directory on Linux with Python 3.12, NumPy, Bash, a compiler supporting C++17 and signed 128-bit integers, and the usual GNU utilities. Keep assertions enabled. The script creates a new directory and refuses to reuse an existing one.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh replay
~~~

All nine output files were regenerated and compared byte for byte. See run/verification.txt. The verifier has no solver dependency. The main local checks use integer arithmetic and Python fractions. The main paper has its TeX source at the top level, and the companion has its source beside its PDF. With Tectonic and its TeX bundle, either may be rebuilt into a fresh directory.

~~~sh
mkdir typeset
tectonic --outdir typeset Balanced_Cuts_R5.tex
tectonic --outdir typeset oneblock/Balanced_Cuts_R5_Triple.tex
~~~

## Reading the certificates

1. The file src/orbits.cpp constructs balanced sign rows up to row sign and permutations of colors. Each row is encoded by its negative-color mask, represented by the lesser of a mask and its complement. The row indices use increasing mask order starting at zero. An orbit representative is encoded in base 100 with the known length k. To minimize the row multiset one need only test permutations sending one occupied row to index zero. Extending every smaller orbit with every row covers all larger ones. The absolute moment times n factorial is a permanent with n minus k rows of ones. Each subset contributes a product of signed row sums by inclusion–exclusion. For n at most eight, absolute sums are at most 2^8 times 8^8 in signed 64-bit arithmetic.
2. In run/envelopes.csv, shape lists row multiplicities in decreasing order. Drop denotes the original multiplicity of the type from which one occurrence is removed. The high and low columns are the two scaled absolute moments at a maximizer of their sum. For k equal to one, the lower moment is omitted. The last column independently maximizes the upper moment. The Python checker counts orbits again by averaging fixed multisets over the cycle types of color permutations. Each orbit of length b on row types contributes the series 1/(1-x^b) to this count. It also checks every reported maximizing witness by a direct injection recursion.
3. In run/certificates.json the keys are full multiplicity lists. Slots are ordered by grouping equal row types. Open denotes q. A routing key is a list of disjoint two-bit masks in decimal, with slot zero at the low bit. The associated fraction is its unconditional probability. The unspent mass pins all slots. The script src/check.py checks positivity, total mass, all even capacities and all adjacent constraints using exact fractions. The table remains valid if unused slots are pinned to zero after padding.
4. For n of 10, 12 or 14 and at most five slots, src/five.cpp enumerates four-column sign counts and uses the largest possible linear functional on a balanced fifth column. For a nonempty index set J let f[J] be the sum of the product of its rows. The integer numerators for the fourth and fifth orders are the sums over pair partitions of f[ij]f[kl] minus 6f[1234], and 24f[12345] minus twice the sum over pairs of f[ij]f[complement]. Common scaling multiplies the first numerator by n minus four. These small polynomials stay well inside signed 32-bit arithmetic.
5. The 16-color character case uses src/spectrum.cpp. Enumerate masks on the fifteen nonzero vectors and retain those with sum zero. The permanent check uses signed 128-bit integers. The absolute intermediate bound is 2^16 times 16^16. Final outputs are at most 16 factorial. The script src/check16.py checks each nonempty size class witness by direct injection, all line incidences and the covering inequalities.
6. The obstruction folder gives the minimal counterexample within the two four-block setting and its extension. The four folder records a separate linear proof for sizes 2 and 4, its equality case and direct small-graph checks. These help illustrate a general proof that does not require linearity.
7. The oneblock folder includes the companion proof, the integer Walsh verification and a separate count for 90 colors and 43 labels. The decimals are only for display. The proof and numerical examples have different roles.

## Exploratory search

The optional command below uses SciPy to find feasible local weights. Its output coincided with the included weights in the recorded environment. Different solver versions can return other feasible choices. Only the exact checker certifies the final inequalities.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 search/construct.py > candidate.json
cmp candidate.json run/certificates.json
~~~

The search minimizes total probability, sharing one variable among partial matchings with the same multiset of endpoint types, and grouping by matching size when all types are distinct. Exact feasibility is checked after rational reconstruction. No optimality is needed or claimed. The failure register is run/limits.csv and the execution settings are in run_config.json. The archive makes no claim of machine-checked formalization, unrestricted triple retention or security implications.
