# R25A · Recovering units from anonymous response tables

[Eight-page Korean paper](Balanced_Cuts_R25A_KO.pdf) · [Source](Balanced_Cuts_R25A_KO.tex) · [Named endpoints and sharp order bounds](LATENT_KO.md) · [Decision](DECISION_KO.md) · [Failure log](FAILURES_KO.csv)

## Results

- In a full finite product with complete tuple tests, merge coordinates that always occur together. The remaining coordinate partitions are identifiable from the incidence table precisely when the minimal-loss graph is connected. A projection from one reference row recovers the values. Strictly nested scopes permit context-dependent relabelling.
- Multiplicative inversion gives a local obstruction. A factor of 3/4 rules out an independent cylinder model for the permutation component of representative 0. The triangular prism shows why integer local counts do not certify the full structure.
- With access to the reduced coordinates, a designer needs ceil(log2 h) new scopes to remove nesting, where h counts vertices on a longest inclusion chain. Minimizing the number of one-hot output columns is a different problem.
- No endpoint names enter the anonymous recovery. Representative 27 yields four binary factors on a square. With names restored, transposition symmetry recovers classes of arbitrary sizes. Representatives 11 and 13 require synchronized changes.
- The supplement proves sharp bounds and equality classifications for the sum of transformation and local test orders in affine and unrestricted binary families. Those transformations act on reply tables.

## Reproduction

Run `sh replay.sh` in this directory with Python 3.10+ and a POSIX shell. It verifies the manifest, creates a new directory and compares three outputs byte for byte. [Configuration](run_config.json) records the tested scopes.

`cases.json` stores only nonconstant questions and the set of possible response rows in each of the 28 representatives. To rebuild it from [R24C](https://github.com/ycmath/inkpool-aliquot/tree/5f12a5060140230da449a0a4cfb7f07d5dc7f96f/research/combinatorics/R24C), set PYTHONPATH to that directory, or to the source24 folder of R25B, and run `python3 -B extract.py` into a new file. Compare it with cases.json. The extractor reads the prior modules unchanged. Neither check requires a GPU or network access.

The inverse problem uses the whole family of possible responses. The proofs assume specified classes of devices. The data are a finite combinatorics exercise. No claim of formal verification, priority or security is made.
