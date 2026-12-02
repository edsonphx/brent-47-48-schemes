# Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point

This paper studies the ordered Brent schemes for 4×4 matrix multiplication.

| Marked scheme | Field | Local dimension | Tangent dimension |
| --- | --- | ---: | ---: |
| Five 47-term orbits | F₂ | 139 | 139 |
| DPS48 | Q | 151 | 151 |
| DPS48 special fiber | F₃ | 151 | 151 |

The manuscript gives the binary lifting obstruction (including ramified lifts), the rational DPS48 all-orders argument, and the integral local-coordinate corollary. The characteristic-zero result is computer-assisted; the large coefficient tables and exact arithmetic checks accompany the proof. The full formalization and external review are not complete.

## Paper

[Standalone LaTeX manuscript](paper.tex) — all proofs and mathematical appendices in one file. Build with:

```sh
make paper
```

The [Actions workflow](https://github.com/edsonphx/brent-47-48-schemes/actions/workflows/verify.yml) builds a fresh manuscript and publishes the `manuscript` artifact containing `paper.pdf`, `paper.pdf.sha256`, and `source-commit.txt`. Download the artifact from the run for the revision you want. Check the PDF with `sha256sum -c paper.pdf.sha256`. The protected `main` branch is never modified by the build. To refresh the tracked `paper.pdf`, submit it and the updated `paper.pdf` entry in `SHA256SUMS.txt` through a pull request; the required Lean kernel check remains enforced.

## Verification

The required `kernel` job always runs on pull requests to `main`. Only changes limited to `README.md`, `paper.tex`, `paper.pdf` and their matching SHA-256 entries use the document-only path: the production naming and checkout integrity checks still run, and the manuscript is rebuilt. This path does not claim a new Lean compilation or mathematical certificate replay; it relies on unchanged proof inputs in the production baseline. Any Lean, dependency, CI, verification-script, non-document manifest, or unfamiliar change (including manual dispatch) requires full verification. An unavailable or ambiguous Git baseline also selects full verification. Both workflows record the classification and exact revisions.

```sh
python3 -m pip install numpy sympy
bash verify.sh
```

This runs the offline checkout checks, compares the recorded results and verifies the unit Jacobian minor at the DPS48 reduction modulo three. The full characteristic-zero replay requires the 12 external certificate archives pinned in [ARCHIVES.sha256](verification/certificates/dps48/ARCHIVES.sha256). With those archives available, run

```sh
bash verification/certificates/dps48/verify_full_chain.sh ARCHIVE_DIR OUTPUT_DIR 3
```

Use a fresh output directory for a fresh replay. Python 3.11+, C++17, GMP and OpenMP are required for the full chain. The checkout includes the [receipt and logs](verification/certificates/dps48/audit-receipts.zip) for all 20 recorded stages. The 12 input archives are required to rerun those stages. The paper describes the scope of the independent marked calculation.

| Path | Contents |
| --- | --- |
| [paper.tex](paper.tex) | Complete manuscript |
| [verification/](verification/) | Coefficients, exact checkers, and recorded outputs |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Checkout integrity manifest |

Earlier research notes are preserved in the [pre-cleanup archive branch](https://github.com/edsonphx/brent-47-48-schemes/tree/archive/pre-publication-cleanup). They are not additional papers.

## Citation

Edson Soares de Souza. *Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point*. 2026. Cite this Git revision and the [earlier Zenodo record](https://doi.org/10.5281/zenodo.24458306). Companion paper: [Strassen square](https://github.com/edsonphx/brent-strassen-square).
