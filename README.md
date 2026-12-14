# Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point

This paper studies the ordered Brent schemes for 4×4 matrix multiplication.

| Marked scheme | Field | Local dimension | Tangent dimension |
| --- | --- | ---: | ---: |
| AT47, KM47, C3, C4, C5 | F₂ | **139** | 139 |
| DPS48 | Q | **151** | 151 |
| DPS48 special fiber | F₃ | **151** | 151 |

The manuscript gives the binary lifting obstruction (including ramified lifts), the rational DPS48 all-orders argument, and the integral local-coordinate corollary. The characteristic-zero result is computer-assisted; the large coefficient tables and exact arithmetic checks accompany the proof. The full formalization and external review are not complete.

## Exact results at the five binary 47-term orbits

**The local Krull dimension and Zariski tangent dimension are both exactly 139 at AT47, KM47, C3, C4 and C5.** [Theorem 3.1 (`thm:rigid`)](paper.tex#L130-L164) proves smoothness over F₂ and after base change to its algebraic closure. The exact Jacobian rank is 2117 in 2256 ordered factor coordinates, giving tangent dimension 2256 − 2117 = 139. The connected symmetry orbit has dimension 3 × 16 + 2 × 47 − 3 = 139, so the local dimension reaches this upper bound. Each geometric orbit contains a Zariski-open neighborhood of its marked point. The five representatives are pairwise inequivalent under the specified symmetries; Gamma47-B is equivalent to C5.

[Theorem 4.1 (`thm:ramified`)](paper.tex#L166-L178) proves that the integral local ring over Z₍₂₎ at each binary representative is regular of dimension 139 and has characteristic two: the element 2 is zero in the local ring. This excludes specialization of a mixed-characteristic Brent solution through any of these points, even over a ramified discrete valuation ring or an extension of the residue field. The mod-four obstruction is only one step of this stronger integral argument.

[Corollary 4.2 (`cor:catalogue`)](paper.tex#L180-L198) extends both binary results to explicitly symmetry-matched tables, including the two public Kauers collections classified by Tomar (99,101 and 19 files). This is an exact local theorem at the specified orbits, not an exhaustive classification of all binary orbits or a proof that no rational 47-term decomposition exists. The catalogue coverage uses the explicit identifications, not hash agreement alone.

## Exact result at DPS48

**The unrestricted local Krull dimension at the original ordered rational DPS48 point is exactly 151, not an interval.** [The main theorem in Section 6](paper.tex#L391-L401) (`thm:exact-dps48`) proves smoothness over Q, with the [final dimension transfer and proof conclusion](paper.tex#L1266-L1287) giving the equality. The result also transfers to the equivalent accurate DPS48 presentation. The exact all-orders argument identifies the completed local ring with a normalized core and 142 free formal parameters. A strict inclusion of irreducible aggregate image closures gives core dimension at least 9, matching its tangent dimension of 9. Ordered finite étale recovery transfers the result, giving 142 + 9 = 151. This is a computer-assisted algebraic proof, not a numerical estimate or an inference from a finite jet.

The preliminary bound 143 ≤ local dimension ≤ 151 in the rational-family section is superseded by this theorem. The four restricted twelve-summand loci have local dimension 25, and the four symmetry-saturated surface closures have dimension 143; these are separate results, not bounds on what has been proved for the unrestricted germ. Smoothness implies a unique local irreducible component of dimension 151 through the marked point. The separate boundary theorem excludes zero summands and pairs with proportional factors in two modes on the specified four affine symmetry-saturated surface closures. It does not assert the same boundary exclusion for the entire unrestricted 151-dimensional component.

The [integral corollary](paper.tex#L1303-L1365) (`cor:dps48-integral`) identifies the completed integral local ring at the reduction modulo 3 with Z₃[[x₁, …, x₁₅₁]] (Krull dimension 152), and the special-fiber completion with F₃[[x₁, …, x₁₅₁]] (dimension 151). The same integral and special-fiber conclusions hold at every odd prime with a unit 2153-square Jacobian minor of the stored representative, hence all but finitely many odd primes. These exact mathematical conclusions are distinct from the status of proof-assistant formalization and external review.

For the current results, use the manuscript and certificates at this Git revision rather than treating older archived research notes or an earlier Zenodo version as the current theorem statement.

## Paper

[Reading guide in the introduction](paper.tex#L45-L97) — high-level proof and certificate roadmap.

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

Edson Soares de Souza. *Exact Local Dimensions of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48) at Binary Decompositions and the DPS48 Point*. 2026. Cite this Git revision and the [earlier Zenodo record](https://doi.org/10.5281/zenodo.24458306). Companion paper: [Strassen square](https://github.com/edsonphx/brent-strassen-square) proves exact local dimension 197 and tangent dimension 251 at the marked recursive 49-term point in characteristic zero and characteristic three. That result concerns a separate marked decomposition.
