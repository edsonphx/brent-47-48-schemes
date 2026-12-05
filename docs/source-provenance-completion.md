# Publication audit items 43 and 53 — executed evidence and scope

> **Archived reproducer.** The scripts named below were moved out of the active tree and kept as inert text: `verification/prepare_finite_jet_seed.py` → [`docs/publication-reproduction/source/verification/prepare_finite_jet_seed.py.txt`](publication-reproduction/source/verification/prepare_finite_jet_seed.py.txt), `verification/regenerate_finite_jets.cpp` → [`docs/publication-reproduction/source/verification/regenerate_finite_jets.cpp.txt`](publication-reproduction/source/verification/regenerate_finite_jets.cpp.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Reviewed source: 26bf8c81052ee0dc71c0d398a6ec7a19e2be51f6.
This checkpoint supersedes the open finite-jet and selected correction entries
in earlier provenance documents. It distinguishes an executed arithmetic
receipt from a Lean kernel receipt. Neither item is promoted to an
unqualified publication-wide pass by this document.

## Item 43 — literal correspondence

| Inventory | Executed result | Receipt / documentation |
| --- | --- | --- |
| Twelve original publication ZIPs | All twelve original bytes authenticated against the archive manifest | docs/source-coefficient-correspondence.md and existing archive authentication receipts |
| Rational scan | All 21 archived scan tables matched; 17 SMS-derived presentations checked against their upstream data, LWH original Laurent input matched; non-SMS publisher authentication remains separate | docs/source-coefficient-correspondence.md and existing rational scan receipts |
| Original catalogue maps | 18 ordered maps checked; ten direct Lean gauge literals match, eight composed aliases inspected; ambient sparse gauge corrected | verification/catalogue_gauge_regeneration_receipt.json |
| Finite jets | All 65 original blocks, 18,450,432 coordinates including point and linear seeds; degree 3–6 ordered signed coefficient digests match | verification/finite_jet_degree_six_regeneration_receipt.json |
| Incidence / sparse ambient source | 45 substitutions, 192 line coordinates, 96 incidences, 384 generic embedding entries, 24 pivots, 32 exterior weights, 96 normalizations, all 2,304 marked factor coordinates | verification/incidence_regeneration_receipt.json and verification/ambient_source_binding_receipt.json |
| Original correction coefficients | All 16 eta fractions matched to literal Lean polynomials and 12 downstream archive copies byte-for-byte | verification/eta_regeneration_receipt.json and verification/eta_archive_chain_receipt.json |

The independently recovered catalogue map member has SHA-256
f86a16bec82904ee36c0e9299093ee375d0ad115787f6aeec6ef990ce9d8fe26.
A direct literal comparison found the ambient sparse scale row 38
(zero-based) differed from the original in its first and third signs.
Commit bac4a14f15f7fad20d41822d1bc477c07df8ba7d corrects
(-1,-1/4,1) to (1,-1/4,-1) in
lean/Brent/Paper2/Archive/Ambient/CatalogueBinding.lean.
The corrected source digest agrees with the archived map and the existing
sparse catalogue definition. The aggregate gauge receipt records the
corrected Git blob 521ac8c57f70cb38e9bf0abee3f5ed24341aa3f4.

**Scope result:** the previously identified higher-order archive and
ambient catalogue correspondence gaps have been discharged. The complete
publisher-level authentication of the non-SMS tables and exhaustive
inventory of every remaining manuscript coefficient/witness file have
not been established by this checkpoint. Item 3 is a separate obligation.

## Item 53 — independent regeneration

| Inventory | Executed result |
| --- | --- |
| Normalized finite jets | 7,997 nonlinear rows, 18,425,088 coefficients and 32,755,712 exact nonlinear Brent equations, all matching |
| Catalogue maps | 18 permutations and all scalar weights regenerated, 2,592 matrix equalities and 41,472 scalar coordinates |
| Source adjugates | 32 quotient polynomials, 178,084 monomials |
| Matrix products | 32 first and 128 second quotients; 4,240,154 second-product monomials |
| Bulk resolvent | All 64 entries, 2,465,070 numerator monomials |
| Trace | All nine contributions, 1,332,350 monomials, exact final selector |
| Selected forcing | All four polynomials, 2,380,296 monomials, 28 archived coefficient-file comparisons |
| Selected correction | All 16 Y numerators, four triangular polynomial identities |
| Eta | All 16 rational numerators at original denominator normalization |
| External tangent | Determined affine coefficients regenerated from prescribed support and normalized free coordinates |

Every listed comparison passed, after the ambient sign correction.
The reproducible, executed finite-jet sources are
verification/prepare_finite_jet_seed.py and
verification/regenerate_finite_jets.cpp; their identities and all original
archive digests are pinned by the degree-six regeneration receipt.
The independent catalogue-map script is verification/verify_catalogue_gauges.py.
Its executed Git blob is c54dee88472cb17a2ab52190068b20fa594551a5.

The solver inputs are the authenticated point and ten original tangent
seeds. For degrees 2–6 the fixed minor and zero free-coordinate gauge
determine each row; the original nonlinear arrays are comparison targets,
not inputs. The full integer equations are verified using checked exact
arithmetic. The vertex gauges, chosen support, free tangent seeds, generic
core-subspace choices and initial graph/source inputs are not claimed to
have been independently discovered. Historical archive files used as
inputs to individual stages are accounted for by their own scoped
receipts; this is not a claim of one uninterrupted replay of the entire
publication package.

**Scope result:** the explicitly outstanding finite-jet and selected
forcing/correction/eta regeneration work is complete, as is the
independent regeneration of the catalogue permutation/scalar tables at
fixed vertex gauges. Universal regeneration of every historical source
and witness choice is not asserted. See docs/upstream-coefficient-regeneration.md
and docs/finite-jet-archive-correspondence.md for exact inputs and commands.

## Acceptance boundary

No Lean invocation, build, CI dispatch, new branch or paid Cloud job was
performed. The arithmetic receipts do not certify Lean elaboration,
kernel acceptance, transitive axioms or the final paper-to-theorem
inventory. Final gates 54–56 remain separate. Do not mark the full 43/53
scope closed solely because these identified numerical sub-obligations pass.

## Lean-native residual source and regeneration coverage

The original full H column table already in ActualAnchorResidualColumnData
is now connected to the original column formula for every one of the
48,384 entries (nine groups, seven bounded twelve-column blocks per
group). Each block uses the previously bound reference matrices rather
than rerunning Gaussian elimination. The existing column audit now
includes the entire matrix equality. PublicationResidualRegeneration
transfers all 48,384 Q entries through the exact Schur formula and the
nine archived spectral inverses, identifies the 84-square stored minor
and inverse, transports the rational H and Q coefficients with their
required denominator conditions, and reuses the existing rank theorem.
This is an implementation of the mathematical regeneration and literal
H binding, not a new independent comparison to every external Q byte.
PublicationNormalRegeneration closes uniqueness for the original normal
system (144 equations, 64 coordinates, four fixed free values) using
the existing certified inverse and exact residual proof. The normalization
uses the same rational free values as the active Lean model, not a claim
of equality with a different archived rational lift. Existing closure
groups and axiom audit entrypoints are extended in place. No new runner,
certificate execution, Lean build, CI dispatch or cache mutation.

The whole-manuscript inventory and independent source provenance still
require reconciliation; this checkpoint does not certify all of items
43 and 53 or the final kernel gates.
