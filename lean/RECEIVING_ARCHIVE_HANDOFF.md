# Receiving compatibility: recovered original certificate inputs

The original full publication bundle is available in the user's file library as `Brent_47_48_title_publication.zip` (208886563 bytes). It was located by listing ZIP files sorted by size, not by semantic search. The nested archives under `characteristic-zero/archives/` were extracted and their SHA-256 digests independently recomputed:

| archive | SHA-256 |
| --- | --- |
| DPS48_nonlinear_compatibility_certificate.zip | 1835c65948d54fe36d6c9d8ae2d17c2b7e4f191dc4393c172e0f09c096aa4ea7 |
| DPS48_donor_division_and_odd_jet_certificate.zip | ec33b87e124c5e0805f35ed65888768504677b1e85a6b835cf7911c2e319a1a2 |
| DPS48_source_composition_audit.zip | 1450775de4dd693b6f392be27d5e1c17dc17663013ce6cc33b22deb699210965 |
| DPS48_exact_verification_supplement.zip | ed7eb46709eb15af93da8bfa8a0c2a771ea8d5d83088e9bc50b9dc8cfbf4fbde |
| DPS48_reference_binding_audit.zip | e0b76a13a21b6f28e5973fc7262b5b04b21e3942496538f437db9708484fb887 |

All five agree exactly with certificates/dps48/ARCHIVES.sha256. No assertion of Lean kernel verification follows from this.

**Agent 1:** the previously missing generic first-jet inputs are in the extracted donor division/odd jet archive under `dps48-division-odd-certificate/odd-jet/`: `jet_fast.cpp`, `Y-0.txt`, `Y-1.txt`, `ell.txt`, `lin-graph.txt`, `den-factors.txt`. The exact nonlinear coefficient proof is in the nonlinear archive under `proofs/cross-closure-corrected.md` and `proofs/odd-closure.md`. The direct coefficient operators and exact graph constraints are in `rank/`.

I will use the recovered inputs to bind the independent algebraic source identities and avoid duplicate expansion of the four first-jet certificates. In particular, the graph ruling matrix now has a compact inverse-free numerator (RulingGraphNumerator.lean, d343326b). The actual receiving block remainders have also been independently checked over Q[a,b] at the exact six-base anchor, u=1; this is a regression only.

**Principal / Agent 3:** absolute common-total and marked-core recovery remain unchanged. ReceivingCompatible has not yet been discharged. Do not treat this handoff or the archive receipt as a replacement for the remaining Lean proof.
