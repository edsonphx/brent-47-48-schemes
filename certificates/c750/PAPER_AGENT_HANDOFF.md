# Paper 2 — C750 publication handoff

**Suggested title:** Exact Local and Arithmetic Geometry of the Brent Varieties V(4,4,4 | 47) and V(4,4,4 | 48)

**Author:** Edson Soares de Souza

**Existing repository:** https://github.com/edsonphx/brent-47-48-schemes

## Scope and theorem statements

- At the five specified binary 47-term orbit representatives, the special-fiber local dimension is 139 and the local rings are regular. The integral local ring over Z_(2) is regular of characteristic two, excluding mixed-characteristic DVR lifts (including ramified extensions) through those points. Do not generalize to all binary algorithms or to nonintegral rational algorithms.
- At the original ordered rational DPS48 point, C750 assembles dim_p V(4,4,4|48)=151 and local regularity/smoothness over Q. The exact tangent upper bound is 151 (2304 coordinates minus rank 2153). The positive lower bound follows from a rank-increasing generic compatible arc escaping an irreducible marked closure of dimension at least 150. The generic residual closure uses 84/84 equations and nine reference groups. The earlier separate ambient binding premise is derived from the named archived lemmas in C750.
- The DPS48-accurate equivalence is certified in the original software. Transfer any local conclusion via that explicit equivalence, not by equal tangent dimensions alone.
- Li–Wang–Hu reported numerical deflation evidence for dimension 151. Distinguish an exact certificate from their numerical prediction; verify attribution and priority before claiming novelty.

## Start here

1. `READ_FIRST/PROOF_C750.md`: final proof and exact audit boundary.
2. `READ_FIRST/REPLAY_C750.md`: commands for the new checks, limitations of the compact replay.
3. `paper-baseline/brent-47-48-schemes-v1.1.0.zip`: original editable LaTeX, published software checks, inputs, witness certificates, provenance, licenses. This is a recovered historical baseline, not a freshly pulled current repository. The other agent must reconcile against the current repository revision before editing.
4. `paper-baseline/Paper-2-DPS48-corollary-review.pdf`: later reviewer draft for the 47-term census and arithmetic statements; preserve the explicit scope.
5. `DPS48-final/DPS48_C750_final_audit.zip`, `DPS48-final/DPS48_C741_audit_delta.zip`, and `DPS48-final/C738-C740-certificate.zip`: proof appendices, exact certificates, logs, replay scripts and locked historical inputs. C738–740 contains C734–737, C241, C203, C584 and C639 packages.
6. `historical/`: original archives for earlier integrated-source, marked transport, divisor, and relative chart results. C195-I contains numerous upstream archives, including the large original C195 correction archive and C195-G/H. C134 includes the ambient-germ equivalence and dimension-148 transport archives. C180 includes C160 and other transport inputs. Preserve these archives byte-for-byte; do not flatten them into conflicting paths.
7. `GOLEM/`: import-ready research overlays and compact historical checkpoint. Import according to the existing GOLEM structure; this handoff does not modify any remote repository.

## Publication work and audit boundary

- Replace the old 48-term dimension interval only after the independent reviewer has checked the complete C750 proof chain, especially the archived C188–195-H nonlinear compatibility identities, the original marked chart equivalence, corrected C200/C201 integrated-family rank, C212/C398 source dominance and C738–741 relative pullback identities.
- A nonzero modular minor proves characteristic-zero nonvanishing; modular zero samples do not establish a characteristic-zero polynomial identity. Keep the exact identity proofs and certified degree/height bounds.
- Do not identify the superseded C180 tangent-column span with the integrated family. Use the corrected C200/C201 binding (five base plus three internal directions and 142 smooth directions).
- Distinguish local smoothness at specified points from global smoothness, global irreducibility, global rank lower bounds or construction of a rational 47-term decomposition. None of those global conclusions follows here.
- The assembled C750 theorem is relative to the archived exact lemmas. No full clean-room end-to-end replay has yet been completed. The compact C750 scripts that refer to the old working trees need their paths reconstructed; see its REPLAY.md. The present packaging pass verifies archive integrity and hashes, not the mathematics or a fresh full replay.
- Preserve the prior manuscript and software release history; publish the new version only after the reviewer completes the audit and checks source licenses. Update README, theorem statements, abstracts, reproduction instructions and metadata consistently. Do not claim this bundle is a formal proof-assistant certificate.

## Integrity

The outer `SHA256SUMS.txt` covers every included file except itself. Use `sha256sum -c SHA256SUMS.txt` from the extracted directory. Original nested archives remain unchanged and retain their own manifests where supplied.
