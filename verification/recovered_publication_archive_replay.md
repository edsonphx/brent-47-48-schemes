# Recovered definitive publication archive — fresh bounded replay

Date: 2026-12-05. Reviewed branch checkpoint: 832fa2fecac4b47d86d60c4b2358dbcdb71833a1.

## Original-source authentication (item 43)

The exact definitive archive has been recovered from the author's ChatGPT file library, not inferred or reconstructed. SHA-256: `ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992`. The twelve separately recovered arithmetic archives also match every historical pin in `verification/certificates/dps48/ARCHIVES.sha256`. The definitive archive contains all twelve and the additional original upstream coefficient archive, pinned by SHA-256 `997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d`.

Fresh checks:
- Original `verify_definitive.sh --check`: PASS; all 240 manifest entries, historical publication receipts, and integral/audit manifests verified.
- Independent ZIP member and manifest inspection: exactly 241 outer files (240 listed plus the manifest), no omissions. The thirteen embedded characteristic-zero archives contain 1,172 files: 1,112 inner-manifest entries, 13 manifests, and 47 additional historical logs/receipt files covered by the pinned complete archive hashes. All manifest checks passed.
- Original upstream source provenance: 12 authenticated nested source bindings.
- Original upstream binding script: 135 exact byte comparisons against extracted downstream certificate inputs, all passed.
- No original bytes have been replaced. The recovered archives are not copied into this Git commit.

The historical archive-access blocker is removed. This authenticates the historical package, not a complete proof that every current Lean representation is bound to every original coefficient.

## Fresh arithmetic replay (item 53)

Original verifiers executed locally on extracted immutable inputs, with NumPy 2.3.5, SymPy 1.14.0, GMP and g++ 14.2.0; local limits 4 GiB RAM and four effective CPUs. Six complete arithmetic stages returned exit 0. SHA-256 of the freshly produced stage logs:

| Stage | SHA-256 |
| --- | --- |
| direct | ec039834e9b32b422804baa20416da928fe3a863c1e69c1f582ae14eab8bce27 |
| marked | 6f681bad437c7515b14b6e56c5d97309476432d1bdb08f5a8be56259a85e4c3e |
| ordered | 54251454b93bd0dc7929ad1ebc6d979a1a1e1b3c73d4749d6f47abdfc424badc |
| relative-anchor | 6de58792054a1f33e33666e783f7f0542c3e354b317b73697762a3c08622776a |
| relative-spectral | 0b344b3f572ac9aab9ccdbeb37f91af90d78ba7c991dd1e6755de772d1519298 |
| residual | 230939bc5b9d662891e7a16acbedc1cbfe9dcf4819a3e71141c4c44677e3e1c8 |

The runner SHA-256 is `fa413c38f33ac94993f3364a5221959e0d20ab101610598c781d07d967ee756b`. The relative-spectral replay verified 512 normal entries, including 256 receiver entries, and transverse quotient rank 4. The residual replay checked the 48,384-entry coefficient matrix and its 84-square minor (1785 modulo 3943), pivot 2776 and intrinsic normal derivative 2831.

Further fresh computations:
- Exact integral chart regeneration: 2,153 equations, 151 free coordinates, selected minor 2 modulo 3; regenerated chart identical byte-for-byte to original, SHA-256 `c91245af67bcd2ed971f365d43565d383d6e248e68ea376487b3ac2731f6efbc`.
- Independent integral column elimination and all six binary table checks passed.
- Upstream graph and polynomial square regenerated and compared byte-for-byte.
- The adjugate input, odd input and normalization JSON were independently re-created by the archived preparation script and matched byte-for-byte.

| Additional fresh evidence | SHA-256 |
| --- | --- |
| definitive-check.log | 1f217fd05b0ed255def4a3f7c214e7ace611ed17dd0c2e18dc511cb3a7dbdee2 |
| archive_inventory.json | b02ba032eca09d3f7b95e301af9ffa8eda0850f0e111e30086f65311156e96ca |
| inner_manifest_inventory.json | a385a403f237574b8fd55adedb08aa1cf8cb96244dc43164db71f8de1b0eb533 |
| independent.log | c25929417ee4f283ec633fb3a97a804f7c231e669d6130399b1be1fae5f6ba43 |
| binding.log | b2224b24ec934dcdc43e99e623e6feccd79271b71b1d6aeef93a22c22687c87d |
| upstream-integrity.log | d514bb9f22dc0a71cb4b9c6f3c579d9b9a17db9f749cf23a98e8103635640932 |
| graph-square.log | bf1892d6d4bfc3551350340b58782fbe780ca7d8039642cdb31eca1be06da442 |
| raw-source.log | 27abd95d7f92b23a9ba3aca5929b7857bf3d62da06a3e27832724cc42efac5ff |

Full local evidence bundle (logs, checkpoints, inventories, chart and SHA-256 manifest): `DPS48_original_certificate_replay_receipts.zip`, SHA-256 `0d2d661258cf857370488ce9bb6ba64fc52c48788482a4cb2d314bbe6e1f6266`, delivered separately to the owner. These log hashes are recorded here for comparison; the logs themselves are not stored in this commit.

## Acceptance boundary

Reference and source-bridge exited 124 (bounded timeout). Ambient, graph and nonlinear-rank were interrupted when the execution environment timed out; no pass is recorded for those. Nine other stages were not executed to completion in this fresh replay. The complete historical 20-stage receipt remains authenticated, but the new replay is 6/20, not 20/20. The remaining upstream cofactor, quotient, resolvent, trace and cross-identity execution is not claimed complete. Replay of the original historical algorithms is distinct from an independent new derivation of every intermediate and from replay of updated optimized implementations.

Item 43: recovered package authenticated, exhaustive current-source binding still open. Item 53: partial fresh replay, open. Items 54–56 are unchanged. No Lean build, cache operation, or explicit CI/Cloud dispatch was performed. Only an additive audit checkpoint is published.
