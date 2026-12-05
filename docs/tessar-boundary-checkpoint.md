# TESSAR detached candidate — LWH exact invariants

Parent: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f. This commit is intentionally unreferenced by any new branch; BOSS may cherry-pick after coordination. No shared branch ref is updated. No Lean toolchain was available to this author; source candidates require actual kernel and axiom receipts.

- LwhWitnesses: 3,384 explicit signed-power-of-two monomial wedge certificates on the inherited coefficient tables. All checked independently by BigInt polynomial convolution. Rows split by mode and first term for bounded kernel work.
- All 144 cyclic traces (48 at each vertex) independently verified by exact polynomial multiplication. Trace weights are 1 or 2. Two fixed-term pair trace pole identities have direct coefficient certificates.
- The generic polynomial evaluation and matrix-product transfer lemmas bind the checks to the actual family over every field where 2 and t are nonzero. This covers characteristic zero and three.
- Still open: actual determinant coefficient endpoint bindings, Laurent-unit loop frame proofs, DVR homothety and arc selection, chart h-boundary and cross-span certificates, full surface closure, Agarwal original source authentication, parametrization proof. No full audit obligation is claimed closed by this commit alone.
