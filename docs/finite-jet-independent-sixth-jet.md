# Finite jet certificate — item 46 source closure candidate

Original verifier: `verification/dps48_local.py` (`sixth_jet`).
Source archive references: `inputs.npz` (b00224274744026baf7c77c0269a24f91e623108),
`rational-DPS48.npz` (4da1db440451524e82192d77f0eaf3348f9c8ec4),
`dps48-jets-Q.npz` (c34765cbf8e266d30bd6c290db640836831e4dec).
These are inherited Git blob identifiers; no fresh binary archive retrieval or regeneration
receipt is asserted by this commit.

The candidate publication theorem is
`Brent.Paper2.JetCertificate.independent_sixth_order_certificate`.
The integer and rational tensor congruences are `archived_sixth_jet_int`
and `archived_sixth_jet_rat`. They use the original integral point (target
16 times matrix multiplication), ten original selected tangent rows, the
negative quadratic preimages and all higher archived rows. The 151-row
rank witnesses use the existing independent orbit/transverse proofs.
Quadratic ordering is i-outer (j,i), and all other degrees use the
lexicographic combinations-with-replacement ordering. The exact source
layout check covers all 65 blocks, with 6 chunks of 384 coordinates per row.
All 5,005 original simplex nodes are covered (156 blocks of 32 and a
13-node tail), with a separate kernel decision for each node. The six
positive homogeneous contractions per node are exact signed radix
identities; degree zero uses the existing scale-16 tensor theorem.
The checker validates the bounds on the same materialized factor table
used for the contractions. The node-local weight table is derived from
the original monomial enumeration and validated by `replayPlan_valid`.

Focused frozen-head entrypoint: `lean/FiniteJetCertificateAudit.lean`.
No CI, paid cloud job, compilation, external verifier execution, or
kernel/axiom-whitelist receipt was performed in this session. The new
source remains a candidate pending elaboration, exact kernel acceptance,
peak-memory measurements and independent original-archive correspondence.
The layout and coefficient accessor checks do not by themselves authenticate
external archive bytes. No existing production file or archive block was changed.
