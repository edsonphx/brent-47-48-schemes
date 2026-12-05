# RESTRICTED_TANGENTS: finite-field minimum external support candidate

The sparse separating covectors at the original two marks use 32 and 36 nonzero entries respectively. Independent exact arithmetic from the pinned LWH, core basis, and external coefficients checked 144 orbit generators, four core directions, the curve derivative, and the external witness at each mark. The latter has pairing one and exactly sixteen external terms.

ModularMinimum rechecks these actions in Lean, proves that the covector annihilates the *entire* known space (including the actual core tangent kernel), and composes with the existing quartet lower bound. The integer factor models are linked to the original finite-field points by their nonzero common scale. The covector proof avoids a new 147-row rank certificate. The 96 scaling directions are genuine orbit generators, not an extra assumption.

This is a source-level candidate only; no Lean or CI execution was performed. The rational Zariski-open extension remains separate.
