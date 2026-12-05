# FERROX staged proof candidates

Base: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f. No branch ref update. No Lean kernel receipt.

The literal Appendix support proof consists of a sparse-row evaluation identity,
actual Jacobian reconstruction, 141 bounded 16-column checks per representative,
and 64 residual blocks per representative. The arithmetic source was independently
replayed before construction. The separate binding checker compares every mask
bit to the frozen JSON. Run it and then `cd lean && lake build FerroxLiteralWitnessAudit` or `lake env lean FerroxLiteralWitnessAudit.lean` with dependencies built.

These are source candidates only. They do not by themselves close smoothness,
local openness, full orbit inequivalence, or the actual integral local-ring proof.
No infrastructure, registry, production imports, or release state is modified.
