# C195 exact first-jet handoff (uncompiled)

Scope: four generic odd diagonal first-jet identities, at the actual moving physical source. All additions are on `lean/to-compile`. This is a source-code handoff, not a Lean build receipt.

## Exact replay

The original characteristic-zero integer verifier `odd-jet/jet_fast.cpp` was executed for all four columns. Final polynomial residual supports:

| Column | Residual terms |
|---|---:|
| 0 | 0 |
| 1 | 0 |
| 2 | 0 |
| 3 | 0 |

Independent compact reconstruction: the 32 reduced parity sums have support in exactly the permitted donor slots (s,r exponents (1,3), (2,2), (2,4), (3,3)). The compact first slot was checked symbolically for all four columns. The remaining independent compact coefficient replays exceeded the execution window. The full original verifier replay is distinct from these checks.

## Lean implementations

- `FirstJetResolvent`: actual polynomial donor words, weighted Pfaffian resolvent, archived D and lower-block sign.
- `FirstJetSlots`: exact donor-slot partition; graph-entry clearing and actual eta denominator.
- `FirstJetCoefficient`, `FirstJetCertificate0` through `FirstJetCertificate3`: 16 characteristic-zero graph-only polynomial proof scripts and four assembled totals. The arithmetic scripts currently use `simp` and `ring`; PolyCertificate is imported but its sparse normalizer is not the proof engine here. No modular vanishing inference.
- `FirstJetPhysical.physical_first_jet`: physical scalar identity after proving the denominator and coefficient bindings.
- `FirstJetPath`: fixed-graph dual-number evaluation of the actual cleared S, L, mn, odd numerator, odd quotient; odd transformed derivative.
- `FirstJetNormalizedDiagonal.commutator_diagonal_binding`: explicit normalized commutator diagonal; cancellation of arbitrary derivative of the even normalizer.
- `FirstJetTrace`: even trace selector, determinant tangent, and even transformed derivative.
- `Residual.ActualFirstJet`: unconditional-in-the-source statements `actual_first_jet`, `actual_diagonal_zero`, `actual_transformed_binding`, `actual_even_transformed_binding`, `actual_det_tangent`. The regularity and nonvanishing of the actual source are used to discharge the scalar hypotheses.
- Root import: `Brent.lean` imports `Residual.ActualFirstJet`.

All scripts above remain unelaborated and unverified by Lean, in accordance with the no-compilation directive. In particular large `ring` proofs may require a sparse checker or further tactic repairs.

## Important conventions for the other agents

At graph diagonal a=0,b=1/A,u=0:
- normalized ruling velocity du=1/p0, da=0, db=ell'/A, with ell'=ell/D;
- derivative of L is -Q^{-1}(I-tX), t=p1/p0;
- q0=-1/lv, NOT the zero-section +1/lv;
- even mixing constant Ae0=[[0,-1],[1/A,0]] and derivative Ae1=[[0,1/A-ell'],[ell'/A,0]];
- J Ae0=-I; J Ae1=diag(-ell',1/A-ell');
- archived resolvent retains D; the lower block is minus the flipped compact resolvent;
- no replacement of the actual source by the rational nonzero test point.

## Remaining dependencies (do not declare compatibility proved)

1. Transport the fixed-graph tangent to the actual root-chart cubic, and identify its coefficient with the odd-jet diagonal coefficient used in the original operator.
2. Construct actual regular-domain sample data and their specialization in CrossCoefficient, OddJetCoefficient and OddRulingCoefficient. Use existing ModularRegularAt and SampleTransversality machinery, not modular samples as generic vanishing.
3. Establish the actual kernel equations for the 160- and 448-column operators and invoke their generic kernel-zero results.
4. Feed actual commutator identities into ActualReceiverCyclic / ActualReceiverBlockCertificate and finish ActualPhysicalClosure.ReceivingCompatible. Only then discharge actual_total_of_receiving and the conditional nine-dimensional core lower bound.

Current certificate status: original exact replay 4/4; written scalar proof implementations 4/4; Lean kernel verification 0/4 (not run). Actual coefficient-binding stages 0/2 fully closed. Final receiving compatibility remains open.
