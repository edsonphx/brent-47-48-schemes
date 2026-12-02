import Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant
import Brent.Paper2.Nonlinear.DonorReferenceMinors
import Lean.Util.CollectAxioms

/-! Public signatures and transitive axioms for row-weighted determinants
and the principal minors of the original reduced even reference.
Module-origin selection includes private declarations and generated helpers. -/

#check @Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.shifted
#check @Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.principal3
#check @Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.det_shifted
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.mixing
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.firstParameter
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.secondParameter
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.diagonalSum
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.diagonal_sum
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_one
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_two
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_three
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_one_two
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_one_three
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_two_three
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_zero
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_one
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_two
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_three
#check @Brent.Paper2.Nonlinear.DonorReferenceMinors.reference_det_zero

#print axioms Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.shifted
#print axioms Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.principal3
#print axioms Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant.det_shifted
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.mixing
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.firstParameter
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.secondParameter
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.diagonalSum
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.diagonal_sum
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_one
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_two
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_zero_three
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_one_two
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_one_three
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_pair_two_three
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_zero
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_one
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_two
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.minor_triple_omit_three
#print axioms Brent.Paper2.Nonlinear.DonorReferenceMinors.reference_det_zero

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : Array Name := #[
    `Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant,
    `Brent.Paper2.Nonlinear.DonorReferenceMinors
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some index =>
      if targetModules.contains (env.header.moduleNames[index]!) then
        names.push name
      else
        names
    | none => names
  if declarations.isEmpty then
    throwError "No weighted reference minor declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Weighted reference minor axiom audit passed for {declarations.size} declarations."
