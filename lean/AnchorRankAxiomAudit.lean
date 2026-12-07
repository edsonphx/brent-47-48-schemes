import Brent.Paper2.Residual.ActualAnchorRank84
import Lean.Util.CollectAxioms

/-! Kernel trust audit for the fixed modular anchor rank certificate.

The public interface retains the reconstructed matrices over ZMod 3943 and
their exact inverse equations, including the current natural-product binding. The module-based gate also covers the local
primality instance and every generated auxiliary declaration.
-/

#check @Brent.Paper2.Residual.ActualAnchor.pivotTable_eq_packed
#check @Brent.Paper2.Residual.ActualAnchor.pivotLeft_eq_packed
#check @Brent.Paper2.Residual.ActualAnchor.pivot_eq_table
#check @Brent.Paper2.Residual.ActualAnchor.pivot_left_mul
#check @Brent.Paper2.Residual.ActualAnchor.spectral_pivot_inverse
#check @Brent.Paper2.Residual.ActualAnchor.residualInverse
#check @Brent.Paper2.Residual.ActualAnchor.residual_inverse_entries
#check @Brent.Paper2.Residual.ActualAnchor.residual_eq_table
#check @Brent.Paper2.Residual.ActualAnchor.residual_product_eq_natural_cast
#check @Brent.Paper2.Residual.ActualAnchor.residual_left_mul
#check @Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.rank84

open Lean in
run_cmd do
  let env ← getEnv
  let targetModule := `Brent.Paper2.Residual.ActualAnchorRank84
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some index =>
      if env.header.moduleNames[index]! == targetModule then
        names.push name
      else
        names
    | none => names
  if declarations.isEmpty then
    throwError "No anchor rank declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Anchor rank axiom audit passed for {declarations.size} declarations."

#print axioms Brent.Paper2.Residual.ActualAnchor.pivotTable_eq_packed
#print axioms Brent.Paper2.Residual.ActualAnchor.pivotLeft_eq_packed
#print axioms Brent.Paper2.Residual.ActualAnchor.pivot_eq_table
#print axioms Brent.Paper2.Residual.ActualAnchor.pivot_left_mul
#print axioms Brent.Paper2.Residual.ActualAnchor.spectral_pivot_inverse
#print axioms Brent.Paper2.Residual.ActualAnchor.residualInverse
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_inverse_entries
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_eq_table
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_product_eq_natural_cast
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_left_mul
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.rank84
