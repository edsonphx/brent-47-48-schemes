import Brent.Paper2.Residual.MatrixCertificate
import Lean.Util.CollectAxioms

/-! Public signatures and transitive axioms for matrix nonsingularity certificates.
Module-origin selection includes private declarations and generated helpers. -/

#check @Brent.Paper2.Residual.MatrixCertificate.det_ne_zero_of_left_inverse
#check @Brent.Paper2.Residual.MatrixCertificate.bordered_det_ne_zero
#check @Brent.Paper2.Residual.MatrixCertificate.fin_border_det_ne_zero

#print axioms Brent.Paper2.Residual.MatrixCertificate.det_ne_zero_of_left_inverse
#print axioms Brent.Paper2.Residual.MatrixCertificate.bordered_det_ne_zero
#print axioms Brent.Paper2.Residual.MatrixCertificate.fin_border_det_ne_zero

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : Array Name := #[
    `Brent.Paper2.Residual.MatrixCertificate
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
    throwError "No matrix certificate declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Matrix certificate axiom audit passed for {declarations.size} declarations."
