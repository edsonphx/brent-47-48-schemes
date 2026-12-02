import Brent.Paper2.GermFamily
import Lean.Util.CollectAxioms

/-! Signature and transitive axiom checks for exact families over a parameter
germ and their induced maps on the marked local ring.

The original receipts are retained and extended to the public germ
abbreviation. Module-origin selection also includes private and generated
declarations, including helpers for the local-homomorphism instance. -/

#check @Brent.Paper2.GermFamily.param
#check @Brent.Paper2.GermFamily.residue
#check @Brent.Paper2.GermFamily.residue_algebraMap
#check @Brent.Paper2.GermFamily.algebraMap_germ
#check @Brent.Paper2.GermFamily.residue_param
#check @Brent.Paper2.GermFamily.residue_algebraMap_k
#check @Brent.Paper2.GermFamily.residue_eq_zero_of_mem
#check @Brent.Paper2.GermFamily.isUnit_of_residue_ne_zero
#check @Brent.Paper2.GermFamily.param_mem
#check @Brent.Paper2.GermFamily.germJet_param
#check @Brent.Paper2.GermFamily.germJet_algebraMap_k
#check @Brent.Paper2.GermFamily.germMatrix
#check @Brent.Paper2.GermFamily.germMatrix_apply
#check @Brent.Paper2.GermFamily.map_residue_germMatrix
#check @Brent.Paper2.GermFamily.isUnit_germMatrix
#check @Brent.Paper2.GermFamily.germJet_germMatrix
#check @Brent.Paper2.GermFamily.germScalar
#check @Brent.Paper2.GermFamily.residue_germScalar
#check @Brent.Paper2.GermFamily.isUnit_germScalar
#check @Brent.Paper2.GermFamily.germJet_germScalar
#check @Brent.Paper2.GermFamily.pullPoly
#check @Brent.Paper2.GermFamily.pullPoly_equation
#check @Brent.Paper2.GermFamily.pullQuot
#check @Brent.Paper2.GermFamily.residue_pullQuot
#check @Brent.Paper2.GermFamily.pullQuot_unit
#check @Brent.Paper2.GermFamily.pull
#check @Brent.Paper2.GermFamily.pull_algebraMap
#check @Brent.Paper2.GermFamily.pull_mem
#check @Brent.Paper2.GermFamily.pull_isLocalHom
#check @Brent.Paper2.GermFamily.coord
#check @Brent.Paper2.GermFamily.coord_mem
#check @Brent.Paper2.GermFamily.germJet_pull_coord
#check @Brent.Paper2.GermFamily.derivative
#check @Brent.Paper2.GermFamily.lower_of_independent
#check @Brent.Paper2.GermFamily.Germ

#print axioms Brent.Paper2.GermFamily.param
#print axioms Brent.Paper2.GermFamily.residue
#print axioms Brent.Paper2.GermFamily.residue_algebraMap
#print axioms Brent.Paper2.GermFamily.algebraMap_germ
#print axioms Brent.Paper2.GermFamily.residue_param
#print axioms Brent.Paper2.GermFamily.residue_algebraMap_k
#print axioms Brent.Paper2.GermFamily.residue_eq_zero_of_mem
#print axioms Brent.Paper2.GermFamily.isUnit_of_residue_ne_zero
#print axioms Brent.Paper2.GermFamily.param_mem
#print axioms Brent.Paper2.GermFamily.germJet_param
#print axioms Brent.Paper2.GermFamily.germJet_algebraMap_k
#print axioms Brent.Paper2.GermFamily.germMatrix
#print axioms Brent.Paper2.GermFamily.germMatrix_apply
#print axioms Brent.Paper2.GermFamily.map_residue_germMatrix
#print axioms Brent.Paper2.GermFamily.isUnit_germMatrix
#print axioms Brent.Paper2.GermFamily.germJet_germMatrix
#print axioms Brent.Paper2.GermFamily.germScalar
#print axioms Brent.Paper2.GermFamily.residue_germScalar
#print axioms Brent.Paper2.GermFamily.isUnit_germScalar
#print axioms Brent.Paper2.GermFamily.germJet_germScalar
#print axioms Brent.Paper2.GermFamily.pullPoly
#print axioms Brent.Paper2.GermFamily.pullPoly_equation
#print axioms Brent.Paper2.GermFamily.pullQuot
#print axioms Brent.Paper2.GermFamily.residue_pullQuot
#print axioms Brent.Paper2.GermFamily.pullQuot_unit
#print axioms Brent.Paper2.GermFamily.pull
#print axioms Brent.Paper2.GermFamily.pull_algebraMap
#print axioms Brent.Paper2.GermFamily.pull_mem
#print axioms Brent.Paper2.GermFamily.pull_isLocalHom
#print axioms Brent.Paper2.GermFamily.coord
#print axioms Brent.Paper2.GermFamily.coord_mem
#print axioms Brent.Paper2.GermFamily.germJet_pull_coord
#print axioms Brent.Paper2.GermFamily.derivative
#print axioms Brent.Paper2.GermFamily.lower_of_independent
#print axioms Brent.Paper2.GermFamily.Germ

open Lean in
run_cmd do
  let env ← getEnv
  let targetModule := `Brent.Paper2.GermFamily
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
    throwError "No germ family declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Germ family axiom audit passed for {declarations.size} declarations."
