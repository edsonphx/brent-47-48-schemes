import Brent.Formal.BaseChange
import Brent.Formal.SeriesJet
import Brent.Paper2.Formal.SmoothPoint
import Lean.Util.CollectAxioms

/-! Signature and transitive axiom checks for coefficientwise base change,
first-order series jets, and formal coordinates at smooth Brent points.

The explicit receipts retain every original coordinate-foundations query
and include the two public abbreviations. The module selection also covers
private declarations and generated helpers in all three modules. -/

#check @Brent.Formal.exponentBox
#check @Brent.Formal.mem_exponentBox
#check @Brent.Formal.map_subst_centered
#check @Brent.Formal.inverse_tuple_baseChange
#check @Brent.Formal.coeff_single_mul
#check @Brent.Formal.jetAt
#check @Brent.Formal.jetAt_fst
#check @Brent.Formal.jetAt_snd
#check @Brent.Formal.jetAt_C
#check @Brent.Formal.jetAt_X
#check @Brent.Paper2.Formal.iterHom
#check @Brent.Paper2.Formal.iterHom_succ_apply
#check @Brent.Paper2.Formal.iterHom_surjective
#check @Brent.Paper2.Formal.injective_of_surjective_endo
#check @Brent.Paper2.Formal.ofCoords
#check @Brent.Paper2.Formal.eval₂_equation_gen
#check @Brent.Paper2.Formal.eqAt
#check @Brent.Paper2.Formal.idealAt
#check @Brent.Paper2.Formal.ofCoords_coordinates
#check @Brent.Paper2.Formal.constantCoeff_eqAt
#check @Brent.Paper2.Formal.coeff_eqAt
#check @Brent.Paper2.Formal.freeEmb
#check @Brent.Paper2.Formal.newCoord
#check @Brent.Paper2.Formal.newCoord_col
#check @Brent.Paper2.Formal.newCoord_free
#check @Brent.Paper2.Formal.constantCoeff_newCoord
#check @Brent.Paper2.Formal.splitEquiv'
#check @Brent.Paper2.Formal.splitEquiv'_inl
#check @Brent.Paper2.Formal.splitEquiv'_inr
#check @Brent.Paper2.Formal.minorAt
#check @Brent.Paper2.Formal.isUnit_linear_of_unit
#check @Brent.Paper2.Formal.newCoord_bijective_of_unit
#check @Brent.Paper2.Formal.isUnit_linear
#check @Brent.Paper2.Formal.newCoord_bijective
#check @Brent.Paper2.Formal.hasSubst_newCoord
#check @Brent.Paper2.Formal.freeMap
#check @Brent.Paper2.Formal.range_freeEmb_compl
#check @Brent.Paper2.Formal.freeMap_surjective
#check @Brent.Paper2.Formal.freeMap_bijective
#check @Brent.Paper2.Formal.AhatAt
#check @Brent.Paper2.Formal.Free

#print axioms Brent.Formal.exponentBox
#print axioms Brent.Formal.mem_exponentBox
#print axioms Brent.Formal.map_subst_centered
#print axioms Brent.Formal.inverse_tuple_baseChange
#print axioms Brent.Formal.coeff_single_mul
#print axioms Brent.Formal.jetAt
#print axioms Brent.Formal.jetAt_fst
#print axioms Brent.Formal.jetAt_snd
#print axioms Brent.Formal.jetAt_C
#print axioms Brent.Formal.jetAt_X
#print axioms Brent.Paper2.Formal.iterHom
#print axioms Brent.Paper2.Formal.iterHom_succ_apply
#print axioms Brent.Paper2.Formal.iterHom_surjective
#print axioms Brent.Paper2.Formal.injective_of_surjective_endo
#print axioms Brent.Paper2.Formal.ofCoords
#print axioms Brent.Paper2.Formal.eval₂_equation_gen
#print axioms Brent.Paper2.Formal.eqAt
#print axioms Brent.Paper2.Formal.idealAt
#print axioms Brent.Paper2.Formal.ofCoords_coordinates
#print axioms Brent.Paper2.Formal.constantCoeff_eqAt
#print axioms Brent.Paper2.Formal.coeff_eqAt
#print axioms Brent.Paper2.Formal.freeEmb
#print axioms Brent.Paper2.Formal.newCoord
#print axioms Brent.Paper2.Formal.newCoord_col
#print axioms Brent.Paper2.Formal.newCoord_free
#print axioms Brent.Paper2.Formal.constantCoeff_newCoord
#print axioms Brent.Paper2.Formal.splitEquiv'
#print axioms Brent.Paper2.Formal.splitEquiv'_inl
#print axioms Brent.Paper2.Formal.splitEquiv'_inr
#print axioms Brent.Paper2.Formal.minorAt
#print axioms Brent.Paper2.Formal.isUnit_linear_of_unit
#print axioms Brent.Paper2.Formal.newCoord_bijective_of_unit
#print axioms Brent.Paper2.Formal.isUnit_linear
#print axioms Brent.Paper2.Formal.newCoord_bijective
#print axioms Brent.Paper2.Formal.hasSubst_newCoord
#print axioms Brent.Paper2.Formal.freeMap
#print axioms Brent.Paper2.Formal.range_freeEmb_compl
#print axioms Brent.Paper2.Formal.freeMap_surjective
#print axioms Brent.Paper2.Formal.freeMap_bijective
#print axioms Brent.Paper2.Formal.AhatAt
#print axioms Brent.Paper2.Formal.Free

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : List Name := [
    `Brent.Formal.BaseChange,
    `Brent.Formal.SeriesJet,
    `Brent.Paper2.Formal.SmoothPoint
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
    throwError "No formal coordinate declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Formal coordinate axiom audit passed for {declarations.size} declarations."
