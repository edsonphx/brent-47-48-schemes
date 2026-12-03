import Brent.Paper2.Residual.ActualAnchorVertical
import Brent.Paper2.Residual.QuadricAnchor
import Brent.Paper2.Residual.GraphAnchor
import Lean.Util.CollectAxioms

/-! Kernel trust audit for the fixed modular vertical, quadric, and graph certificates.

The public interfaces retain the stated matrices over ZMod 3943 and the exact
finite checks. Graph calculations use the two coefficients of the free quadratic
algebra. Characteristic-zero binding and generic compatibility remain separate
obligations. The module selection also covers local instances and generated
auxiliary declarations.
-/

#check @Brent.Paper2.Residual.ActualAnchor.verticalRows
#check @Brent.Paper2.Residual.ActualAnchor.verticalMinorF
#check @Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod
#check @Brent.Paper2.Residual.ActualAnchor.cubic_b_partial_mod
#check @Brent.Paper2.Residual.ActualAnchor.baseModuliMinorQ
#check @Brent.Paper2.Residual.ActualAnchor.base_moduli_minor
#check @Brent.Paper2.Residual.ActualAnchor.base_moduli_residue
#check @Brent.Paper2.Residual.ActualAnchor.joint_minor_mod
#check @Brent.Paper2.Residual.ActualAnchor.quadIndex
#check @Brent.Paper2.Residual.ActualAnchor.quadWords
#check @Brent.Paper2.Residual.ActualAnchor.transferWords
#check @Brent.Paper2.Residual.ActualAnchor.quadMatrix
#check @Brent.Paper2.Residual.ActualAnchor.quadRhs
#check @Brent.Paper2.Residual.ActualAnchor.quadRows
#check @Brent.Paper2.Residual.ActualAnchor.quadCoeff
#check @Brent.Paper2.Residual.ActualAnchor.quadMinor
#check @Brent.Paper2.Residual.ActualAnchor.quad_checks
#check @Brent.Paper2.Residual.ActualAnchor.quad_inverse
#check @Brent.Paper2.Residual.ActualAnchor.quad_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.eta
#check @Brent.Paper2.Residual.ActualAnchor.delta
#check @Brent.Paper2.Residual.ActualAnchor.kappa
#check @Brent.Paper2.Residual.ActualAnchor.chi
#check @Brent.Paper2.Residual.ActualAnchor.quad_units
#check @Brent.Paper2.Residual.ActualAnchor.PairM
#check @Brent.Paper2.Residual.ActualAnchor.plus
#check @Brent.Paper2.Residual.ActualAnchor.minus
#check @Brent.Paper2.Residual.ActualAnchor.scale
#check @Brent.Paper2.Residual.ActualAnchor.times
#check @Brent.Paper2.Residual.ActualAnchor.liftM
#check @Brent.Paper2.Residual.ActualAnchor.zeroPair
#check @Brent.Paper2.Residual.ActualAnchor.tracePair
#check @Brent.Paper2.Residual.ActualAnchor.grading
#check @Brent.Paper2.Residual.ActualAnchor.graphT
#check @Brent.Paper2.Residual.ActualAnchor.graphUm
#check @Brent.Paper2.Residual.ActualAnchor.graphUp
#check @Brent.Paper2.Residual.ActualAnchor.graphFirst
#check @Brent.Paper2.Residual.ActualAnchor.graphSecond
#check @Brent.Paper2.Residual.ActualAnchor.restrictS
#check @Brent.Paper2.Residual.ActualAnchor.restrictJ
#check @Brent.Paper2.Residual.ActualAnchor.invariant_graph_checks
#check @Brent.Paper2.Residual.ActualAnchor.graph_trace_checks
#check @Brent.Paper2.Residual.ActualAnchor.targetMinor
#check @Brent.Paper2.Residual.ActualAnchor.target_minor_values
#check @Brent.Paper2.Residual.ActualAnchor.target_minor_nonzero
#check @Brent.Paper2.Residual.ActualAnchor.targetCoefficient
#check @Brent.Paper2.Residual.ActualAnchor.target_word_checks

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : List Name := [
    `Brent.Paper2.Residual.ActualAnchorVertical,
    `Brent.Paper2.Residual.QuadricAnchor,
    `Brent.Paper2.Residual.GraphAnchor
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
    throwError "No anchor geometry declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Anchor geometry axiom audit passed for {declarations.size} declarations."

#print axioms Brent.Paper2.Residual.ActualAnchor.verticalRows
#print axioms Brent.Paper2.Residual.ActualAnchor.verticalMinorF
#print axioms Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.cubic_b_partial_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.baseModuliMinorQ
#print axioms Brent.Paper2.Residual.ActualAnchor.base_moduli_minor
#print axioms Brent.Paper2.Residual.ActualAnchor.base_moduli_residue
#print axioms Brent.Paper2.Residual.ActualAnchor.joint_minor_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.quadIndex
#print axioms Brent.Paper2.Residual.ActualAnchor.quadWords
#print axioms Brent.Paper2.Residual.ActualAnchor.transferWords
#print axioms Brent.Paper2.Residual.ActualAnchor.quadMatrix
#print axioms Brent.Paper2.Residual.ActualAnchor.quadRhs
#print axioms Brent.Paper2.Residual.ActualAnchor.quadRows
#print axioms Brent.Paper2.Residual.ActualAnchor.quadCoeff
#print axioms Brent.Paper2.Residual.ActualAnchor.quadMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_inverse
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.eta
#print axioms Brent.Paper2.Residual.ActualAnchor.delta
#print axioms Brent.Paper2.Residual.ActualAnchor.kappa
#print axioms Brent.Paper2.Residual.ActualAnchor.chi
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_units
#print axioms Brent.Paper2.Residual.ActualAnchor.PairM
#print axioms Brent.Paper2.Residual.ActualAnchor.plus
#print axioms Brent.Paper2.Residual.ActualAnchor.minus
#print axioms Brent.Paper2.Residual.ActualAnchor.scale
#print axioms Brent.Paper2.Residual.ActualAnchor.times
#print axioms Brent.Paper2.Residual.ActualAnchor.liftM
#print axioms Brent.Paper2.Residual.ActualAnchor.zeroPair
#print axioms Brent.Paper2.Residual.ActualAnchor.tracePair
#print axioms Brent.Paper2.Residual.ActualAnchor.grading
#print axioms Brent.Paper2.Residual.ActualAnchor.graphT
#print axioms Brent.Paper2.Residual.ActualAnchor.graphUm
#print axioms Brent.Paper2.Residual.ActualAnchor.graphUp
#print axioms Brent.Paper2.Residual.ActualAnchor.graphFirst
#print axioms Brent.Paper2.Residual.ActualAnchor.graphSecond
#print axioms Brent.Paper2.Residual.ActualAnchor.restrictS
#print axioms Brent.Paper2.Residual.ActualAnchor.restrictJ
#print axioms Brent.Paper2.Residual.ActualAnchor.invariant_graph_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.graph_trace_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.targetMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.target_minor_values
#print axioms Brent.Paper2.Residual.ActualAnchor.target_minor_nonzero
#print axioms Brent.Paper2.Residual.ActualAnchor.targetCoefficient
#print axioms Brent.Paper2.Residual.ActualAnchor.target_word_checks
