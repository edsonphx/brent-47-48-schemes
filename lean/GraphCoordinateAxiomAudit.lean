import Brent.Paper2.GraphScalarCoordinates
import Brent.Paper2.Nonlinear.MatrixTwoByTwo
import Brent.Paper2.GraphMatrixCoordinates
import Brent.Paper2.ActualGraph
import Brent.Paper2.MarkedGraph
import Lean.Util.CollectAxioms

/-! Transitive axiom checks for scalar graph coordinates, two-dimensional
matrix operations, and the existing generic and marked graph identities.

The module selection includes private declarations and generated helpers.
The explicit receipts cover every public declaration in the five modules. -/

#check Brent.Paper2.ActualGraph.q
#check Brent.Paper2.ActualGraph.κbase
#check Brent.Paper2.ActualGraph.pencil
#check Brent.Paper2.ActualGraph.g1
#check Brent.Paper2.ActualGraph.g0
#check Brent.Paper2.ActualGraph.cgraph
#check Brent.Paper2.Nonlinear.Receiving.M2
#check Brent.Paper2.Nonlinear.Receiving.adj
#check Brent.Paper2.Nonlinear.Receiving.det
#check Brent.Paper2.Nonlinear.Receiving.tr
#check Brent.Paper2.MarkedGraph.rawP
#check Brent.Paper2.MarkedGraph.rawQ
#check Brent.Paper2.MarkedGraph.had
#check Brent.Paper2.Nonlinear.Receiving.graphY
#check Brent.Paper2.ActualGraph.ydisc
#check Brent.Paper2.ActualGraph.delta
#check Brent.Paper2.ActualGraph.discriminant_identity
#check Brent.Paper2.ActualGraph.graph_relation
#check Brent.Paper2.ActualGraph.discriminant_on_graph
#check Brent.Paper2.ActualGraph.recover_y
#check Brent.Paper2.ActualGraph.regZ
#check Brent.Paper2.ActualGraph.regG1
#check Brent.Paper2.ActualGraph.regG0
#check Brent.Paper2.ActualGraph.regC
#check Brent.Paper2.ActualGraph.reciprocal_g1
#check Brent.Paper2.ActualGraph.reciprocal_g0
#check Brent.Paper2.ActualGraph.reciprocal_c
#check Brent.Paper2.ActualGraph.rawBase
#check Brent.Paper2.ActualGraph.marked_denominator
#check Brent.Paper2.ActualGraph.marked_c
#check Brent.Paper2.ActualGraph.marked_base
#check Brent.Paper2.ActualGraph.relative_c
#check Brent.Paper2.ActualGraph.relative_g1_ne
#check Brent.Paper2.ActualGraph.reflDen
#check Brent.Paper2.ActualGraph.reflA
#check Brent.Paper2.ActualGraph.reflB
#check Brent.Paper2.ActualGraph.evenV
#check Brent.Paper2.ActualGraph.evenW
#check Brent.Paper2.ActualGraph.even_inverse
#check Brent.Paper2.ActualGraph.evenW_det
#check Brent.Paper2.ActualGraph.reflKappa
#check Brent.Paper2.ActualGraph.odd_scalar_coeffs
#check Brent.Paper2.ActualGraph.odd_reflection
#check Brent.Paper2.MarkedGraph.rawEven
#check Brent.Paper2.MarkedGraph.rawOdd
#check Brent.Paper2.MarkedGraph.entry00
#check Brent.Paper2.MarkedGraph.entry01
#check Brent.Paper2.MarkedGraph.entry10
#check Brent.Paper2.MarkedGraph.entry11
#check Brent.Paper2.MarkedGraph.regularEven
#check Brent.Paper2.MarkedGraph.regularOdd
#check Brent.Paper2.MarkedGraph.even_eq
#check Brent.Paper2.MarkedGraph.odd_eq
#check Brent.Paper2.MarkedGraph.even_reciprocal
#check Brent.Paper2.MarkedGraph.marked_units
#check Brent.Paper2.MarkedGraph.marked_even
#check Brent.Paper2.MarkedGraph.marked_odd
#check Brent.Paper2.MarkedGraph.marked_det_even
#check Brent.Paper2.MarkedGraph.marked_det_odd

#print axioms Brent.Paper2.ActualGraph.q
#print axioms Brent.Paper2.ActualGraph.κbase
#print axioms Brent.Paper2.ActualGraph.pencil
#print axioms Brent.Paper2.ActualGraph.g1
#print axioms Brent.Paper2.ActualGraph.g0
#print axioms Brent.Paper2.ActualGraph.cgraph
#print axioms Brent.Paper2.Nonlinear.Receiving.M2
#print axioms Brent.Paper2.Nonlinear.Receiving.adj
#print axioms Brent.Paper2.Nonlinear.Receiving.det
#print axioms Brent.Paper2.Nonlinear.Receiving.tr
#print axioms Brent.Paper2.MarkedGraph.rawP
#print axioms Brent.Paper2.MarkedGraph.rawQ
#print axioms Brent.Paper2.MarkedGraph.had
#print axioms Brent.Paper2.Nonlinear.Receiving.graphY
#print axioms Brent.Paper2.ActualGraph.ydisc
#print axioms Brent.Paper2.ActualGraph.delta
#print axioms Brent.Paper2.ActualGraph.discriminant_identity
#print axioms Brent.Paper2.ActualGraph.graph_relation
#print axioms Brent.Paper2.ActualGraph.discriminant_on_graph
#print axioms Brent.Paper2.ActualGraph.recover_y
#print axioms Brent.Paper2.ActualGraph.regZ
#print axioms Brent.Paper2.ActualGraph.regG1
#print axioms Brent.Paper2.ActualGraph.regG0
#print axioms Brent.Paper2.ActualGraph.regC
#print axioms Brent.Paper2.ActualGraph.reciprocal_g1
#print axioms Brent.Paper2.ActualGraph.reciprocal_g0
#print axioms Brent.Paper2.ActualGraph.reciprocal_c
#print axioms Brent.Paper2.ActualGraph.rawBase
#print axioms Brent.Paper2.ActualGraph.marked_denominator
#print axioms Brent.Paper2.ActualGraph.marked_c
#print axioms Brent.Paper2.ActualGraph.marked_base
#print axioms Brent.Paper2.ActualGraph.relative_c
#print axioms Brent.Paper2.ActualGraph.relative_g1_ne
#print axioms Brent.Paper2.ActualGraph.reflDen
#print axioms Brent.Paper2.ActualGraph.reflA
#print axioms Brent.Paper2.ActualGraph.reflB
#print axioms Brent.Paper2.ActualGraph.evenV
#print axioms Brent.Paper2.ActualGraph.evenW
#print axioms Brent.Paper2.ActualGraph.even_inverse
#print axioms Brent.Paper2.ActualGraph.evenW_det
#print axioms Brent.Paper2.ActualGraph.reflKappa
#print axioms Brent.Paper2.ActualGraph.odd_scalar_coeffs
#print axioms Brent.Paper2.ActualGraph.odd_reflection
#print axioms Brent.Paper2.MarkedGraph.rawEven
#print axioms Brent.Paper2.MarkedGraph.rawOdd
#print axioms Brent.Paper2.MarkedGraph.entry00
#print axioms Brent.Paper2.MarkedGraph.entry01
#print axioms Brent.Paper2.MarkedGraph.entry10
#print axioms Brent.Paper2.MarkedGraph.entry11
#print axioms Brent.Paper2.MarkedGraph.regularEven
#print axioms Brent.Paper2.MarkedGraph.regularOdd
#print axioms Brent.Paper2.MarkedGraph.even_eq
#print axioms Brent.Paper2.MarkedGraph.odd_eq
#print axioms Brent.Paper2.MarkedGraph.even_reciprocal
#print axioms Brent.Paper2.MarkedGraph.marked_units
#print axioms Brent.Paper2.MarkedGraph.marked_even
#print axioms Brent.Paper2.MarkedGraph.marked_odd
#print axioms Brent.Paper2.MarkedGraph.marked_det_even
#print axioms Brent.Paper2.MarkedGraph.marked_det_odd

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : List Name := [
    `Brent.Paper2.GraphScalarCoordinates,
    `Brent.Paper2.Nonlinear.MatrixTwoByTwo,
    `Brent.Paper2.GraphMatrixCoordinates,
    `Brent.Paper2.ActualGraph,
    `Brent.Paper2.MarkedGraph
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
    throwError "No graph coordinate declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Graph coordinate axiom audit passed for {declarations.size} declarations."
