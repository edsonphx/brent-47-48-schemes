import Brent.Paper2.Spectral.GraphOperators
import Brent.Paper2.Spectral.ProjectorReduction
import Lean.Util.CollectAxioms

/-! Focused transitive trust audit for the spectral graph chart, exact Riccati
identities, matrix polynomial calculus, eigenframe construction, and ordered
projector reduction. All chart, separation, unit, and reduction hypotheses
remain explicit. This audit does not assert physical receiving compatibility
or the unconditional DPS48 dimension theorem.
-/

#check @Brent.Paper2.Spectral.InvariantGraph.chart
#check @Brent.Paper2.Spectral.graph_spectral
#check @Brent.Paper2.Spectral.GraphTransport.transform_invariant
#check @Brent.Paper2.Spectral.GraphTransport.inverse_chart_recover
#check @Brent.Paper2.Spectral.GraphOperators.S_graph
#check @Brent.Paper2.Spectral.GraphOperators.grading_inverse
#check @Brent.Paper2.Spectral.MatrixPolynomial.map_aeval
#check @Brent.Paper2.Spectral.ProjectorReduction.reduces_to_ordered
#check @Brent.Paper2.Spectral.Eigenframe.basis_isUnit_of_reduction
#check @Brent.Paper2.Spectral.Eigenframe.diagonalize_basis

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations : List Name := [
    ``over,
    ``Brent.Paper2.Spectral.InvariantGraph.Joint,
    ``Brent.Paper2.Spectral.InvariantGraph.Side,
    ``Brent.Paper2.Spectral.InvariantGraph.Index,
    ``Brent.Paper2.Spectral.InvariantGraph.Coeff,
    ``Brent.Paper2.Spectral.InvariantGraph.scalarMatrix,
    ``Brent.Paper2.Spectral.InvariantGraph.intertwines,
    ``Brent.Paper2.Spectral.InvariantGraph.splitMatrix,
    ``Brent.Paper2.Spectral.InvariantGraph.restrictMatrix,
    ``Brent.Paper2.Spectral.InvariantGraph.restrict_split,
    ``Brent.Paper2.Spectral.InvariantGraph.split_intertwines,
    ``Brent.Paper2.Spectral.InvariantGraph.separated,
    ``Brent.Paper2.Spectral.InvariantGraph.entry_zero_of_separation,
    ``Brent.Paper2.Spectral.InvariantGraph.split_of_intertwines,
    ``Brent.Paper2.Spectral.InvariantGraph.chart,
    ``Brent.Paper2.Spectral.InvariantGraph.chartWithScalars,
    ``Brent.Paper2.Spectral.InvariantGraph.coordinate_count,
    ``Brent.Paper2.Spectral.InvariantGraph.graphInvariant,
    ``Brent.Paper2.Spectral.InvariantGraph.graphInvariant_of_intertwines,
    ``Brent.Paper2.Spectral.InvariantGraph.map_splitMatrix,
    ``Brent.Paper2.Spectral.reverse_linear,
    ``Brent.Paper2.Spectral.both_riccati_products,
    ``Brent.Paper2.Spectral.transfer_from_two_values,
    ``Brent.Paper2.Spectral.graph_spectral,
    ``Brent.Paper2.Spectral.GraphTransport.B,
    ``Brent.Paper2.Spectral.GraphTransport.col,
    ``Brent.Paper2.Spectral.GraphTransport.top,
    ``Brent.Paper2.Spectral.GraphTransport.bottom,
    ``Brent.Paper2.Spectral.GraphTransport.invariant,
    ``Brent.Paper2.Spectral.GraphTransport.block_eta,
    ``Brent.Paper2.Spectral.GraphTransport.frame_col,
    ``Brent.Paper2.Spectral.GraphTransport.col_diag,
    ``Brent.Paper2.Spectral.GraphTransport.diag_col,
    ``Brent.Paper2.Spectral.GraphTransport.inv_iff_col,
    ``Brent.Paper2.Spectral.GraphTransport.transform,
    ``Brent.Paper2.Spectral.GraphTransport.transform_mul,
    ``Brent.Paper2.Spectral.GraphTransport.transform_col,
    ``Brent.Paper2.Spectral.GraphTransport.transform_invariant,
    ``Brent.Paper2.Spectral.GraphTransport.inverse_chart,
    ``Brent.Paper2.Spectral.GraphTransport.inverse_chart_recover,
    ``Brent.Paper2.Spectral.MatrixPolynomial.map_aeval,
    ``Brent.Paper2.Spectral.MatrixPolynomial.conjugation,
    ``Brent.Paper2.Spectral.MatrixPolynomial.conjugation_scalar,
    ``Brent.Paper2.Spectral.MatrixPolynomial.conjugation_aeval,
    ``Brent.Paper2.Spectral.MatrixPolynomial.aeval_diagonal,
    ``Brent.Paper2.Spectral.MatrixPolynomial.aeval_of_diagonalization,
    ``Brent.Paper2.Spectral.Eigenframe.basis,
    ``Brent.Paper2.Spectral.Eigenframe.basis_eigen,
    ``Brent.Paper2.Spectral.Eigenframe.marked_projector_column,
    ``Brent.Paper2.Spectral.Eigenframe.basis_at_mark,
    ``Brent.Paper2.Spectral.Eigenframe.map_basis,
    ``Brent.Paper2.Spectral.Eigenframe.basis_reduction,
    ``Brent.Paper2.Spectral.Eigenframe.basis_isUnit_of_reduction,
    ``Brent.Paper2.Spectral.Eigenframe.diagonalize_basis,
    ``Brent.Paper2.Spectral.ProjectorReduction.map_omitted,
    ``Brent.Paper2.Spectral.ProjectorReduction.map_normalized,
    ``Brent.Paper2.Spectral.ProjectorReduction.denominator_reduces,
    ``Brent.Paper2.Spectral.ProjectorReduction.reduces_to_ordered,
    ``Brent.Paper2.Spectral.GraphOperators.S,
    ``Brent.Paper2.Spectral.GraphOperators.J,
    ``Brent.Paper2.Spectral.GraphOperators.J_square,
    ``Brent.Paper2.Spectral.GraphOperators.S_square,
    ``Brent.Paper2.Spectral.GraphOperators.commute_SJ,
    ``Brent.Paper2.Spectral.GraphOperators.J_graph,
    ``Brent.Paper2.Spectral.GraphOperators.S_graph,
    ``Brent.Paper2.Spectral.GraphOperators.grading_inverse
  ]
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Spectral graph reduction audit passed for {declarations.length} declarations."

-- Brent.Paper2.Spectral.InvariantGraph
#print axioms over
#print axioms Brent.Paper2.Spectral.InvariantGraph.Joint
#print axioms Brent.Paper2.Spectral.InvariantGraph.Side
#print axioms Brent.Paper2.Spectral.InvariantGraph.Index
#print axioms Brent.Paper2.Spectral.InvariantGraph.Coeff
#print axioms Brent.Paper2.Spectral.InvariantGraph.scalarMatrix
#print axioms Brent.Paper2.Spectral.InvariantGraph.intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.splitMatrix
#print axioms Brent.Paper2.Spectral.InvariantGraph.restrictMatrix
#print axioms Brent.Paper2.Spectral.InvariantGraph.restrict_split
#print axioms Brent.Paper2.Spectral.InvariantGraph.split_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.separated
#print axioms Brent.Paper2.Spectral.InvariantGraph.entry_zero_of_separation
#print axioms Brent.Paper2.Spectral.InvariantGraph.split_of_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.chart
#print axioms Brent.Paper2.Spectral.InvariantGraph.chartWithScalars
#print axioms Brent.Paper2.Spectral.InvariantGraph.coordinate_count
#print axioms Brent.Paper2.Spectral.InvariantGraph.graphInvariant
#print axioms Brent.Paper2.Spectral.InvariantGraph.graphInvariant_of_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.map_splitMatrix

-- Brent.Paper2.Spectral.RiccatiExact
#print axioms Brent.Paper2.Spectral.reverse_linear
#print axioms Brent.Paper2.Spectral.both_riccati_products
#print axioms Brent.Paper2.Spectral.transfer_from_two_values
#print axioms Brent.Paper2.Spectral.graph_spectral

-- Brent.Paper2.Spectral.GraphTransport
#print axioms Brent.Paper2.Spectral.GraphTransport.B
#print axioms Brent.Paper2.Spectral.GraphTransport.col
#print axioms Brent.Paper2.Spectral.GraphTransport.top
#print axioms Brent.Paper2.Spectral.GraphTransport.bottom
#print axioms Brent.Paper2.Spectral.GraphTransport.invariant
#print axioms Brent.Paper2.Spectral.GraphTransport.block_eta
#print axioms Brent.Paper2.Spectral.GraphTransport.frame_col
#print axioms Brent.Paper2.Spectral.GraphTransport.col_diag
#print axioms Brent.Paper2.Spectral.GraphTransport.diag_col
#print axioms Brent.Paper2.Spectral.GraphTransport.inv_iff_col
#print axioms Brent.Paper2.Spectral.GraphTransport.transform
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_mul
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_col
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_invariant
#print axioms Brent.Paper2.Spectral.GraphTransport.inverse_chart
#print axioms Brent.Paper2.Spectral.GraphTransport.inverse_chart_recover

-- Brent.Paper2.Spectral.MatrixPolynomial
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.map_aeval
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.conjugation
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.conjugation_scalar
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.conjugation_aeval
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.aeval_diagonal
#print axioms Brent.Paper2.Spectral.MatrixPolynomial.aeval_of_diagonalization

-- Brent.Paper2.Spectral.Eigenframe
#print axioms Brent.Paper2.Spectral.Eigenframe.basis
#print axioms Brent.Paper2.Spectral.Eigenframe.basis_eigen
#print axioms Brent.Paper2.Spectral.Eigenframe.marked_projector_column
#print axioms Brent.Paper2.Spectral.Eigenframe.basis_at_mark
#print axioms Brent.Paper2.Spectral.Eigenframe.map_basis
#print axioms Brent.Paper2.Spectral.Eigenframe.basis_reduction
#print axioms Brent.Paper2.Spectral.Eigenframe.basis_isUnit_of_reduction
#print axioms Brent.Paper2.Spectral.Eigenframe.diagonalize_basis

-- Brent.Paper2.Spectral.ProjectorReduction
#print axioms Brent.Paper2.Spectral.ProjectorReduction.map_omitted
#print axioms Brent.Paper2.Spectral.ProjectorReduction.map_normalized
#print axioms Brent.Paper2.Spectral.ProjectorReduction.denominator_reduces
#print axioms Brent.Paper2.Spectral.ProjectorReduction.reduces_to_ordered

-- Brent.Paper2.Spectral.GraphOperators
#print axioms Brent.Paper2.Spectral.GraphOperators.S
#print axioms Brent.Paper2.Spectral.GraphOperators.J
#print axioms Brent.Paper2.Spectral.GraphOperators.J_square
#print axioms Brent.Paper2.Spectral.GraphOperators.S_square
#print axioms Brent.Paper2.Spectral.GraphOperators.commute_SJ
#print axioms Brent.Paper2.Spectral.GraphOperators.J_graph
#print axioms Brent.Paper2.Spectral.GraphOperators.S_graph
#print axioms Brent.Paper2.Spectral.GraphOperators.grading_inverse
