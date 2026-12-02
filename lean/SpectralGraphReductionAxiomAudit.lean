import Brent.Paper2.Spectral.GraphOperators
import Brent.Paper2.Spectral.ProjectorReduction
import Brent.Paper2.Spectral.CompleteEigenframe
import Brent.Paper2.Spectral.GraphComplement
import Brent.Paper2.Spectral.TransferJacobian
import Lean.Util.CollectAxioms

/-! Focused transitive trust audit for the spectral graph chart, exact Riccati
identities, matrix polynomial calculus, ordered projector reduction, formal
root lifting, complete eigenframes, and joint-projector graph transport.
All chart, separation, unit, reduction, and characteristic hypotheses remain
explicit. This audit does not assert physical receiving compatibility or the
unconditional DPS48 dimension theorem.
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
#check @Brent.Paper2.Spectral.SquareZeroTaylor.eval_taylor
#check @Brent.Paper2.Spectral.HenselStep.existsUnique_lift
#check @Brent.Paper2.Spectral.AdicNewton.advance
#check @Brent.Paper2.Spectral.AdicRoot.lift_simple_root
#check @Brent.Paper2.Spectral.OrderedRootLift.lift_ordered
#check @Brent.Paper2.Spectral.CharpolyLift.lift_charpoly
#check @Brent.Paper2.Spectral.CompleteEigenframe.exists_frame
#check @Brent.Paper2.Spectral.JointProjectors.lift_square_root
#check @Brent.Paper2.Spectral.JointProjectors.projected_unit
#check @Brent.Paper2.Spectral.ProjectorTransport.transport_unit
#check @Brent.Paper2.Spectral.ProjectorTransport.move_joint_graph
#check @Brent.Paper2.Spectral.GraphComplement.split_projector
#check @Brent.Paper2.Spectral.GraphComplement.intertwiner_retract
#check @Brent.Paper2.Spectral.TransferJacobian.second_expansion

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations : List Name := [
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
    ``Brent.Paper2.Spectral.GraphOperators.grading_inverse,
    ``Brent.Paper2.Spectral.SquareZeroTaylor.pow_succ_taylor,
    ``Brent.Paper2.Spectral.SquareZeroTaylor.pow_taylor,
    ``Brent.Paper2.Spectral.SquareZeroTaylor.eval_taylor,
    ``Brent.Paper2.Spectral.HenselStep.correction,
    ``Brent.Paper2.Spectral.HenselStep.correction_square,
    ``Brent.Paper2.Spectral.HenselStep.eval_corrected,
    ``Brent.Paper2.Spectral.HenselStep.correction_mem,
    ``Brent.Paper2.Spectral.HenselStep.existsUnique_lift,
    ``Brent.Paper2.Spectral.PolynomialCongruence.eval_sub_mem,
    ``Brent.Paper2.Spectral.PolynomialCongruence.eval_taylor_mod,
    ``Brent.Paper2.Spectral.PolynomialCongruence.corrected_mem,
    ``Brent.Paper2.Spectral.AdicNewton.Series,
    ``Brent.Paper2.Spectral.AdicNewton.constant_of_mem_pow,
    ``Brent.Paper2.Spectral.AdicNewton.derivative_constant,
    ``Brent.Paper2.Spectral.AdicNewton.derivative_isUnit,
    ``Brent.Paper2.Spectral.AdicNewton.Approx,
    ``Brent.Paper2.Spectral.AdicNewton.Approx.mk,
    ``Brent.Paper2.Spectral.AdicNewton.Approx.val,
    ``Brent.Paper2.Spectral.AdicNewton.Approx.marked,
    ``Brent.Paper2.Spectral.AdicNewton.Approx.residual,
    ``Brent.Paper2.Spectral.AdicNewton.advance,
    ``Brent.Paper2.Spectral.AdicNewton.advance_difference,
    ``Brent.Paper2.Spectral.AdicNewton.approximations,
    ``Brent.Paper2.Spectral.AdicRoot.zero_of_all_powers,
    ``Brent.Paper2.Spectral.AdicRoot.exists_root,
    ``Brent.Paper2.Spectral.AdicRoot.residual_mem_of_constant_zero,
    ``Brent.Paper2.Spectral.AdicRoot.lift_simple_root,
    ``Brent.Paper2.Spectral.OrderedRootLift.lift_ordered,
    ``Brent.Paper2.Spectral.CharpolyLift.marked_charpoly,
    ``Brent.Paper2.Spectral.CharpolyLift.lift_charpoly,
    ``Brent.Paper2.Spectral.CompleteEigenframe.exists_frame,
    ``Brent.Paper2.Spectral.JointProjectors.Label,
    ``Brent.Paper2.Spectral.JointProjectors.side,
    ``Brent.Paper2.Spectral.JointProjectors.P,
    ``Brent.Paper2.Spectral.JointProjectors.side_mul,
    ``Brent.Paper2.Spectral.JointProjectors.side_commute,
    ``Brent.Paper2.Spectral.JointProjectors.orthogonal,
    ``Brent.Paper2.Spectral.JointProjectors.side_sum,
    ``Brent.Paper2.Spectral.JointProjectors.complete,
    ``Brent.Paper2.Spectral.JointProjectors.positive,
    ``Brent.Paper2.Spectral.JointProjectors.positive_eigen,
    ``Brent.Paper2.Spectral.JointProjectors.positive_idempotent,
    ``Brent.Paper2.Spectral.JointProjectors.side_eigen,
    ``Brent.Paper2.Spectral.JointProjectors.positive_commute,
    ``Brent.Paper2.Spectral.JointProjectors.projectedFrame,
    ``Brent.Paper2.Spectral.JointProjectors.projected_eigen,
    ``Brent.Paper2.Spectral.JointProjectors.projected_reduction,
    ``Brent.Paper2.Spectral.JointProjectors.projected_unit,
    ``Brent.Paper2.Spectral.JointProjectors.lift_square_root,
    ``Brent.Paper2.Spectral.ProjectorTransport.transport,
    ``Brent.Paper2.Spectral.ProjectorTransport.left_projector,
    ``Brent.Paper2.Spectral.ProjectorTransport.right_projector,
    ``Brent.Paper2.Spectral.ProjectorTransport.intertwines,
    ``Brent.Paper2.Spectral.ProjectorTransport.transport_self,
    ``Brent.Paper2.Spectral.ProjectorTransport.Mat,
    ``Brent.Paper2.Spectral.ProjectorTransport.operator_intertwines,
    ``Brent.Paper2.Spectral.ProjectorTransport.weighted,
    ``Brent.Paper2.Spectral.ProjectorTransport.weighted_right,
    ``Brent.Paper2.Spectral.ProjectorTransport.moving_operator,
    ``Brent.Paper2.Spectral.ProjectorTransport.PS,
    ``Brent.Paper2.Spectral.ProjectorTransport.constMatrix,
    ``Brent.Paper2.Spectral.ProjectorTransport.constMatrix_mark,
    ``Brent.Paper2.Spectral.ProjectorTransport.reduction,
    ``Brent.Paper2.Spectral.ProjectorTransport.transport_unit,
    ``Brent.Paper2.Spectral.ProjectorTransport.move_invariant,
    ``Brent.Paper2.Spectral.ProjectorTransport.move_joint_graph,
    ``Brent.Paper2.Spectral.GraphComplement.shear,
    ``Brent.Paper2.Spectral.GraphComplement.unshear,
    ``Brent.Paper2.Spectral.GraphComplement.unshear_shear,
    ``Brent.Paper2.Spectral.GraphComplement.shear_unshear,
    ``Brent.Paper2.Spectral.GraphComplement.shear_triangular,
    ``Brent.Paper2.Spectral.GraphComplement.averaging,
    ``Brent.Paper2.Spectral.GraphComplement.averaging_commutes,
    ``Brent.Paper2.Spectral.GraphComplement.offset,
    ``Brent.Paper2.Spectral.GraphComplement.averaging_shape,
    ``Brent.Paper2.Spectral.GraphComplement.splitFrame,
    ``Brent.Paper2.Spectral.GraphComplement.splitInverse,
    ``Brent.Paper2.Spectral.GraphComplement.split_left,
    ``Brent.Paper2.Spectral.GraphComplement.split_right,
    ``Brent.Paper2.Spectral.GraphComplement.split_projector,
    ``Brent.Paper2.Spectral.GraphComplement.intertwiner,
    ``Brent.Paper2.Spectral.GraphComplement.intertwiner_relation,
    ``Brent.Paper2.Spectral.GraphComplement.intertwiner_retract,
    ``Brent.Paper2.Spectral.GraphComplement.invariant_intertwiner,
    ``Brent.Paper2.Spectral.TransferJacobian.I,
    ``Brent.Paper2.Spectral.TransferJacobian.M,
    ``Brent.Paper2.Spectral.TransferJacobian.dfirst,
    ``Brent.Paper2.Spectral.TransferJacobian.dsecond,
    ``Brent.Paper2.Spectral.TransferJacobian.first_expansion,
    ``Brent.Paper2.Spectral.TransferJacobian.second_expansion,
    ``Brent.Paper2.Spectral.TransferJacobian.row,
    ``Brent.Paper2.Spectral.TransferJacobian.col,
    ``Brent.Paper2.Spectral.TransferJacobian.elementary,
    ``Brent.Paper2.Spectral.TransferJacobian.jac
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

-- Brent.Paper2.Spectral.SquareZeroTaylor
#print axioms Brent.Paper2.Spectral.SquareZeroTaylor.pow_succ_taylor
#print axioms Brent.Paper2.Spectral.SquareZeroTaylor.pow_taylor
#print axioms Brent.Paper2.Spectral.SquareZeroTaylor.eval_taylor

-- Brent.Paper2.Spectral.HenselStep
#print axioms Brent.Paper2.Spectral.HenselStep.correction
#print axioms Brent.Paper2.Spectral.HenselStep.correction_square
#print axioms Brent.Paper2.Spectral.HenselStep.eval_corrected
#print axioms Brent.Paper2.Spectral.HenselStep.correction_mem
#print axioms Brent.Paper2.Spectral.HenselStep.existsUnique_lift

-- Brent.Paper2.Spectral.PolynomialCongruence
#print axioms Brent.Paper2.Spectral.PolynomialCongruence.eval_sub_mem
#print axioms Brent.Paper2.Spectral.PolynomialCongruence.eval_taylor_mod
#print axioms Brent.Paper2.Spectral.PolynomialCongruence.corrected_mem

-- Brent.Paper2.Spectral.AdicNewton
#print axioms Brent.Paper2.Spectral.AdicNewton.Series
#print axioms Brent.Paper2.Spectral.AdicNewton.constant_of_mem_pow
#print axioms Brent.Paper2.Spectral.AdicNewton.derivative_constant
#print axioms Brent.Paper2.Spectral.AdicNewton.derivative_isUnit
#print axioms Brent.Paper2.Spectral.AdicNewton.Approx
#print axioms Brent.Paper2.Spectral.AdicNewton.Approx.mk
#print axioms Brent.Paper2.Spectral.AdicNewton.Approx.val
#print axioms Brent.Paper2.Spectral.AdicNewton.Approx.marked
#print axioms Brent.Paper2.Spectral.AdicNewton.Approx.residual
#print axioms Brent.Paper2.Spectral.AdicNewton.advance
#print axioms Brent.Paper2.Spectral.AdicNewton.advance_difference
#print axioms Brent.Paper2.Spectral.AdicNewton.approximations

-- Brent.Paper2.Spectral.AdicRoot
#print axioms Brent.Paper2.Spectral.AdicRoot.zero_of_all_powers
#print axioms Brent.Paper2.Spectral.AdicRoot.exists_root
#print axioms Brent.Paper2.Spectral.AdicRoot.residual_mem_of_constant_zero
#print axioms Brent.Paper2.Spectral.AdicRoot.lift_simple_root

-- Brent.Paper2.Spectral.OrderedRootLift
#print axioms Brent.Paper2.Spectral.OrderedRootLift.lift_ordered

-- Brent.Paper2.Spectral.CharpolyLift
#print axioms Brent.Paper2.Spectral.CharpolyLift.marked_charpoly
#print axioms Brent.Paper2.Spectral.CharpolyLift.lift_charpoly

-- Brent.Paper2.Spectral.CompleteEigenframe
#print axioms Brent.Paper2.Spectral.CompleteEigenframe.exists_frame

-- Brent.Paper2.Spectral.JointProjectors
#print axioms Brent.Paper2.Spectral.JointProjectors.Label
#print axioms Brent.Paper2.Spectral.JointProjectors.side
#print axioms Brent.Paper2.Spectral.JointProjectors.P
#print axioms Brent.Paper2.Spectral.JointProjectors.side_mul
#print axioms Brent.Paper2.Spectral.JointProjectors.side_commute
#print axioms Brent.Paper2.Spectral.JointProjectors.orthogonal
#print axioms Brent.Paper2.Spectral.JointProjectors.side_sum
#print axioms Brent.Paper2.Spectral.JointProjectors.complete
#print axioms Brent.Paper2.Spectral.JointProjectors.positive
#print axioms Brent.Paper2.Spectral.JointProjectors.positive_eigen
#print axioms Brent.Paper2.Spectral.JointProjectors.positive_idempotent
#print axioms Brent.Paper2.Spectral.JointProjectors.side_eigen
#print axioms Brent.Paper2.Spectral.JointProjectors.positive_commute
#print axioms Brent.Paper2.Spectral.JointProjectors.projectedFrame
#print axioms Brent.Paper2.Spectral.JointProjectors.projected_eigen
#print axioms Brent.Paper2.Spectral.JointProjectors.projected_reduction
#print axioms Brent.Paper2.Spectral.JointProjectors.projected_unit
#print axioms Brent.Paper2.Spectral.JointProjectors.lift_square_root

-- Brent.Paper2.Spectral.ProjectorTransport
#print axioms Brent.Paper2.Spectral.ProjectorTransport.transport
#print axioms Brent.Paper2.Spectral.ProjectorTransport.left_projector
#print axioms Brent.Paper2.Spectral.ProjectorTransport.right_projector
#print axioms Brent.Paper2.Spectral.ProjectorTransport.intertwines
#print axioms Brent.Paper2.Spectral.ProjectorTransport.transport_self
#print axioms Brent.Paper2.Spectral.ProjectorTransport.Mat
#print axioms Brent.Paper2.Spectral.ProjectorTransport.operator_intertwines
#print axioms Brent.Paper2.Spectral.ProjectorTransport.weighted
#print axioms Brent.Paper2.Spectral.ProjectorTransport.weighted_right
#print axioms Brent.Paper2.Spectral.ProjectorTransport.moving_operator
#print axioms Brent.Paper2.Spectral.ProjectorTransport.PS
#print axioms Brent.Paper2.Spectral.ProjectorTransport.constMatrix
#print axioms Brent.Paper2.Spectral.ProjectorTransport.constMatrix_mark
#print axioms Brent.Paper2.Spectral.ProjectorTransport.reduction
#print axioms Brent.Paper2.Spectral.ProjectorTransport.transport_unit
#print axioms Brent.Paper2.Spectral.ProjectorTransport.move_invariant
#print axioms Brent.Paper2.Spectral.ProjectorTransport.move_joint_graph

-- Brent.Paper2.Spectral.GraphComplement
#print axioms Brent.Paper2.Spectral.GraphComplement.shear
#print axioms Brent.Paper2.Spectral.GraphComplement.unshear
#print axioms Brent.Paper2.Spectral.GraphComplement.unshear_shear
#print axioms Brent.Paper2.Spectral.GraphComplement.shear_unshear
#print axioms Brent.Paper2.Spectral.GraphComplement.shear_triangular
#print axioms Brent.Paper2.Spectral.GraphComplement.averaging
#print axioms Brent.Paper2.Spectral.GraphComplement.averaging_commutes
#print axioms Brent.Paper2.Spectral.GraphComplement.offset
#print axioms Brent.Paper2.Spectral.GraphComplement.averaging_shape
#print axioms Brent.Paper2.Spectral.GraphComplement.splitFrame
#print axioms Brent.Paper2.Spectral.GraphComplement.splitInverse
#print axioms Brent.Paper2.Spectral.GraphComplement.split_left
#print axioms Brent.Paper2.Spectral.GraphComplement.split_right
#print axioms Brent.Paper2.Spectral.GraphComplement.split_projector
#print axioms Brent.Paper2.Spectral.GraphComplement.intertwiner
#print axioms Brent.Paper2.Spectral.GraphComplement.intertwiner_relation
#print axioms Brent.Paper2.Spectral.GraphComplement.intertwiner_retract
#print axioms Brent.Paper2.Spectral.GraphComplement.invariant_intertwiner

-- Brent.Paper2.Spectral.TransferJacobian
#print axioms Brent.Paper2.Spectral.TransferJacobian.I
#print axioms Brent.Paper2.Spectral.TransferJacobian.M
#print axioms Brent.Paper2.Spectral.TransferJacobian.dfirst
#print axioms Brent.Paper2.Spectral.TransferJacobian.dsecond
#print axioms Brent.Paper2.Spectral.TransferJacobian.first_expansion
#print axioms Brent.Paper2.Spectral.TransferJacobian.second_expansion
#print axioms Brent.Paper2.Spectral.TransferJacobian.row
#print axioms Brent.Paper2.Spectral.TransferJacobian.col
#print axioms Brent.Paper2.Spectral.TransferJacobian.elementary
#print axioms Brent.Paper2.Spectral.TransferJacobian.jac
