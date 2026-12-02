import Brent.Paper2.Spectral.Riccati
import Brent.Paper2.Spectral.Projectors
import Brent.Paper2.Spectral.SplitRoots
import Brent.Paper2.Spectral.CoefficientDescent
import Lean.Util.CollectAxioms

/-! Transitive trust audit for the spectral compilation batch and its complete
local dependency closure. The assertions retain their original parameters;
this audit does not assert the unresolved physical DPS48 identities.

The command below fails if any audited declaration depends on an axiom outside
`propext`, `Classical.choice`, and `Quot.sound`. The individual print commands
also expose the transitive dependencies in the compiler output.
-/

#check @Brent.Paper2.Spectral.linear_of_riccati
#check @Brent.Paper2.Spectral.transfer_equation_of_commutation
#check @Brent.Paper2.Spectral.Projectors.projector_reference_entry
#check @Brent.Paper2.Spectral.SplitRoots.eq_split
#check @Brent.Paper2.Spectral.CoefficientDescent.matrix_membership

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations : List Name := [
    ``Brent.Paper2.Spectral.bracket,
    ``Brent.Paper2.Spectral.block,
    ``Brent.Paper2.Spectral.block_mul,
    ``Brent.Paper2.Spectral.block_one,
    ``Brent.Paper2.Spectral.frame,
    ``Brent.Paper2.Spectral.frameInv,
    ``Brent.Paper2.Spectral.frameInv_frame,
    ``Brent.Paper2.Spectral.frame_frameInv,
    ``Brent.Paper2.Spectral.diag,
    ``Brent.Paper2.Spectral.normFrame,
    ``Brent.Paper2.Spectral.normFrameInv,
    ``Brent.Paper2.Spectral.normFrame_normFrameInv,
    ``Brent.Paper2.Spectral.normFrameInv_normFrame,
    ``Brent.Paper2.Spectral.dilation,
    ``Brent.Paper2.Spectral.total,
    ``Brent.Paper2.Spectral.topRight,
    ``Brent.Paper2.Spectral.bottomLeft,
    ``Brent.Paper2.Spectral.bottomRight,
    ``Brent.Paper2.Spectral.dilation_formula,
    ``Brent.Paper2.Spectral.dilation_commute,
    ``Brent.Paper2.Spectral.eliminate_blocks,
    ``Brent.Paper2.Spectral.equations_of_commuting_blocks,
    ``Brent.Paper2.Spectral.normalized_total_identities,
    ``Brent.Paper2.Spectral.bracket_eq_zero_of_commute,
    ``Brent.Paper2.Spectral.linear_of_riccati,
    ``Brent.Paper2.Spectral.riccati_product,
    ``Brent.Paper2.Spectral.commute_of_unit_product,
    ``Brent.Paper2.Spectral.transfer_commutator,
    ``Brent.Paper2.Spectral.transfer_equation_of_commutation,
    ``Brent.Paper2.Spectral.affine_graph_commute,
    ``Brent.Paper2.Spectral.offDiagonal_zero,
    ``Brent.Paper2.Spectral.diagonal_of_commutation,
    ``Brent.Paper2.Spectral.conjugate_diagonal,
    ``Brent.Paper2.Spectral.diagonal_factor_expansion,
    ``Brent.Paper2.Spectral.recover_slice,
    ``Brent.Paper2.Spectral.Projectors.weight,
    ``Brent.Paper2.Spectral.Projectors.weight_self,
    ``Brent.Paper2.Spectral.Projectors.weight_other,
    ``Brent.Paper2.Spectral.Projectors.weight_eq,
    ``Brent.Paper2.Spectral.Projectors.diagonal_weight,
    ``Brent.Paper2.Spectral.Projectors.coordinate,
    ``Brent.Paper2.Spectral.Projectors.projector,
    ``Brent.Paper2.Spectral.Projectors.coordinate_mul,
    ``Brent.Paper2.Spectral.Projectors.projector_mul,
    ``Brent.Paper2.Spectral.Projectors.projector_idempotent,
    ``Brent.Paper2.Spectral.Projectors.projector_orthogonal,
    ``Brent.Paper2.Spectral.Projectors.projector_reference_entry,
    ``Brent.Paper2.Spectral.Projectors.anchored_unique,
    ``Brent.Paper2.Spectral.RootPolynomial.split,
    ``Brent.Paper2.Spectral.RootPolynomial.omitted,
    ``Brent.Paper2.Spectral.RootPolynomial.omitted_factor,
    ``Brent.Paper2.Spectral.RootPolynomial.omitted_eval,
    ``Brent.Paper2.Spectral.RootPolynomial.omitted_eval_other,
    ``Brent.Paper2.Spectral.RootPolynomial.omitted_eval_isUnit,
    ``Brent.Paper2.Spectral.RootPolynomial.normalized,
    ``Brent.Paper2.Spectral.RootPolynomial.normalized_eval,
    ``Brent.Paper2.Spectral.RootPolynomial.normalized_factor,
    ``Brent.Paper2.Spectral.RootPolynomial.operatorProjector,
    ``Brent.Paper2.Spectral.RootPolynomial.operator_eigen,
    ``Brent.Paper2.Spectral.SplitRoots.derivative_at_root,
    ``Brent.Paper2.Spectral.SplitRoots.simple_root,
    ``Brent.Paper2.Spectral.SplitRoots.prod_dvd_of_roots,
    ``Brent.Paper2.Spectral.SplitRoots.split_monic,
    ``Brent.Paper2.Spectral.SplitRoots.split_degree,
    ``Brent.Paper2.Spectral.SplitRoots.eq_split,
    ``Brent.Formal.dropVar,
    ``Brent.Formal.coeff_dropVar,
    ``Brent.Formal.X_dvd_sub_dropVar,
    ``Brent.Formal.mem_span_X_of_coeff,
    ``Brent.Formal.ker_killCompl,
    ``Brent.Formal.killCompl_surjective,
    ``Brent.Formal.quotientKillEquiv,
    ``Brent.Paper2.Closure.equationsIdeal,
    ``Brent.Paper2.Closure.mem_equationsIdeal,
    ``Brent.Paper2.Closure.matrix_combination_mem,
    ``Brent.Paper2.Closure.mulVec_zero_of_unit_det,
    ``Brent.Paper2.Closure.normal_mem_of_projected_residual,
    ``Brent.Paper2.Closure.ambient_ideal_eq,
    ``Brent.Paper2.Closure.membership_of_injective_family,
    ``Brent.Paper2.Closure.injective_family_of_parameter_equiv,
    ``Brent.Paper2.Closure.exists_divided_residual,
    ``Brent.Paper2.Closure.divided_membership,
    ``Brent.Paper2.Closure.close_residuals,
    ``Brent.Paper2.Ambient.NormalSlice.S,
    ``Brent.Paper2.Ambient.NormalSlice.sourceEmbedding,
    ``Brent.Paper2.Ambient.NormalSlice.restrict,
    ``Brent.Paper2.Ambient.NormalSlice.normal,
    ``Brent.Paper2.Ambient.NormalSlice.range_complement,
    ``Brent.Paper2.Ambient.NormalSlice.ker_restrict,
    ``Brent.Paper2.Ambient.NormalSlice.restrict_surjective,
    ``Brent.Paper2.Ambient.NormalSlice.mem_normal_of_restrict_zero,
    ``Brent.Formal.LowZero,
    ``Brent.Formal.LowZero.zero,
    ``Brent.Formal.LowZero.of_zero,
    ``Brent.Formal.LowZero.add,
    ``Brent.Formal.LowZero.neg,
    ``Brent.Formal.LowZero.sub,
    ``Brent.Formal.LowZero.mono,
    ``Brent.Formal.LowZero.mul,
    ``Brent.Formal.LowZero.one_X,
    ``Brent.Formal.LowZero.pow,
    ``Brent.Formal.lowZero_mul_close,
    ``Brent.Formal.IdLinear,
    ``Brent.Formal.bpow,
    ``Brent.Formal.pow_close,
    ``Brent.Formal.prodX_lowZero,
    ``Brent.Formal.bpow_close,
    ``Brent.Formal.coeff_bpow,
    ``Brent.Formal.IdLinear.hasSubst,
    ``Brent.Formal.subst_lowZero,
    ``Brent.Formal.subst_lowZero',
    ``Brent.Formal.coeff_subst_eq,
    ``Brent.Formal.subst_injective_of_idLinear,
    ``Brent.Formal.homog,
    ``Brent.Formal.coeff_homog,
    ``Brent.Formal.homog_lowZero,
    ``Brent.Formal.approx,
    ``Brent.Formal.approx_spec,
    ``Brent.Formal.approx_stable,
    ``Brent.Formal.subst_surjective_of_idLinear,
    ``Brent.Formal.subst_bijective_of_idLinear,
    ``Brent.Formal.lowZero_two,
    ``Brent.Formal.linPart,
    ``Brent.Formal.linForms,
    ``Brent.Formal.linForms_hasSubst,
    ``Brent.Formal.subst_linForms,
    ``Brent.Formal.subst_linForms_linForms,
    ``Brent.Formal.linForms_one,
    ``Brent.Formal.subst_bijective,
    ``Brent.Formal.eq_single_of_degree_eq_one,
    ``Brent.Formal.lowZero_one_of_constantCoeff,
    ``Brent.Formal.prod_lowZero,
    ``Brent.Formal.coeff_single_subst,
    ``Brent.Formal.subst_X_comp_equiv,
    ``Brent.Formal.subst_bijective_equiv,
    ``Brent.Paper2.Ambient.NormalCoefficients.combinationIdeal,
    ``Brent.Paper2.Ambient.NormalCoefficients.combination_of_mem,
    ``Brent.Paper2.Ambient.NormalCoefficients.normal_division,
    ``Brent.Paper2.Ambient.NormalCoefficients.coefficient_mul_normal,
    ``Brent.Paper2.Ambient.NormalCoefficients.constant_matrix,
    ``Brent.Paper2.Spectral.CoefficientDescent.PS,
    ``Brent.Paper2.Spectral.CoefficientDescent.descend,
    ``Brent.Paper2.Spectral.CoefficientDescent.coeff_descend,
    ``Brent.Paper2.Spectral.CoefficientDescent.retraction_exists,
    ``Brent.Paper2.Spectral.CoefficientDescent.descend_map,
    ``Brent.Paper2.Spectral.CoefficientDescent.descend_mul_base,
    ``Brent.Paper2.Spectral.CoefficientDescent.descend_mul_base_right,
    ``Brent.Paper2.Spectral.CoefficientDescent.descend_constant,
    ``Brent.Paper2.Spectral.CoefficientDescent.matrix_membership
  ]
  -- The imported environment is fixed, so visit shared dependencies only once.
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Spectral audit passed for {declarations.length} declarations."

-- Brent.Paper2.Spectral.BlockDilation
#print axioms Brent.Paper2.Spectral.bracket
#print axioms Brent.Paper2.Spectral.block
#print axioms Brent.Paper2.Spectral.block_mul
#print axioms Brent.Paper2.Spectral.block_one
#print axioms Brent.Paper2.Spectral.frame
#print axioms Brent.Paper2.Spectral.frameInv
#print axioms Brent.Paper2.Spectral.frameInv_frame
#print axioms Brent.Paper2.Spectral.frame_frameInv
#print axioms Brent.Paper2.Spectral.diag
#print axioms Brent.Paper2.Spectral.normFrame
#print axioms Brent.Paper2.Spectral.normFrameInv
#print axioms Brent.Paper2.Spectral.normFrame_normFrameInv
#print axioms Brent.Paper2.Spectral.normFrameInv_normFrame
#print axioms Brent.Paper2.Spectral.dilation
#print axioms Brent.Paper2.Spectral.total
#print axioms Brent.Paper2.Spectral.topRight
#print axioms Brent.Paper2.Spectral.bottomLeft
#print axioms Brent.Paper2.Spectral.bottomRight
#print axioms Brent.Paper2.Spectral.dilation_formula
#print axioms Brent.Paper2.Spectral.dilation_commute
#print axioms Brent.Paper2.Spectral.eliminate_blocks
#print axioms Brent.Paper2.Spectral.equations_of_commuting_blocks
#print axioms Brent.Paper2.Spectral.normalized_total_identities

-- Brent.Paper2.Spectral.Riccati
#print axioms Brent.Paper2.Spectral.bracket_eq_zero_of_commute
#print axioms Brent.Paper2.Spectral.linear_of_riccati
#print axioms Brent.Paper2.Spectral.riccati_product
#print axioms Brent.Paper2.Spectral.commute_of_unit_product
#print axioms Brent.Paper2.Spectral.transfer_commutator
#print axioms Brent.Paper2.Spectral.transfer_equation_of_commutation
#print axioms Brent.Paper2.Spectral.affine_graph_commute

-- Brent.Paper2.Spectral.Recovery
#print axioms Brent.Paper2.Spectral.offDiagonal_zero
#print axioms Brent.Paper2.Spectral.diagonal_of_commutation
#print axioms Brent.Paper2.Spectral.conjugate_diagonal
#print axioms Brent.Paper2.Spectral.diagonal_factor_expansion
#print axioms Brent.Paper2.Spectral.recover_slice

-- Brent.Paper2.Spectral.Projectors
#print axioms Brent.Paper2.Spectral.Projectors.weight
#print axioms Brent.Paper2.Spectral.Projectors.weight_self
#print axioms Brent.Paper2.Spectral.Projectors.weight_other
#print axioms Brent.Paper2.Spectral.Projectors.weight_eq
#print axioms Brent.Paper2.Spectral.Projectors.diagonal_weight
#print axioms Brent.Paper2.Spectral.Projectors.coordinate
#print axioms Brent.Paper2.Spectral.Projectors.projector
#print axioms Brent.Paper2.Spectral.Projectors.coordinate_mul
#print axioms Brent.Paper2.Spectral.Projectors.projector_mul
#print axioms Brent.Paper2.Spectral.Projectors.projector_idempotent
#print axioms Brent.Paper2.Spectral.Projectors.projector_orthogonal
#print axioms Brent.Paper2.Spectral.Projectors.projector_reference_entry
#print axioms Brent.Paper2.Spectral.Projectors.anchored_unique

-- Brent.Paper2.Spectral.RootPolynomial
#print axioms Brent.Paper2.Spectral.RootPolynomial.split
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted_factor
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted_eval
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted_eval_other
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted_eval_isUnit
#print axioms Brent.Paper2.Spectral.RootPolynomial.normalized
#print axioms Brent.Paper2.Spectral.RootPolynomial.normalized_eval
#print axioms Brent.Paper2.Spectral.RootPolynomial.normalized_factor
#print axioms Brent.Paper2.Spectral.RootPolynomial.operatorProjector
#print axioms Brent.Paper2.Spectral.RootPolynomial.operator_eigen

-- Brent.Paper2.Spectral.SplitRoots
#print axioms Brent.Paper2.Spectral.SplitRoots.derivative_at_root
#print axioms Brent.Paper2.Spectral.SplitRoots.simple_root
#print axioms Brent.Paper2.Spectral.SplitRoots.prod_dvd_of_roots
#print axioms Brent.Paper2.Spectral.SplitRoots.split_monic
#print axioms Brent.Paper2.Spectral.SplitRoots.split_degree
#print axioms Brent.Paper2.Spectral.SplitRoots.eq_split

-- Brent.Formal.MonomialIdeal
#print axioms Brent.Formal.dropVar
#print axioms Brent.Formal.coeff_dropVar
#print axioms Brent.Formal.X_dvd_sub_dropVar
#print axioms Brent.Formal.mem_span_X_of_coeff
#print axioms Brent.Formal.ker_killCompl
#print axioms Brent.Formal.killCompl_surjective
#print axioms Brent.Formal.quotientKillEquiv

-- Brent.Paper2.Closure
#print axioms Brent.Paper2.Closure.equationsIdeal
#print axioms Brent.Paper2.Closure.mem_equationsIdeal
#print axioms Brent.Paper2.Closure.matrix_combination_mem
#print axioms Brent.Paper2.Closure.mulVec_zero_of_unit_det
#print axioms Brent.Paper2.Closure.normal_mem_of_projected_residual
#print axioms Brent.Paper2.Closure.ambient_ideal_eq
#print axioms Brent.Paper2.Closure.membership_of_injective_family
#print axioms Brent.Paper2.Closure.injective_family_of_parameter_equiv
#print axioms Brent.Paper2.Closure.exists_divided_residual
#print axioms Brent.Paper2.Closure.divided_membership
#print axioms Brent.Paper2.Closure.close_residuals

-- Brent.Paper2.Ambient.NormalSlice
#print axioms Brent.Paper2.Ambient.NormalSlice.S
#print axioms Brent.Paper2.Ambient.NormalSlice.sourceEmbedding
#print axioms Brent.Paper2.Ambient.NormalSlice.restrict
#print axioms Brent.Paper2.Ambient.NormalSlice.normal
#print axioms Brent.Paper2.Ambient.NormalSlice.range_complement
#print axioms Brent.Paper2.Ambient.NormalSlice.ker_restrict
#print axioms Brent.Paper2.Ambient.NormalSlice.restrict_surjective
#print axioms Brent.Paper2.Ambient.NormalSlice.mem_normal_of_restrict_zero

-- Brent.Formal.FormalInverse
#print axioms Brent.Formal.LowZero
#print axioms Brent.Formal.LowZero.zero
#print axioms Brent.Formal.LowZero.of_zero
#print axioms Brent.Formal.LowZero.add
#print axioms Brent.Formal.LowZero.neg
#print axioms Brent.Formal.LowZero.sub
#print axioms Brent.Formal.LowZero.mono
#print axioms Brent.Formal.LowZero.mul
#print axioms Brent.Formal.LowZero.one_X
#print axioms Brent.Formal.LowZero.pow
#print axioms Brent.Formal.lowZero_mul_close
#print axioms Brent.Formal.IdLinear
#print axioms Brent.Formal.bpow
#print axioms Brent.Formal.pow_close
#print axioms Brent.Formal.prodX_lowZero
#print axioms Brent.Formal.bpow_close
#print axioms Brent.Formal.coeff_bpow
#print axioms Brent.Formal.IdLinear.hasSubst
#print axioms Brent.Formal.subst_lowZero
#print axioms Brent.Formal.subst_lowZero'
#print axioms Brent.Formal.coeff_subst_eq
#print axioms Brent.Formal.subst_injective_of_idLinear
#print axioms Brent.Formal.homog
#print axioms Brent.Formal.coeff_homog
#print axioms Brent.Formal.homog_lowZero
#print axioms Brent.Formal.approx
#print axioms Brent.Formal.approx_spec
#print axioms Brent.Formal.approx_stable
#print axioms Brent.Formal.subst_surjective_of_idLinear
#print axioms Brent.Formal.subst_bijective_of_idLinear
#print axioms Brent.Formal.lowZero_two
#print axioms Brent.Formal.linPart
#print axioms Brent.Formal.linForms
#print axioms Brent.Formal.linForms_hasSubst
#print axioms Brent.Formal.subst_linForms
#print axioms Brent.Formal.subst_linForms_linForms
#print axioms Brent.Formal.linForms_one
#print axioms Brent.Formal.subst_bijective
#print axioms Brent.Formal.eq_single_of_degree_eq_one
#print axioms Brent.Formal.lowZero_one_of_constantCoeff
#print axioms Brent.Formal.prod_lowZero
#print axioms Brent.Formal.coeff_single_subst
#print axioms Brent.Formal.subst_X_comp_equiv
#print axioms Brent.Formal.subst_bijective_equiv

-- Brent.Paper2.Ambient.NormalCoefficients
#print axioms Brent.Paper2.Ambient.NormalCoefficients.combinationIdeal
#print axioms Brent.Paper2.Ambient.NormalCoefficients.combination_of_mem
#print axioms Brent.Paper2.Ambient.NormalCoefficients.normal_division
#print axioms Brent.Paper2.Ambient.NormalCoefficients.coefficient_mul_normal
#print axioms Brent.Paper2.Ambient.NormalCoefficients.constant_matrix

-- Brent.Paper2.Spectral.CoefficientDescent
#print axioms Brent.Paper2.Spectral.CoefficientDescent.PS
#print axioms Brent.Paper2.Spectral.CoefficientDescent.descend
#print axioms Brent.Paper2.Spectral.CoefficientDescent.coeff_descend
#print axioms Brent.Paper2.Spectral.CoefficientDescent.retraction_exists
#print axioms Brent.Paper2.Spectral.CoefficientDescent.descend_map
#print axioms Brent.Paper2.Spectral.CoefficientDescent.descend_mul_base
#print axioms Brent.Paper2.Spectral.CoefficientDescent.descend_mul_base_right
#print axioms Brent.Paper2.Spectral.CoefficientDescent.descend_constant
#print axioms Brent.Paper2.Spectral.CoefficientDescent.matrix_membership
