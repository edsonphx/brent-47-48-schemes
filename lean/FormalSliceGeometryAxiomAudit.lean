import Brent.Paper2.Ambient.QuotientTransfer
import Brent.Paper2.Ambient.SliceIdeal
import Brent.Paper2.Ambient.Elimination
import Brent.Paper2.Ambient.NormalJacobian
import Brent.Paper2.Ambient.SeriesIntegral
import Brent.Paper2.Ambient.CausalODE
import Brent.Paper2.Ambient.QSeriesIntegral
import Brent.Paper2.Ambient.QSeriesODE
import Brent.Paper2.Geometry.CommonTotalFrame
import Brent.Paper2.Geometry.MarkedDimensionComparison
import Brent.Paper2.Geometry.SchurWitness
import Brent.Paper2.Geometry.PolynomialAdicTransfer
import Lean.Util.CollectAxioms

/-! Transitive kernel axiom checks for formal slice elimination, coefficientwise
integration, and geometric dimension transfer. Full signatures expose the
algebraic hypotheses used by each statement. The shared collector visits each
dependency once and rejects axioms outside the production whitelist.
-/

#check @Brent.Paper2.Ambient.QuotientTransfer.ker_quotient_comp
#check @Brent.Paper2.Ambient.QuotientTransfer.comap_eq_of_residuals
#check @Brent.Paper2.Ambient.QuotientTransfer.quotientEquiv
#check @Brent.Paper2.Ambient.SliceIdeal.map_equations
#check @Brent.Paper2.Ambient.SliceIdeal.equality_of_two_sided
#check @Brent.Paper2.Ambient.SliceIdeal.map_eq_of_embedding
#check @Brent.Paper2.Ambient.Elimination.normal_in_residual_ideal
#check @Brent.Paper2.Ambient.Elimination.eliminatedQuotient
#check @Brent.Paper2.Ambient.NormalJacobian.exists_unit_normal_matrix
#check @Brent.Paper2.Ambient.NormalJacobian.ambientQuotient
#check @Brent.Paper2.Ambient.SeriesIntegral.integrate
#check @Brent.Paper2.Ambient.SeriesIntegral.coeff_zero_integrate
#check @Brent.Paper2.Ambient.SeriesIntegral.coeff_succ_integrate
#check @Brent.Paper2.Ambient.SeriesIntegral.constantCoeff_integrate
#check @Brent.Paper2.Ambient.SeriesIntegral.derivative_integrate
#check @Brent.Paper2.Ambient.SeriesIntegral.derivative_zero_constant
#check @Brent.Paper2.Ambient.SeriesIntegral.derivative_eq_zero_of_constant
#check @Brent.Paper2.Ambient.CausalODE.State
#check @Brent.Paper2.Ambient.CausalODE.Agree
#check @Brent.Paper2.Ambient.CausalODE.Causal
#check @Brent.Paper2.Ambient.CausalODE.agree_mono
#check @Brent.Paper2.Ambient.CausalODE.agree_trans
#check @Brent.Paper2.Ambient.CausalODE.step
#check @Brent.Paper2.Ambient.CausalODE.step_improves
#check @Brent.Paper2.Ambient.CausalODE.iter
#check @Brent.Paper2.Ambient.CausalODE.adjacent
#check @Brent.Paper2.Ambient.CausalODE.stable
#check @Brent.Paper2.Ambient.CausalODE.solution
#check @Brent.Paper2.Ambient.CausalODE.solution_agrees
#check @Brent.Paper2.Ambient.CausalODE.solution_fixed
#check @Brent.Paper2.Ambient.CausalODE.solves
#check @Brent.Paper2.Ambient.QSeriesIntegral.reciprocal
#check @Brent.Paper2.Ambient.QSeriesIntegral.reciprocal_mul
#check @Brent.Paper2.Ambient.QSeriesIntegral.integrate
#check @Brent.Paper2.Ambient.QSeriesIntegral.coeff_zero_integrate
#check @Brent.Paper2.Ambient.QSeriesIntegral.coeff_succ_integrate
#check @Brent.Paper2.Ambient.QSeriesIntegral.constantCoeff_integrate
#check @Brent.Paper2.Ambient.QSeriesIntegral.derivative_integrate
#check @Brent.Paper2.Ambient.QSeriesIntegral.cancel_nat
#check @Brent.Paper2.Ambient.QSeriesIntegral.derivative_zero_constant
#check @Brent.Paper2.Ambient.QSeriesODE.State
#check @Brent.Paper2.Ambient.QSeriesODE.Agree
#check @Brent.Paper2.Ambient.QSeriesODE.Causal
#check @Brent.Paper2.Ambient.QSeriesODE.agree_mono
#check @Brent.Paper2.Ambient.QSeriesODE.agree_trans
#check @Brent.Paper2.Ambient.QSeriesODE.step
#check @Brent.Paper2.Ambient.QSeriesODE.step_improves
#check @Brent.Paper2.Ambient.QSeriesODE.iter
#check @Brent.Paper2.Ambient.QSeriesODE.adjacent
#check @Brent.Paper2.Ambient.QSeriesODE.stable
#check @Brent.Paper2.Ambient.QSeriesODE.solution
#check @Brent.Paper2.Ambient.QSeriesODE.solution_agrees
#check @Brent.Paper2.Ambient.QSeriesODE.solution_fixed
#check @Brent.Paper2.Ambient.QSeriesODE.solves
#check @Brent.Paper2.Geometry.CommonTotalFrame.M
#check @Brent.Paper2.Geometry.CommonTotalFrame.Slice
#check @Brent.Paper2.Geometry.CommonTotalFrame.correction
#check @Brent.Paper2.Geometry.CommonTotalFrame.receiverTop
#check @Brent.Paper2.Geometry.CommonTotalFrame.receiverBottom
#check @Brent.Paper2.Geometry.CommonTotalFrame.frame
#check @Brent.Paper2.Geometry.CommonTotalFrame.annihilation
#check @Brent.Paper2.Geometry.CommonTotalFrame.target
#check @Brent.Paper2.Geometry.CommonTotalFrame.donor
#check @Brent.Paper2.Geometry.CommonTotalFrame.right_normalization
#check @Brent.Paper2.Geometry.MarkedDimensionComparison.radical_eq_maximal_of_minimal
#check @Brent.Paper2.Geometry.MarkedDimensionComparison.dim_le
#check @Brent.Paper2.Geometry.SchurWitness.bordered
#check @Brent.Paper2.Geometry.SchurWitness.schur
#check @Brent.Paper2.Geometry.SchurWitness.determinant
#check @Brent.Paper2.Geometry.SchurWitness.separates
#check @Brent.Paper2.Geometry.SchurWitness.vanishes
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.P
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.S
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.J
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.completion
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc_close
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteValue
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.agrees
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap_poly
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.compatible
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_poly
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_surjective
#check @Brent.Paper2.Geometry.PolynomialAdicTransfer.lift_marked_chain

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations : List Name := [
    ``Brent.Paper2.Ambient.QuotientTransfer.ker_quotient_comp,
    ``Brent.Paper2.Ambient.QuotientTransfer.comap_eq_of_residuals,
    ``Brent.Paper2.Ambient.QuotientTransfer.quotientEquiv,
    ``Brent.Paper2.Ambient.SliceIdeal.map_equations,
    ``Brent.Paper2.Ambient.SliceIdeal.equality_of_two_sided,
    ``Brent.Paper2.Ambient.SliceIdeal.map_eq_of_embedding,
    ``Brent.Paper2.Ambient.Elimination.normal_in_residual_ideal,
    ``Brent.Paper2.Ambient.Elimination.eliminatedQuotient,
    ``Brent.Paper2.Ambient.NormalJacobian.exists_unit_normal_matrix,
    ``Brent.Paper2.Ambient.NormalJacobian.ambientQuotient,
    ``Brent.Paper2.Ambient.SeriesIntegral.integrate,
    ``Brent.Paper2.Ambient.SeriesIntegral.coeff_zero_integrate,
    ``Brent.Paper2.Ambient.SeriesIntegral.coeff_succ_integrate,
    ``Brent.Paper2.Ambient.SeriesIntegral.constantCoeff_integrate,
    ``Brent.Paper2.Ambient.SeriesIntegral.derivative_integrate,
    ``Brent.Paper2.Ambient.SeriesIntegral.derivative_zero_constant,
    ``Brent.Paper2.Ambient.SeriesIntegral.derivative_eq_zero_of_constant,
    ``Brent.Paper2.Ambient.CausalODE.State,
    ``Brent.Paper2.Ambient.CausalODE.Agree,
    ``Brent.Paper2.Ambient.CausalODE.Causal,
    ``Brent.Paper2.Ambient.CausalODE.agree_mono,
    ``Brent.Paper2.Ambient.CausalODE.agree_trans,
    ``Brent.Paper2.Ambient.CausalODE.step,
    ``Brent.Paper2.Ambient.CausalODE.step_improves,
    ``Brent.Paper2.Ambient.CausalODE.iter,
    ``Brent.Paper2.Ambient.CausalODE.adjacent,
    ``Brent.Paper2.Ambient.CausalODE.stable,
    ``Brent.Paper2.Ambient.CausalODE.solution,
    ``Brent.Paper2.Ambient.CausalODE.solution_agrees,
    ``Brent.Paper2.Ambient.CausalODE.solution_fixed,
    ``Brent.Paper2.Ambient.CausalODE.solves,
    ``Brent.Paper2.Ambient.QSeriesIntegral.reciprocal,
    ``Brent.Paper2.Ambient.QSeriesIntegral.reciprocal_mul,
    ``Brent.Paper2.Ambient.QSeriesIntegral.integrate,
    ``Brent.Paper2.Ambient.QSeriesIntegral.coeff_zero_integrate,
    ``Brent.Paper2.Ambient.QSeriesIntegral.coeff_succ_integrate,
    ``Brent.Paper2.Ambient.QSeriesIntegral.constantCoeff_integrate,
    ``Brent.Paper2.Ambient.QSeriesIntegral.derivative_integrate,
    ``Brent.Paper2.Ambient.QSeriesIntegral.cancel_nat,
    ``Brent.Paper2.Ambient.QSeriesIntegral.derivative_zero_constant,
    ``Brent.Paper2.Ambient.QSeriesODE.State,
    ``Brent.Paper2.Ambient.QSeriesODE.Agree,
    ``Brent.Paper2.Ambient.QSeriesODE.Causal,
    ``Brent.Paper2.Ambient.QSeriesODE.agree_mono,
    ``Brent.Paper2.Ambient.QSeriesODE.agree_trans,
    ``Brent.Paper2.Ambient.QSeriesODE.step,
    ``Brent.Paper2.Ambient.QSeriesODE.step_improves,
    ``Brent.Paper2.Ambient.QSeriesODE.iter,
    ``Brent.Paper2.Ambient.QSeriesODE.adjacent,
    ``Brent.Paper2.Ambient.QSeriesODE.stable,
    ``Brent.Paper2.Ambient.QSeriesODE.solution,
    ``Brent.Paper2.Ambient.QSeriesODE.solution_agrees,
    ``Brent.Paper2.Ambient.QSeriesODE.solution_fixed,
    ``Brent.Paper2.Ambient.QSeriesODE.solves,
    ``Brent.Paper2.Geometry.CommonTotalFrame.M,
    ``Brent.Paper2.Geometry.CommonTotalFrame.Slice,
    ``Brent.Paper2.Geometry.CommonTotalFrame.correction,
    ``Brent.Paper2.Geometry.CommonTotalFrame.receiverTop,
    ``Brent.Paper2.Geometry.CommonTotalFrame.receiverBottom,
    ``Brent.Paper2.Geometry.CommonTotalFrame.frame,
    ``Brent.Paper2.Geometry.CommonTotalFrame.annihilation,
    ``Brent.Paper2.Geometry.CommonTotalFrame.target,
    ``Brent.Paper2.Geometry.CommonTotalFrame.donor,
    ``Brent.Paper2.Geometry.CommonTotalFrame.right_normalization,
    ``Brent.Paper2.Geometry.MarkedDimensionComparison.radical_eq_maximal_of_minimal,
    ``Brent.Paper2.Geometry.MarkedDimensionComparison.dim_le,
    ``Brent.Paper2.Geometry.SchurWitness.bordered,
    ``Brent.Paper2.Geometry.SchurWitness.schur,
    ``Brent.Paper2.Geometry.SchurWitness.determinant,
    ``Brent.Paper2.Geometry.SchurWitness.separates,
    ``Brent.Paper2.Geometry.SchurWitness.vanishes,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.P,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.S,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.J,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.completion,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc_close,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteValue,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.agrees,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap_poly,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.compatible,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_poly,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_surjective,
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.lift_marked_chain]
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Formal slice and geometry axiom audit passed for {declarations.length} declarations."

#print axioms Brent.Paper2.Ambient.QuotientTransfer.ker_quotient_comp
#print axioms Brent.Paper2.Ambient.QuotientTransfer.comap_eq_of_residuals
#print axioms Brent.Paper2.Ambient.QuotientTransfer.quotientEquiv
#print axioms Brent.Paper2.Ambient.SliceIdeal.map_equations
#print axioms Brent.Paper2.Ambient.SliceIdeal.equality_of_two_sided
#print axioms Brent.Paper2.Ambient.SliceIdeal.map_eq_of_embedding
#print axioms Brent.Paper2.Ambient.Elimination.normal_in_residual_ideal
#print axioms Brent.Paper2.Ambient.Elimination.eliminatedQuotient
#print axioms Brent.Paper2.Ambient.NormalJacobian.exists_unit_normal_matrix
#print axioms Brent.Paper2.Ambient.NormalJacobian.ambientQuotient
#print axioms Brent.Paper2.Ambient.SeriesIntegral.integrate
#print axioms Brent.Paper2.Ambient.SeriesIntegral.coeff_zero_integrate
#print axioms Brent.Paper2.Ambient.SeriesIntegral.coeff_succ_integrate
#print axioms Brent.Paper2.Ambient.SeriesIntegral.constantCoeff_integrate
#print axioms Brent.Paper2.Ambient.SeriesIntegral.derivative_integrate
#print axioms Brent.Paper2.Ambient.SeriesIntegral.derivative_zero_constant
#print axioms Brent.Paper2.Ambient.SeriesIntegral.derivative_eq_zero_of_constant
#print axioms Brent.Paper2.Ambient.CausalODE.State
#print axioms Brent.Paper2.Ambient.CausalODE.Agree
#print axioms Brent.Paper2.Ambient.CausalODE.Causal
#print axioms Brent.Paper2.Ambient.CausalODE.agree_mono
#print axioms Brent.Paper2.Ambient.CausalODE.agree_trans
#print axioms Brent.Paper2.Ambient.CausalODE.step
#print axioms Brent.Paper2.Ambient.CausalODE.step_improves
#print axioms Brent.Paper2.Ambient.CausalODE.iter
#print axioms Brent.Paper2.Ambient.CausalODE.adjacent
#print axioms Brent.Paper2.Ambient.CausalODE.stable
#print axioms Brent.Paper2.Ambient.CausalODE.solution
#print axioms Brent.Paper2.Ambient.CausalODE.solution_agrees
#print axioms Brent.Paper2.Ambient.CausalODE.solution_fixed
#print axioms Brent.Paper2.Ambient.CausalODE.solves
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.reciprocal
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.reciprocal_mul
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.integrate
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.coeff_zero_integrate
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.coeff_succ_integrate
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.constantCoeff_integrate
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.derivative_integrate
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.cancel_nat
#print axioms Brent.Paper2.Ambient.QSeriesIntegral.derivative_zero_constant
#print axioms Brent.Paper2.Ambient.QSeriesODE.State
#print axioms Brent.Paper2.Ambient.QSeriesODE.Agree
#print axioms Brent.Paper2.Ambient.QSeriesODE.Causal
#print axioms Brent.Paper2.Ambient.QSeriesODE.agree_mono
#print axioms Brent.Paper2.Ambient.QSeriesODE.agree_trans
#print axioms Brent.Paper2.Ambient.QSeriesODE.step
#print axioms Brent.Paper2.Ambient.QSeriesODE.step_improves
#print axioms Brent.Paper2.Ambient.QSeriesODE.iter
#print axioms Brent.Paper2.Ambient.QSeriesODE.adjacent
#print axioms Brent.Paper2.Ambient.QSeriesODE.stable
#print axioms Brent.Paper2.Ambient.QSeriesODE.solution
#print axioms Brent.Paper2.Ambient.QSeriesODE.solution_agrees
#print axioms Brent.Paper2.Ambient.QSeriesODE.solution_fixed
#print axioms Brent.Paper2.Ambient.QSeriesODE.solves
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.M
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.Slice
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.correction
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.receiverTop
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.receiverBottom
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.frame
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.annihilation
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.target
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.donor
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.right_normalization
#print axioms Brent.Paper2.Geometry.MarkedDimensionComparison.radical_eq_maximal_of_minimal
#print axioms Brent.Paper2.Geometry.MarkedDimensionComparison.dim_le
#print axioms Brent.Paper2.Geometry.SchurWitness.bordered
#print axioms Brent.Paper2.Geometry.SchurWitness.schur
#print axioms Brent.Paper2.Geometry.SchurWitness.determinant
#print axioms Brent.Paper2.Geometry.SchurWitness.separates
#print axioms Brent.Paper2.Geometry.SchurWitness.vanishes
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.P
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.S
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.J
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.completion
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.trunc_close
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteValue
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.agrees
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.finiteMap_poly
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.compatible
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_poly
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.seriesMap_surjective
#print axioms Brent.Paper2.Geometry.PolynomialAdicTransfer.lift_marked_chain
