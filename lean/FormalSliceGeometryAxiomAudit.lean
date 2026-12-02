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
import Brent.LocalHomDimension
import Brent.AffineGerm
import Brent.Paper2.Geometry.FullRankFamily
import Brent.Paper2.Geometry.CoordinatePrimeChain
import Brent.Paper2.Geometry.FormalFamilyChain
import Brent.Paper2.Geometry.RationalClosedPoint
import Brent.Paper2.Geometry.Specialization
import Brent.Paper2.Geometry.LocalArc
import Brent.Paper2.Ambient.QSeriesUniqueness
import Brent.Paper2.Ambient.QSeriesRational
import Brent.Paper2.Ambient.FundamentalMatrix
import Brent.Paper2.Ambient.RationalCausality
import Brent.Paper2.Ambient.TransportODE
import Brent.Paper2.Nonlinear.CubicSmooth
import Brent.Paper2.Nonlinear.OddRulingData
import Lean.Util.CollectAxioms

/-! Transitive kernel axiom checks for formal slice elimination, coefficientwise
integration, formal family chains, and dimension at rational closed points.
The audit also covers the exact cubic smoothness and odd-ruling input
certificates. Full signatures expose the algebraic hypotheses used by each
statement. The shared collector visits each dependency once and rejects axioms
outside the production whitelist.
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

#check @Brent.ringKrullDim_le_of_maximalIdeal_le
#check @Brent.coeff_zero_eq'
#check @Brent.mem_idealOfVars_iff
#check @Brent.idealOfVars_eq_ker
#check @Brent.idealOfVars_isMaximal
#check @Brent.AffineGerm
#check @Brent.killFirst
#check @Brent.killFirst_comp
#check @Brent.killFirst_all
#check @Brent.killFirst_ker_isPrime
#check @Brent.killFirst_ker_lt
#check @Brent.killFirst_ker_last
#check @Brent.le_idealOfVars_height
#check @Brent.le_ringKrullDim_affineGerm
#check @Brent.axisJet
#check @Brent.fst_axisJet
#check @Brent.snd_axisJet
#check @Brent.axisJet_unit
#check @Brent.germJet
#check @Brent.germJet_algebraMap
#check @Brent.constantCoeff_eq_zero_of_mk'_mem
#check @Brent.fst_germJet_of_mem
#check @Brent.sub_linear_mem_sq
#check @Brent.mem_sq_of_germJet
#check @Brent.Paper2.Geometry.FullRankFamily.surjective_of_selected_minor
#check @Brent.Paper2.Geometry.FullRankFamily.dimension_from_formal_family
#check @Brent.Paper2.Geometry.CoordinatePrimeChain.S
#check @Brent.Paper2.Geometry.CoordinatePrimeChain.chain
#check @Brent.Paper2.Geometry.CoordinatePrimeChain.chain_length
#check @Brent.Paper2.Geometry.CoordinatePrimeChain.chain_head
#check @Brent.Paper2.Geometry.FormalFamilyChain.exists_chain
#check @Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst
#check @Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_comp
#check @Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_all
#check @Brent.Paper2.Geometry.RationalClosedPoint.step_strict
#check @Brent.Paper2.Geometry.RationalClosedPoint.chain
#check @Brent.Paper2.Geometry.RationalClosedPoint.chain_last
#check @Brent.Paper2.Geometry.RationalClosedPoint.height_eval
#check @Brent.Paper2.Geometry.RationalClosedPoint.local_eq_global
#check @Brent.Paper2.Geometry.Specialization.ker_le_of_dominant_divisor
#check @Brent.Paper2.Geometry.Specialization.strict_primes_of_dominant_divisor
#check @Brent.Paper2.Geometry.Specialization.minor_nonzero
#check @Brent.Paper2.Geometry.LocalArc.denominators_unit
#check @Brent.Paper2.Geometry.LocalArc.arcAtMark
#check @Brent.Paper2.Geometry.LocalArc.arcAtMark_algebraMap
#check @Brent.Paper2.Geometry.LocalArc.witness_survives
#check @Brent.Paper2.Ambient.QSeriesUniqueness.initial_value_unique
#check @Brent.Paper2.Ambient.QSeriesUniqueness.invariant_of_zero_derivative
#check @Brent.Paper2.Ambient.QSeriesRational.Close
#check @Brent.Paper2.Ambient.QSeriesRational.add_close
#check @Brent.Paper2.Ambient.QSeriesRational.neg_close
#check @Brent.Paper2.Ambient.QSeriesRational.mul_close
#check @Brent.Paper2.Ambient.QSeriesRational.unitInv
#check @Brent.Paper2.Ambient.QSeriesRational.mul_unitInv
#check @Brent.Paper2.Ambient.QSeriesRational.unitInv_mul
#check @Brent.Paper2.Ambient.QSeriesRational.unitInv_constant
#check @Brent.Paper2.Ambient.QSeriesRational.inv_close
#check @Brent.Paper2.Ambient.FundamentalMatrix.PS
#check @Brent.Paper2.Ambient.FundamentalMatrix.Mat
#check @Brent.Paper2.Ambient.FundamentalMatrix.field
#check @Brent.Paper2.Ambient.FundamentalMatrix.causal
#check @Brent.Paper2.Ambient.FundamentalMatrix.axis
#check @Brent.Paper2.Ambient.FundamentalMatrix.fundamental
#check @Brent.Paper2.Ambient.FundamentalMatrix.initial
#check @Brent.Paper2.Ambient.FundamentalMatrix.derivative_entry
#check @Brent.Paper2.Ambient.FundamentalMatrix.unit
#check @Brent.Paper2.Ambient.FundamentalMatrix.lifted
#check @Brent.Paper2.Ambient.FundamentalMatrix.fundamental_solution
#check @Brent.Paper2.Ambient.FundamentalMatrix.equationsIdeal_unit_matrix
#check @Brent.Paper2.Ambient.FundamentalMatrix.ideal_transport
#check @Brent.Paper2.Ambient.RationalCausality.Close
#check @Brent.Paper2.Ambient.RationalCausality.add_close
#check @Brent.Paper2.Ambient.RationalCausality.neg_close
#check @Brent.Paper2.Ambient.RationalCausality.mul_close
#check @Brent.Paper2.Ambient.RationalCausality.inv_close
#check @Brent.Paper2.Ambient.TransportODE.initial_value_unique
#check @Brent.Paper2.Ambient.TransportODE.invariant_of_zero_derivative
#check @Brent.Paper2.Nonlinear.CubicSmooth.cubic
#check @Brent.Paper2.Nonlinear.CubicSmooth.exp2
#check @Brent.Paper2.Nonlinear.CubicSmooth.exp4
#check @Brent.Paper2.Nonlinear.CubicSmooth.partials
#check @Brent.Paper2.Nonlinear.CubicSmooth.monomial
#check @Brent.Paper2.Nonlinear.CubicSmooth.partialDerivative
#check @Brent.Paper2.Nonlinear.CubicSmooth.colPartial
#check @Brent.Paper2.Nonlinear.CubicSmooth.colMon
#check @Brent.Paper2.Nonlinear.CubicSmooth.macaulay
#check @Brent.Paper2.Nonlinear.CubicSmooth.columns
#check @Brent.Paper2.Nonlinear.CubicSmooth.minor
#check @Brent.Paper2.Nonlinear.CubicSmooth.F
#check @Brent.Paper2.Nonlinear.CubicSmooth.minorF
#check @Brent.Paper2.Nonlinear.CubicSmooth.inverse_entries
#check @Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero
#check @Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero_cast
#check @Brent.Paper2.Nonlinear.CubicSmooth.eval_column
#check @Brent.Paper2.Nonlinear.CubicSmooth.no_singular
#check @Brent.Paper2.Nonlinear.CubicSmooth.graph_diagonal
#check @Brent.Paper2.Nonlinear.CubicSmooth.origin
#check @Brent.Paper2.Nonlinear.OddRuling.F
#check @Brent.Paper2.Nonlinear.OddRuling.raw
#check @Brent.Paper2.Nonlinear.OddRuling.red
#check @Brent.Paper2.Nonlinear.OddRuling.val
#check @Brent.Paper2.Nonlinear.OddRuling.A
#check @Brent.Paper2.Nonlinear.OddRuling.cg
#check @Brent.Paper2.Nonlinear.OddRuling.p
#check @Brent.Paper2.Nonlinear.OddRuling.M
#check @Brent.Paper2.Nonlinear.OddRuling.R
#check @Brent.Paper2.Nonlinear.OddRuling.Om
#check @Brent.Paper2.Nonlinear.OddRuling.Z
#check @Brent.Paper2.Nonlinear.OddRuling.mix
#check @Brent.Paper2.Nonlinear.OddRuling.ell
#check @Brent.Paper2.Nonlinear.OddRuling.mu
#check @Brent.Paper2.Nonlinear.OddRuling.points
#check @Brent.Paper2.Nonlinear.OddRuling.boundaryPoints
#check @Brent.Paper2.Nonlinear.OddRuling.selected
#check @Brent.Paper2.Nonlinear.OddRuling.denominator_units
#check @Brent.Paper2.Nonlinear.OddRuling.root_values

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
    ``Brent.Paper2.Geometry.PolynomialAdicTransfer.lift_marked_chain,
    ``Brent.ringKrullDim_le_of_maximalIdeal_le,
    ``Brent.coeff_zero_eq',
    ``Brent.mem_idealOfVars_iff,
    ``Brent.idealOfVars_eq_ker,
    ``Brent.idealOfVars_isMaximal,
    ``Brent.AffineGerm,
    ``Brent.killFirst,
    ``Brent.killFirst_comp,
    ``Brent.killFirst_all,
    ``Brent.killFirst_ker_isPrime,
    ``Brent.killFirst_ker_lt,
    ``Brent.killFirst_ker_last,
    ``Brent.le_idealOfVars_height,
    ``Brent.le_ringKrullDim_affineGerm,
    ``Brent.axisJet,
    ``Brent.fst_axisJet,
    ``Brent.snd_axisJet,
    ``Brent.axisJet_unit,
    ``Brent.germJet,
    ``Brent.germJet_algebraMap,
    ``Brent.constantCoeff_eq_zero_of_mk'_mem,
    ``Brent.fst_germJet_of_mem,
    ``Brent.sub_linear_mem_sq,
    ``Brent.mem_sq_of_germJet,
    ``Brent.Paper2.Geometry.FullRankFamily.surjective_of_selected_minor,
    ``Brent.Paper2.Geometry.FullRankFamily.dimension_from_formal_family,
    ``Brent.Paper2.Geometry.CoordinatePrimeChain.S,
    ``Brent.Paper2.Geometry.CoordinatePrimeChain.chain,
    ``Brent.Paper2.Geometry.CoordinatePrimeChain.chain_length,
    ``Brent.Paper2.Geometry.CoordinatePrimeChain.chain_head,
    ``Brent.Paper2.Geometry.FormalFamilyChain.exists_chain,
    ``Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst,
    ``Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_comp,
    ``Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_all,
    ``Brent.Paper2.Geometry.RationalClosedPoint.step_strict,
    ``Brent.Paper2.Geometry.RationalClosedPoint.chain,
    ``Brent.Paper2.Geometry.RationalClosedPoint.chain_last,
    ``Brent.Paper2.Geometry.RationalClosedPoint.height_eval,
    ``Brent.Paper2.Geometry.RationalClosedPoint.local_eq_global,
    ``Brent.Paper2.Geometry.Specialization.ker_le_of_dominant_divisor,
    ``Brent.Paper2.Geometry.Specialization.strict_primes_of_dominant_divisor,
    ``Brent.Paper2.Geometry.Specialization.minor_nonzero,
    ``Brent.Paper2.Geometry.LocalArc.denominators_unit,
    ``Brent.Paper2.Geometry.LocalArc.arcAtMark,
    ``Brent.Paper2.Geometry.LocalArc.arcAtMark_algebraMap,
    ``Brent.Paper2.Geometry.LocalArc.witness_survives,
    ``Brent.Paper2.Ambient.QSeriesUniqueness.initial_value_unique,
    ``Brent.Paper2.Ambient.QSeriesUniqueness.invariant_of_zero_derivative,
    ``Brent.Paper2.Ambient.QSeriesRational.Close,
    ``Brent.Paper2.Ambient.QSeriesRational.add_close,
    ``Brent.Paper2.Ambient.QSeriesRational.neg_close,
    ``Brent.Paper2.Ambient.QSeriesRational.mul_close,
    ``Brent.Paper2.Ambient.QSeriesRational.unitInv,
    ``Brent.Paper2.Ambient.QSeriesRational.mul_unitInv,
    ``Brent.Paper2.Ambient.QSeriesRational.unitInv_mul,
    ``Brent.Paper2.Ambient.QSeriesRational.unitInv_constant,
    ``Brent.Paper2.Ambient.QSeriesRational.inv_close,
    ``Brent.Paper2.Ambient.FundamentalMatrix.PS,
    ``Brent.Paper2.Ambient.FundamentalMatrix.Mat,
    ``Brent.Paper2.Ambient.FundamentalMatrix.field,
    ``Brent.Paper2.Ambient.FundamentalMatrix.causal,
    ``Brent.Paper2.Ambient.FundamentalMatrix.axis,
    ``Brent.Paper2.Ambient.FundamentalMatrix.fundamental,
    ``Brent.Paper2.Ambient.FundamentalMatrix.initial,
    ``Brent.Paper2.Ambient.FundamentalMatrix.derivative_entry,
    ``Brent.Paper2.Ambient.FundamentalMatrix.unit,
    ``Brent.Paper2.Ambient.FundamentalMatrix.lifted,
    ``Brent.Paper2.Ambient.FundamentalMatrix.fundamental_solution,
    ``Brent.Paper2.Ambient.FundamentalMatrix.equationsIdeal_unit_matrix,
    ``Brent.Paper2.Ambient.FundamentalMatrix.ideal_transport,
    ``Brent.Paper2.Ambient.RationalCausality.Close,
    ``Brent.Paper2.Ambient.RationalCausality.add_close,
    ``Brent.Paper2.Ambient.RationalCausality.neg_close,
    ``Brent.Paper2.Ambient.RationalCausality.mul_close,
    ``Brent.Paper2.Ambient.RationalCausality.inv_close,
    ``Brent.Paper2.Ambient.TransportODE.initial_value_unique,
    ``Brent.Paper2.Ambient.TransportODE.invariant_of_zero_derivative,
    ``Brent.Paper2.Nonlinear.CubicSmooth.cubic,
    ``Brent.Paper2.Nonlinear.CubicSmooth.exp2,
    ``Brent.Paper2.Nonlinear.CubicSmooth.exp4,
    ``Brent.Paper2.Nonlinear.CubicSmooth.partials,
    ``Brent.Paper2.Nonlinear.CubicSmooth.monomial,
    ``Brent.Paper2.Nonlinear.CubicSmooth.partialDerivative,
    ``Brent.Paper2.Nonlinear.CubicSmooth.colPartial,
    ``Brent.Paper2.Nonlinear.CubicSmooth.colMon,
    ``Brent.Paper2.Nonlinear.CubicSmooth.macaulay,
    ``Brent.Paper2.Nonlinear.CubicSmooth.columns,
    ``Brent.Paper2.Nonlinear.CubicSmooth.minor,
    ``Brent.Paper2.Nonlinear.CubicSmooth.F,
    ``Brent.Paper2.Nonlinear.CubicSmooth.minorF,
    ``Brent.Paper2.Nonlinear.CubicSmooth.inverse_entries,
    ``Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero,
    ``Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero_cast,
    ``Brent.Paper2.Nonlinear.CubicSmooth.eval_column,
    ``Brent.Paper2.Nonlinear.CubicSmooth.no_singular,
    ``Brent.Paper2.Nonlinear.CubicSmooth.graph_diagonal,
    ``Brent.Paper2.Nonlinear.CubicSmooth.origin,
    ``Brent.Paper2.Nonlinear.OddRuling.F,
    ``Brent.Paper2.Nonlinear.OddRuling.raw,
    ``Brent.Paper2.Nonlinear.OddRuling.red,
    ``Brent.Paper2.Nonlinear.OddRuling.val,
    ``Brent.Paper2.Nonlinear.OddRuling.A,
    ``Brent.Paper2.Nonlinear.OddRuling.cg,
    ``Brent.Paper2.Nonlinear.OddRuling.p,
    ``Brent.Paper2.Nonlinear.OddRuling.M,
    ``Brent.Paper2.Nonlinear.OddRuling.R,
    ``Brent.Paper2.Nonlinear.OddRuling.Om,
    ``Brent.Paper2.Nonlinear.OddRuling.Z,
    ``Brent.Paper2.Nonlinear.OddRuling.mix,
    ``Brent.Paper2.Nonlinear.OddRuling.ell,
    ``Brent.Paper2.Nonlinear.OddRuling.mu,
    ``Brent.Paper2.Nonlinear.OddRuling.points,
    ``Brent.Paper2.Nonlinear.OddRuling.boundaryPoints,
    ``Brent.Paper2.Nonlinear.OddRuling.selected,
    ``Brent.Paper2.Nonlinear.OddRuling.denominator_units,
    ``Brent.Paper2.Nonlinear.OddRuling.root_values]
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

#print axioms Brent.ringKrullDim_le_of_maximalIdeal_le
#print axioms Brent.coeff_zero_eq'
#print axioms Brent.mem_idealOfVars_iff
#print axioms Brent.idealOfVars_eq_ker
#print axioms Brent.idealOfVars_isMaximal
#print axioms Brent.AffineGerm
#print axioms Brent.killFirst
#print axioms Brent.killFirst_comp
#print axioms Brent.killFirst_all
#print axioms Brent.killFirst_ker_isPrime
#print axioms Brent.killFirst_ker_lt
#print axioms Brent.killFirst_ker_last
#print axioms Brent.le_idealOfVars_height
#print axioms Brent.le_ringKrullDim_affineGerm
#print axioms Brent.axisJet
#print axioms Brent.fst_axisJet
#print axioms Brent.snd_axisJet
#print axioms Brent.axisJet_unit
#print axioms Brent.germJet
#print axioms Brent.germJet_algebraMap
#print axioms Brent.constantCoeff_eq_zero_of_mk'_mem
#print axioms Brent.fst_germJet_of_mem
#print axioms Brent.sub_linear_mem_sq
#print axioms Brent.mem_sq_of_germJet
#print axioms Brent.Paper2.Geometry.FullRankFamily.surjective_of_selected_minor
#print axioms Brent.Paper2.Geometry.FullRankFamily.dimension_from_formal_family
#print axioms Brent.Paper2.Geometry.CoordinatePrimeChain.S
#print axioms Brent.Paper2.Geometry.CoordinatePrimeChain.chain
#print axioms Brent.Paper2.Geometry.CoordinatePrimeChain.chain_length
#print axioms Brent.Paper2.Geometry.CoordinatePrimeChain.chain_head
#print axioms Brent.Paper2.Geometry.FormalFamilyChain.exists_chain
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_comp
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.specializeFirst_all
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.step_strict
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.chain
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.chain_last
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.height_eval
#print axioms Brent.Paper2.Geometry.RationalClosedPoint.local_eq_global
#print axioms Brent.Paper2.Geometry.Specialization.ker_le_of_dominant_divisor
#print axioms Brent.Paper2.Geometry.Specialization.strict_primes_of_dominant_divisor
#print axioms Brent.Paper2.Geometry.Specialization.minor_nonzero
#print axioms Brent.Paper2.Geometry.LocalArc.denominators_unit
#print axioms Brent.Paper2.Geometry.LocalArc.arcAtMark
#print axioms Brent.Paper2.Geometry.LocalArc.arcAtMark_algebraMap
#print axioms Brent.Paper2.Geometry.LocalArc.witness_survives
#print axioms Brent.Paper2.Ambient.QSeriesUniqueness.initial_value_unique
#print axioms Brent.Paper2.Ambient.QSeriesUniqueness.invariant_of_zero_derivative
#print axioms Brent.Paper2.Ambient.QSeriesRational.Close
#print axioms Brent.Paper2.Ambient.QSeriesRational.add_close
#print axioms Brent.Paper2.Ambient.QSeriesRational.neg_close
#print axioms Brent.Paper2.Ambient.QSeriesRational.mul_close
#print axioms Brent.Paper2.Ambient.QSeriesRational.unitInv
#print axioms Brent.Paper2.Ambient.QSeriesRational.mul_unitInv
#print axioms Brent.Paper2.Ambient.QSeriesRational.unitInv_mul
#print axioms Brent.Paper2.Ambient.QSeriesRational.unitInv_constant
#print axioms Brent.Paper2.Ambient.QSeriesRational.inv_close
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.PS
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.Mat
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.field
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.causal
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.axis
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.fundamental
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.initial
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.derivative_entry
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.unit
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.lifted
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.fundamental_solution
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.equationsIdeal_unit_matrix
#print axioms Brent.Paper2.Ambient.FundamentalMatrix.ideal_transport
#print axioms Brent.Paper2.Ambient.RationalCausality.Close
#print axioms Brent.Paper2.Ambient.RationalCausality.add_close
#print axioms Brent.Paper2.Ambient.RationalCausality.neg_close
#print axioms Brent.Paper2.Ambient.RationalCausality.mul_close
#print axioms Brent.Paper2.Ambient.RationalCausality.inv_close
#print axioms Brent.Paper2.Ambient.TransportODE.initial_value_unique
#print axioms Brent.Paper2.Ambient.TransportODE.invariant_of_zero_derivative
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.cubic
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.exp2
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.exp4
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.partials
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.monomial
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.partialDerivative
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.colPartial
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.colMon
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.macaulay
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.columns
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.minor
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.F
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.minorF
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.inverse_entries
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.minor_nonzero_cast
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.eval_column
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.no_singular
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.graph_diagonal
#print axioms Brent.Paper2.Nonlinear.CubicSmooth.origin
#print axioms Brent.Paper2.Nonlinear.OddRuling.F
#print axioms Brent.Paper2.Nonlinear.OddRuling.raw
#print axioms Brent.Paper2.Nonlinear.OddRuling.red
#print axioms Brent.Paper2.Nonlinear.OddRuling.val
#print axioms Brent.Paper2.Nonlinear.OddRuling.A
#print axioms Brent.Paper2.Nonlinear.OddRuling.cg
#print axioms Brent.Paper2.Nonlinear.OddRuling.p
#print axioms Brent.Paper2.Nonlinear.OddRuling.M
#print axioms Brent.Paper2.Nonlinear.OddRuling.R
#print axioms Brent.Paper2.Nonlinear.OddRuling.Om
#print axioms Brent.Paper2.Nonlinear.OddRuling.Z
#print axioms Brent.Paper2.Nonlinear.OddRuling.mix
#print axioms Brent.Paper2.Nonlinear.OddRuling.ell
#print axioms Brent.Paper2.Nonlinear.OddRuling.mu
#print axioms Brent.Paper2.Nonlinear.OddRuling.points
#print axioms Brent.Paper2.Nonlinear.OddRuling.boundaryPoints
#print axioms Brent.Paper2.Nonlinear.OddRuling.selected
#print axioms Brent.Paper2.Nonlinear.OddRuling.denominator_units
#print axioms Brent.Paper2.Nonlinear.OddRuling.root_values
