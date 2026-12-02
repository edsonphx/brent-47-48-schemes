import Brent.Paper2.Nonlinear.ReceivingCofactorSourceExpansion
import Brent.Paper2.Nonlinear.ReceivingCofactorLeadingSamples
import Brent.Paper2.Nonlinear.ReceivingCofactorMixedLinearSamples
import Brent.Paper2.Nonlinear.ReceivingCofactorMixedQuadraticSamples

/-! The three original compact cofactor proportionalities, reconstructed
at arbitrary source coordinates from the nine exact source evaluations.
Only fixed nonzero integers are cancelled; all graph and source factors
remain explicit, including the singular source-divisor locus. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorProportionality
open PhysicalSource ReceivingCofactorFrame ReceivingCofactorSourcePolynomial
open ReceivingCofactorSourceExpansion ReceivingCofactorGraphData
open ReceivingCofactorGraphSamples RulingDeterminant SourceParityInterpolation
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false

private theorem sample03_value (b : Base K) (i : Fin 9) :
    sampleValue (coefficients03 b) i=numeratorDifference (sample b i) 0 3 := by
  simpa only [sampleValue,sample,coefficients03_sourceBase] using
    (difference03_expansion (sample b i)).symm

private theorem sample13_value (b : Base K) (i : Fin 9) :
    sampleValue (coefficients13 b) i=2*numeratorDifference (sample b i) 1 3 := by
  simpa only [sampleValue,sample,coefficients13_sourceBase] using
    (difference13_expansion (sample b i)).symm

private theorem sample02_value (b : Base K) (i : Fin 9) :
    sampleValue (coefficients02 b) i=2*numeratorDifference (sample b i) 0 2 := by
  simpa only [sampleValue,sample,coefficients02_sourceBase] using
    (difference02_expansion (sample b i)).symm

private theorem sample_square_value (b : Base K) (i : Fin 9) :
    sampleValue (sourceSquareCoefficients b) i=
      (sample b i).s*(sample b i).r^4*
        ReceivingAdjugateFrame.divisor (sample b i)*sourceSquareRoot (sample b i) := by
  simpa only [sampleValue,sample,sourceSquareCoefficients_sourceBase] using
    sourceSquare_expansion (sample b i)

private theorem leading_coefficient_samples (b : Base K) (i : Fin 9) :
    sampleValue (b.z • coefficients03 b) i=
      sampleValue ((amplitude b*ratioDen b) • sourceSquareCoefficients b) i := by
  simp only [sampleValue,value_smul]
  change b.z*sampleValue (coefficients03 b) i=
    (amplitude b*ratioDen b)*sampleValue (sourceSquareCoefficients b) i
  rw [sample03_value,sample_square_value]
  have h := leading_samples b i
  change b.z*numeratorDifference (sample b i) 0 3=
    numeratorFactor (sample b i)*ratioDen b at h
  have ha : amplitude (sample b i)=amplitude b := rfl
  rw [numeratorFactor,ha] at h
  linear_combination h

private theorem linear_coefficient_samples (b : Base K) (i : Fin 9) :
    sampleValue (b.z • coefficients13 b) i=
      sampleValue ((2*amplitude b*ratioNum b) • sourceSquareCoefficients b) i := by
  simp only [sampleValue,value_smul]
  change b.z*sampleValue (coefficients13 b) i=
    (2*amplitude b*ratioNum b)*sampleValue (sourceSquareCoefficients b) i
  rw [sample13_value,sample_square_value]
  have h := mixed_linear_samples b i
  change b.z*numeratorDifference (sample b i) 1 3=
    numeratorFactor (sample b i)*ratioNum b at h
  have ha : amplitude (sample b i)=amplitude b := rfl
  rw [numeratorFactor,ha] at h
  linear_combination 2*h

private theorem quadratic_coefficient_samples (b : Base K) (i : Fin 9) :
    sampleValue ((SourceAlternating.cgDen b*b.z) • coefficients02 b) i=
      sampleValue ((2*amplitude b*(SourceAlternating.cgNum b*ratioDen b+
        b.A*SourceAlternating.cgDen b*ratioNum b)) • sourceSquareCoefficients b) i := by
  simp only [sampleValue,value_smul]
  change (SourceAlternating.cgDen b*b.z)*sampleValue (coefficients02 b) i=
    (2*amplitude b*(SourceAlternating.cgNum b*ratioDen b+
      b.A*SourceAlternating.cgDen b*ratioNum b))*
        sampleValue (sourceSquareCoefficients b) i
  rw [sample02_value,sample_square_value]
  have h := mixed_quadratic_samples b i
  change SourceAlternating.cgDen b*b.z*numeratorDifference (sample b i) 0 2=
    numeratorFactor (sample b i)*(SourceAlternating.cgNum b*ratioDen b+
      b.A*SourceAlternating.cgDen b*ratioNum b) at h
  have ha : amplitude (sample b i)=amplitude b := rfl
  rw [numeratorFactor,ha] at h
  linear_combination 2*h

/-- The original leading cofactor numerator is proportional to the
original boundary denominator, for arbitrary source coordinates. -/
theorem numerator03_factor (b : Base K) :
    b.z*numeratorDifference b 0 3=numeratorFactor b*ratioDen b := by
  have h := eq_of_samples (b.z • coefficients03 b)
    ((amplitude b*ratioDen b) • sourceSquareCoefficients b)
    (leading_coefficient_samples b) b.s b.r
  simp only [value_smul] at h
  rw [← difference03_expansion,sourceSquare_expansion] at h
  dsimp only [numeratorFactor]
  linear_combination h

/-- The first mixed cofactor numerator uses the same original factor. -/
theorem numerator13_factor (b : Base K) :
    b.z*numeratorDifference b 1 3=numeratorFactor b*ratioNum b := by
  have h := eq_of_samples (b.z • coefficients13 b)
    ((2*amplitude b*ratioNum b) • sourceSquareCoefficients b)
    (linear_coefficient_samples b) b.s b.r
  simp only [value_smul] at h
  rw [← difference13_expansion,sourceSquare_expansion] at h
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  dsimp only [numeratorFactor]
  linear_combination h

/-- The second mixed cofactor relation retains the original graph
denominator, so no graph unit is assumed or cancelled. -/
theorem numerator02_factor (b : Base K) :
    SourceAlternating.cgDen b*b.z*numeratorDifference b 0 2=
      numeratorFactor b*(SourceAlternating.cgNum b*ratioDen b+
        b.A*SourceAlternating.cgDen b*ratioNum b) := by
  have h := eq_of_samples ((SourceAlternating.cgDen b*b.z) • coefficients02 b)
    ((2*amplitude b*(SourceAlternating.cgNum b*ratioDen b+
      b.A*SourceAlternating.cgDen b*ratioNum b)) • sourceSquareCoefficients b)
    (quadratic_coefficient_samples b) b.s b.r
  simp only [value_smul] at h
  rw [← difference02_expansion,sourceSquare_expansion] at h
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  dsimp only [numeratorFactor]
  linear_combination h

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorProportionality
