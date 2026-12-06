import Brent.Paper2.Nonlinear.DonorDeterminantRemainderRows
import Mathlib.Tactic.NormNum

/-! The two original donor remainder factorizations follow from the
bounded source-coordinate certificates with explicit characteristic-zero cancellation. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open PhysicalSource SourceAlternating
open DonorDeterminantSourceBridge DonorDeterminantQuotientData
open DonorDeterminantRemainderData DonorDeterminantRemainderRows
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem remainder0_factor (p : Base K) :
    remainder0 p=common p*prototype0 p := by
  have hc : (fun i : Fin 5 => 24*coeffP p i) =
      fun i => (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
        DonorDeterminantSourceData.evaluation (clearedGraphCoefficients p i) p.s p.r :=
    funext (sampled_coefficients p)
  have hr := congrArg (QuarticQuadraticRemainder.constantCoordinate p.A (cgNum p) (cgDen p)) hc
  rw [QuarticQuadraticRemainder.constant_mul,
    QuarticQuadraticRemainder.constant_mul,constant_evaluation] at hr
  change 24*remainder0 p = (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
    DonorDeterminantSourceData.evaluation (constantRow p) p.s p.r at hr
  have hrows : constantRow p =
      fun j => (24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p)*squareCoefficients p j :=
    funext (constant_factor p)
  rw [hrows,DonorDeterminantSourceData.evaluation_mul,source_square_expansion] at hr
  apply mul_left_cancel₀ (show (24 : K) ≠ 0 by norm_num)
  calc
    24*remainder0 p = _ := hr
    _ = 24*(common p*prototype0 p) := by
      simp only [common]
      ring

theorem remainder1_factor (p : Base K) :
    remainder1 p=common p*prototype1 p := by
  have hc : (fun i : Fin 5 => 24*coeffP p i) =
      fun i => (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
        DonorDeterminantSourceData.evaluation (clearedGraphCoefficients p i) p.s p.r :=
    funext (sampled_coefficients p)
  have hr := congrArg (QuarticQuadraticRemainder.linearCoordinate p.A (cgNum p) (cgDen p)) hc
  rw [QuarticQuadraticRemainder.linear_mul,
    QuarticQuadraticRemainder.linear_mul,linear_evaluation] at hr
  change 24*remainder1 p = (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
    DonorDeterminantSourceData.evaluation (linearRow p) p.s p.r at hr
  have hrows : linearRow p =
      fun j => (24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p)*squareCoefficients p j :=
    funext (linear_factor p)
  rw [hrows,DonorDeterminantSourceData.evaluation_mul,source_square_expansion] at hr
  apply mul_left_cancel₀ (show (24 : K) ≠ 0 by norm_num)
  calc
    24*remainder1 p = _ := hr
    _ = 24*(common p*prototype1 p) := by
      simp only [common]
      ring

theorem actual_pencil_remainder (p : Base K) :
    remainder0 p*v1 p=remainder1 p*v0 p := by
  rw [remainder0_factor,remainder1_factor,mul_assoc,mul_assoc,graph_proportionality]


end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
