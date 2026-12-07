import Brent.Paper2.Nonlinear.DonorDeterminantSourceFactor
import Brent.Paper2.Nonlinear.DonorDeterminantPolynomial

/-! The source-coordinate quotient binds to the original donor pencil
and to each of its original row-multilinear determinant coefficients. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceBridge
open PhysicalSource DonorPolynomial WeightedDiagonalDeterminant
open DonorDeterminantQuotientData DonorDeterminantSourceFactor
open Receiving.RulingDeterminant
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphCoefficients (p : Base K) (t : K) : Fin 13 → K :=
  sourceCoefficients p.A p.T t (DonorEvenPencilDeterminant.weights p)
    (DonorEvenPencilDeterminant.diagonal p 1 t)

def clearedGraphCoefficients (p : Base K) (i : Fin 5) : Fin 13 → K :=
  fun j => QuarticCoefficientSampling.clearedCoefficients
    (fun t => graphCoefficients p t j) i

theorem original_pencil_factor (p : Base K) (t : K) :
    P p 0+t • P p 1 = (p.z+1) •
      shifted (smallH0 p+t • smallH1 p) (DonorEvenPencilDeterminant.weights p)
        (fun i => ((p.s+p.r)*(p.s*p.r+1))*DonorEvenPencilDeterminant.diagonal p 1 t i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,rowWeight,smallH,graphPoly,shifted,DonorEvenPencilDeterminant.weights,
      DonorReferenceDeterminant.referenceWeights,DonorEvenPencilDeterminant.diagonal,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem determinant_expansion (p : Base K) (t : K) :
    (P p 0+t • P p 1).det =
      (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
        DonorDeterminantSourceData.evaluation (graphCoefficients p t) p.s p.r := by
  rw [original_pencil_factor,Matrix.det_smul,Fintype.card_fin,weighted_source_expansion]
  simp only [graphCoefficients,mul_assoc]

theorem pencil_evaluation (B C : M4 (K := K)) (t : K) :
    SmallDet.det4 (B+t • C) =
      QuarticCoefficientSampling.evaluation (coefficient B C) t := by
  have h := congrArg (Polynomial.eval t) (pencil_expansion B C)
  simpa [QuarticCoefficientSampling.evaluation,SmallDet.det4,SmallDet.det3,
    Fin.sum_univ_succ,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.map_apply,smul_eq_mul,Fin.succAbove,Fin.castSucc,Fin.succ,add_assoc,mul_comm t] using h

theorem sampled_coefficients (p : Base K) (i : Fin 5) :
    24*coeffP p i =
      (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
        DonorDeterminantSourceData.evaluation (clearedGraphCoefficients p i) p.s p.r := by
  calc
    _ = QuarticCoefficientSampling.clearedCoefficients
        (fun t => SmallDet.det4 (P p 0+t • P p 1)) i := by
      have he : (fun t => SmallDet.det4 (P p 0+t • P p 1)) =
          QuarticCoefficientSampling.evaluation (coeffP p) :=
        funext (pencil_evaluation (P p 0) (P p 1))
      rw [he]
      exact (QuarticCoefficientSampling.cleared_evaluation (coeffP p) i).symm
    _ = QuarticCoefficientSampling.clearedCoefficients
        (fun t => (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*
          DonorDeterminantSourceData.evaluation (graphCoefficients p t) p.s p.r) i := by
      apply congrArg (fun f : K → K => QuarticCoefficientSampling.clearedCoefficients f i)
      funext t
      rw [SmallDet.det4_eq,determinant_expansion]
    _ = _ := by
      simpa only [clearedGraphCoefficients] using
        (QuarticCoefficientSampling.cleared_mul
          ((p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2)
          (fun t => DonorDeterminantSourceData.evaluation (graphCoefficients p t) p.s p.r) i).trans
        (congrArg (fun a : K => (p.z+1)^4*((p.s+p.r)*(p.s*p.r+1))^2*a)
          (sampling_evaluation (graphCoefficients p) p.s p.r i))

end Brent.Paper2.Nonlinear.DonorDeterminantSourceBridge
