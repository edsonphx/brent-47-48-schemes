import Brent.Paper2.Nonlinear.SourceAdjugateFrame

/-! Certify the four diagonal-pencil coefficients once, then expose the
compact source quotient as a sum of four scalar products. The original
physical matrices and the source factorization theorem remain unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFrame
open PhysicalSource SpectralCofactorSource
open scoped BigOperators

private theorem adjCoeff_diagonal {K : Type*} [CommRing K] (a b : Fin 4 → K) (i : Fin 4) :
    adjCoeff (Matrix.diagonal a) (Matrix.diagonal b) i =
      Matrix.diagonal (fun j => minorCoeff
        ((Matrix.diagonal a).submatrix j.succAbove j.succAbove)
        ((Matrix.diagonal b).submatrix j.succAbove j.succAbove) i) := by
  have hd : (Matrix.diagonal a).map (Polynomial.C : K →+* Polynomial K) +
      (Polynomial.X : Polynomial K) • (Matrix.diagonal b).map Polynomial.C =
      Matrix.diagonal (fun j => Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j)) := by
    ext j k
    by_cases h : j = k <;> simp [Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,h]
  ext j k
  by_cases h : j = k
  · subst k
    simp only [Matrix.diagonal_apply_eq,adjCoeff,pow_add,← mul_pow]
    simp
  · simp only [Matrix.diagonal_apply_ne _ h]
    rw [adjCoeff_as_coefficient]
    simp only [Matrix.map_apply,hd,adj4_eq_adjugate,Matrix.adjugate_diagonal]
    simp [h]

variable {K : Type*} [Field K] [CharZero K]

def diagonalCoefficients (b : Base K) (i : Fin 4) : Fin 4 → K :=
  let A := b.A
  let p := b.T+1
  let q := b.A-b.T
  (![![-A^3*p*q,0,0,0],
      ![A^2*(q^2-A*p^2),A^2*p*q,A^2*q,-A^2*p],
      ![A^2*p*q,A*(A*p^2-q^2),A^2*p,A*q],
      ![0,-A*p*q,0,0]] : Fin 4 → Fin 4 → K) i

theorem coefficient_diagonal (b : Base K) (i : Fin 4) :
    adjCoeff (SourceAdjugateFrame.constant b) (SourceAdjugateFrame.linear b) i =
      Matrix.diagonal (diagonalCoefficients b i) := by
  rw [SourceAdjugateFrame.constant,SourceAdjugateFrame.linear,adjCoeff_diagonal]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [minorCoeff,row,SmallDet.det3,diagonalCoefficients,
      evenPencilDirections,Matrix.submatrix_apply,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem quotient_entry (b : Base K) (i j k : Fin 4) :
    SourceAdjugateFrame.quotient b i j k =
      (2*b.A*b.T)*∑ t : Fin 4,
        EvenPencilFrame.rightCofactor (evenPencilFrame b) j t *
          diagonalCoefficients b i t * EvenPencilFrame.leftCofactor (evenPencilFrame b) t k := by
  rw [SourceAdjugateFrame.quotient,coefficient_diagonal,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFrame
