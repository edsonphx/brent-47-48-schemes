import Brent.Paper2.Nonlinear.AdjugatePencilGauge
import Brent.Paper2.Nonlinear.ReducedEvenPencilFactorization

/-! Compact coefficients of the original source adjugate. The two
physical frames remain opaque while the coefficient operation is
applied only to a diagonal pencil. No source factor is cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFrame
open PhysicalSource DonorPolynomial SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

def constant (b : Base K) : M4 (K := K) :=
  Matrix.diagonal (evenPencilDirections b 0 b.A)

def linear (b : Base K) : M4 (K := K) :=
  Matrix.diagonal (evenPencilDirections b (-1) 0)

theorem constant_binding (b : Base K) :
    b.A • smallH1 b =
      EvenPencilFrame.leftFrame (evenPencilFrame b) * constant b *
        EvenPencilFrame.rightFrame (evenPencilFrame b) := by
  simpa only [constant,zero_smul,zero_add] using reduced_even_two_sided b 0 b.A

theorem linear_binding (b : Base K) :
    -smallH0 b =
      EvenPencilFrame.leftFrame (evenPencilFrame b) * linear b *
        EvenPencilFrame.rightFrame (evenPencilFrame b) := by
  simpa only [linear,neg_one_smul,zero_smul,add_zero] using
    reduced_even_two_sided b (-1) 0

def quotient (b : Base K) (i : Fin 4) : M4 (K := K) :=
  (2*b.A*b.T) •
    (EvenPencilFrame.rightCofactor (evenPencilFrame b) *
      adjCoeff (constant b) (linear b) i *
        EvenPencilFrame.leftCofactor (evenPencilFrame b))

/-- All 64 original source coefficient entries are reconstructed by
one diagonal-pencil identity, including on the singular source divisor. -/
theorem coefficient_factor (b : Base K) (i : Fin 4) :
    adjCoeff (b.A • smallH1 b) (-smallH0 b) i =
      ((b.s+b.r)*(b.s*b.r+1))^2 • quotient b i := by
  rw [constant_binding,linear_binding]
  have h := adjCoeff_gauge (1 : K)
    (EvenPencilFrame.leftFrame (evenPencilFrame b))
    (EvenPencilFrame.rightFrame (evenPencilFrame b))
    (constant b) (linear b) i
  simp only [one_smul,one_pow] at h
  rw [h]
  simp only [adj4_eq_adjugate,EvenPencilFrame.rightFrame_adjugate,
    EvenPencilFrame.leftFrame_adjugate,evenPencilFrame_volume,
    evenPencilFrame_energy,quotient,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  ring

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFrame
