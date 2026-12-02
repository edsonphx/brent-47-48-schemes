import Brent.Paper2.Nonlinear.DonorPencilPolynomialData
import Brent.Paper2.Nonlinear.PencilCoefficientData
import Brent.Paper2.Nonlinear.EvenBoundaryDet

/-! Exact reduced polynomial coefficients and diagonal scales of the
original physical donor. The formulas are shared by the independent
binding and cofactor certificates. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial

open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def graphDen (b : Base K) : K :=
  G b*(b.w+b.z)*(b.z+2)*b.w*(b.z+1)
def denominator (b : Base K) : K := 8*sourceDen b*graphDen b
def rowScale (b : Base K) : Fin 4 → K :=
  ![b.w*(b.A+1)*k b*(b.w+b.z)*(b.z+2),
    b.w*k b*(b.w+b.z)*(b.z+2)*G b,
    b.w*G b,b.T*(b.w+b.z)*G b]
def colScale (b : Base K) : Fin 4 → K :=
  ![b.A,k b,b.A*k b,b.A+1]
theorem graphDen_ne (b : Base K) (u : UnitOpen b) :
    graphDen b≠0 := by
  simp [graphDen,u.G,u.wz,u.z2,u.w,u.z1]

theorem denominator_ne (b : Base K) (u : UnitOpen b) :
    denominator b≠0 := by
  simp [denominator,sourceDen_ne_zero b u,graphDen_ne b u]

theorem rowScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    rowScale b i≠0 := by
  fin_cases i <;> simp [rowScale,k,u.w,u.A1,u.k,u.wz,u.z2,u.G,u.T]

theorem colScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    colScale b i≠0 := by
  fin_cases i <;> simp [colScale,k,u.A,u.A1,u.k]

theorem rowScale_flip (b : Base K) : rowScale (flip b)=rowScale b := rfl
theorem colScale_flip (b : Base K) : colScale (flip b)=colScale b := rfl
theorem denominator_flip (b : Base K) :
    denominator (flip b)= -denominator b := by
  rw [denominator,sourceDen_flip]
  change 8*(-sourceDen b)*graphDen b= -(8*sourceDen b*graphDen b)
  ring


end Brent.Paper2.Nonlinear.DonorPolynomial
