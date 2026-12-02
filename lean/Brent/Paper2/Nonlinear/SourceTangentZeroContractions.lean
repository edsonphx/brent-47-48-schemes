import Brent.Paper2.Nonlinear.SourceTangentBoundaryWedgeData
import Brent.Paper2.Nonlinear.SourceTangentGraphFactors

/-! The original upper source block and the three receiving diagonal
entries contracted against the certified odd boundary wedge. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary SourceTangentBoundaryWedge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def zeroBracketScale (b : Base K) : K :=
  b.s*b.r^2*(b.T-1)*(b.A+b.T)*k b*(b.A-b.T) /
    (128*b.T^2*b.z*(b.z+1)*(b.w+b.z)*G b)

def bracketCoreValue (b : Base K) : K := -zeroBracketScale b*bracketGraph b

def h1ContractionValue (b : Base K) : K :=
  b.s*b.r^2*(b.T-1)*(b.A-b.T)*(b.A+b.T)*k b/(32*b.T*(b.z+1))

theorem h1_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, ∑ j : Fin 4, wedgeValue b i j*H (flip b) 1 i j) =
      h1ContractionValue b := by
  have hs := sourceDen_ne_zero b u
  have hd : sourceDen (flip b) = -sourceDen b := by
    simp [sourceDen, PhysicalSource.flip, k]
    ring
  simp only [H, hd]
  simp [wedgeValue, wedgeScale, cross23, cross32, q0, q1, q2, q3,
    EtaPolynomialFactorization.j5, EtaPolynomialFactorization.j6,
    EtaPolynomialFactorization.j12, EtaPolynomialFactorization.j13,
    h1ContractionValue, Hpoly, H1, PhysicalSource.flip, k,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, hs]
  simp [sourceDen, k] <;> ring

theorem diagonal1_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, wedgeValue b i i*Eprime (flip b) 1 i) =
      -zeroBracketScale b*(b.z+2)*(hn b*f b+4*b.T*(b.w+b.z)*G b) := by
  change (∑ i : Fin 4, wedgeValue b i i*Eprime b 1 i) = _
  simp [wedgeValue, wedgeScale, zeroBracketScale,
    Eprime, Eraw, pair, reflectScale, k,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, u.z2, u.w, u.wz, u.G]
  simp [hn, tr, BN, G, G0, k, f, W, PhysicalSource.L] <;> ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
