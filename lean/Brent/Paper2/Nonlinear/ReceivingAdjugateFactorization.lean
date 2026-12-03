import Brent.Paper2.Nonlinear.AdjugatePencilGauge
import Brent.Paper2.Nonlinear.AdjugatePencilTranslation
import Brent.Paper2.Nonlinear.PencilCoefficientData
import Brent.Paper2.Nonlinear.SourceAdjugateFactorization

/-! Reconstruct every original receiving adjugate coefficient with its
source factor retained. All graph scalars remain opaque, and no source
factor, determinant, or coefficient is inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingAdjugateFactorization
open PhysicalSource SourceEvenDet SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

def divisor (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)

def rowGauge (b : Base K) : M4 (K := K) :=
  Matrix.diagonal (recvWeight b)

def graphQuotient (b : Base K) (h : Fin 2) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  if h=0 then
    ![(w+z)*(z+2)*(A-T),
      -(T+1)*(w+z)*(z+2)*A*W b,
      L b,-(T+1)*(w+z)*(z+2)*A*(A-T)]
  else
    ![(T+1)*(z+2)*w,
      -f b*(z+2)*w*A*(A-T),
      (T+1)*(z+2)*w*(A-T),
      -A*((T+1)^2*w*(z+2)-4*T)]

/-- The quotient of the original graph diagonal is explicit even
where the source divisor vanishes. -/
theorem graph_factor (b : Base K) (h : Fin 2) (i : Fin 4) :
    recvGraph b h i=divisor b*graphQuotient b h i := by
  fin_cases h <;> fin_cases i <;>
    simp [recvGraph,graphQuotient,divisor] <;> ring

def unshiftedConstant (b : Base K) : M4 (K := K) :=
  rowGauge b*(b.A • DonorPolynomial.smallH1 b)

def unshiftedLinear (b : Base K) : M4 (K := K) :=
  rowGauge b*(-DonorPolynomial.smallH0 b)

def constantShift (b : Base K) : M4 (K := K) :=
  (-b.A) • Matrix.diagonal (graphQuotient b 1)

def linearShift (b : Base K) : M4 (K := K) :=
  Matrix.diagonal (graphQuotient b 0)

theorem constant_binding (b : Base K) :
    b.A • recvP b 1=unshiftedConstant b+divisor b • constantShift b := by
  ext i j
  by_cases h : i=j <;>
    simp [unshiftedConstant,constantShift,rowGauge,recvP,DonorPolynomial.smallH,
      Matrix.diagonal_mul,Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply,
      smul_eq_mul,graph_factor,h] <;> ring

theorem linear_binding (b : Base K) :
    -recvP b 0=unshiftedLinear b+divisor b • linearShift b := by
  ext i j
  by_cases h : i=j <;>
    simp [unshiftedLinear,linearShift,rowGauge,recvP,DonorPolynomial.smallH,
      Matrix.diagonal_mul,Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,
      Matrix.diagonal_apply,smul_eq_mul,graph_factor,h] <;> ring

theorem unshifted_factor (b : Base K) (i : Fin 4) :
    adjCoeff (unshiftedConstant b) (unshiftedLinear b) i =
      (divisor b)^2 • (SourceAdjugateFactorization.quotient b i*adj4 (rowGauge b)) := by
  have h1 : adj4 (1 : M4 (K := K))=1 := by
    rw [adj4_eq_adjugate,Matrix.adjugate_one]
  have hg := adjCoeff_gauge (1 : K) (rowGauge b) (1 : M4 (K := K))
    (b.A • DonorPolynomial.smallH1 b) (-DonorPolynomial.smallH0 b) i
  simp only [one_smul,mul_one,one_pow,h1,one_mul] at hg
  dsimp only [unshiftedConstant,unshiftedLinear]
  rw [hg,SourceAdjugateFactorization.coefficient_factor,Matrix.smul_mul]
  rfl

/-- A polynomial receiving quotient: a gauged source term plus the
explicit cubic translation remainder. -/
noncomputable def quotient (b : Base K) (i : Fin 4) : M4 (K := K) :=
  divisor b • (SourceAdjugateFactorization.quotient b i*adj4 (rowGauge b))+
    adjCoeffShiftRemainder (unshiftedConstant b) (unshiftedLinear b)
      (constantShift b) (linearShift b) (divisor b) i

/-- Every coefficient of the original receiving adjugate pencil
retains the original source divisor, without an open-domain assumption. -/
theorem coefficient_factor (b : Base K) (i : Fin 4) :
    adjCoeff (b.A • recvP b 1) (-recvP b 0) i=divisor b • quotient b i := by
  rw [constant_binding,linear_binding,adjCoeff_add_smul_remainder,unshifted_factor]
  simp only [quotient,smul_add,smul_smul,pow_two]

end Brent.Paper2.Nonlinear.Receiving.ReceivingAdjugateFactorization
