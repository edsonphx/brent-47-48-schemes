import Brent.Paper2.Nonlinear.PhysicalPencilAlternatingTransfer
import Brent.Paper2.Nonlinear.PfaffianAdjugateIdentity
import Brent.Paper2.Nonlinear.MatrixAdjugateCoefficientTransfer

/-! The fourth source factor in the original receiving cofactor.
The scalar weight is retained, so the statement includes singular
source factors and does not add a graph-open or regularity premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorFrame
open PhysicalSource SourceAlternating SpectralCofactorSource
open PhysicalPencilAlternatingTransfer
open ReceivingAdjugateFrame (divisor)
variable {K : Type*} [Field K] [CharZero K]

def leftConstant (b : Base K) : M4 (K := K) := leftNumerator b 0 b.A
def leftLinear (b : Base K) : M4 (K := K) := leftNumerator b (-1) 0
def rightConstant (b : Base K) : M4 (K := K) := rightNumerator b 0 b.A
def rightLinear (b : Base K) : M4 (K := K) := rightNumerator b (-1) 0
def leftScale (b : Base K) : K := -b.r*G b*b.w*(b.w+b.z)
def rightScale (b : Base K) : K := 4*b.r*b.A*b.T
def weight (b : Base K) : K := -(leftScale b*rightScale b)

def cofactorCoefficient (b : Base K) (i j : Fin 4) : K :=
  Matrix.trace (adjCoeff (p0 b) (p1 b) i *
    PfaffianAdjugate.adj (entries (rr b)) *
      (adjCoeff (p0 b) (p1 b) j).transpose * tiny b)

def numeratorCoefficient (b : Base K) (i j : Fin 4) : K :=
  Matrix.trace (adjCoeff (leftConstant b) (leftLinear b) i *
    (adjCoeff (rightConstant b) (rightLinear b) j).transpose)

def cofactorDifference (b : Base K) (i j : Fin 4) : K :=
  cofactorCoefficient b i j-cofactorCoefficient (flip b) i j

def numeratorDifference (b : Base K) (i j : Fin 4) : K :=
  numeratorCoefficient b i j-numeratorCoefficient (flip b) i j

theorem weight_formula (b : Base K) :
    weight b=4*b.r^2*b.A*b.T*G b*b.w*(b.w+b.z) := by
  dsimp only [weight,leftScale,rightScale]
  ring

theorem coefficient_zero (b : Base K) (i : Fin 4) (h : divisor b=0) :
    adjCoeff (p0 b) (p1 b) i=0 := by
  change adjCoeff (b.A • SourceEvenDet.recvP b 1) (-SourceEvenDet.recvP b 0) i=0
  rw [ReceivingAdjugateFrame.coefficient_factor,h,zero_smul]

private theorem left_constant (b : Base K) :
    rr b*p0 b=divisor b • leftConstant b := by
  simpa only [combination,p0,leftConstant,zero_smul,zero_add] using
    PhysicalPencilAlternatingTransfer.left_transfer b 0 b.A

private theorem left_linear (b : Base K) :
    rr b*p1 b=divisor b • leftLinear b := by
  simpa only [combination,p1,leftLinear,neg_one_smul,zero_smul,add_zero] using
    PhysicalPencilAlternatingTransfer.left_transfer b (-1) 0

private theorem right_constant (b : Base K) :
    p0 b*PfaffianAdjugate.adj (entries (tiny b))=
      divisor b • rightConstant b := by
  simpa only [combination,p0,rightConstant,zero_smul,zero_add] using
    PhysicalPencilAlternatingTransfer.right_transfer b 0 b.A

private theorem right_linear (b : Base K) :
    p1 b*PfaffianAdjugate.adj (entries (tiny b))=
      divisor b • rightLinear b := by
  simpa only [combination,p1,rightLinear,neg_one_smul,zero_smul,add_zero] using
    PhysicalPencilAlternatingTransfer.right_transfer b (-1) 0

/-- The common fourth power follows from alternating transfer and
adjugate multiplicativity, without expanding a cofactor polynomial. -/
theorem cofactor_factor (b : Base K) (i j : Fin 4) :
    weight b*cofactorCoefficient b i j=
      (divisor b)^4*numeratorCoefficient b i j := by
  have hO : adj4 (rr b)=(leftScale b*divisor b) •
      PfaffianAdjugate.adj (entries (rr b)) := by
    have h := PfaffianAdjugate.adj4_skew (entries (rr b))
    change adj4 (rr b)=SkewProduct.pf (entries (rr b)) •
      PfaffianAdjugate.adj (entries (rr b)) at h
    simpa only [rr_pf,leftScale] using h
  have hZ : adj4 (PfaffianAdjugate.adj (entries (tiny b)))=
      (rightScale b*divisor b) • tiny b := by
    have h := PfaffianAdjugate.adj4_adj (entries (tiny b))
    change adj4 (PfaffianAdjugate.adj (entries (tiny b)))=
      SkewProduct.pf (entries (tiny b)) • tiny b at h
    simpa only [tiny_pf,rightScale] using h
  have hL := MatrixAdjugateCoefficientTransfer.left_transfer
    (p0 b) (p1 b) (rr b) (PfaffianAdjugate.adj (entries (rr b)))
    (leftConstant b) (leftLinear b) (divisor b) (leftScale b) i
    hO (left_constant b) (left_linear b) (coefficient_zero b i)
  have hR := MatrixAdjugateCoefficientTransfer.right_transfer
    (p0 b) (p1 b) (PfaffianAdjugate.adj (entries (tiny b))) (tiny b)
    (rightConstant b) (rightLinear b) (divisor b) (rightScale b) j
    hZ (right_constant b) (right_linear b) (coefficient_zero b j)
  have h := MatrixAdjugateCoefficientTransfer.trace_product_of_transfers
    (adjCoeff (p0 b) (p1 b) i) (adjCoeff (p0 b) (p1 b) j)
    (adjCoeff (leftConstant b) (leftLinear b) i)
    (adjCoeff (rightConstant b) (rightLinear b) j)
    (PfaffianAdjugate.adj (entries (rr b))) (tiny b)
    (leftScale b) (rightScale b) (divisor b) (tiny_transpose b) hL hR
  change (leftScale b*rightScale b)*cofactorCoefficient b i j=
    -(divisor b)^4*numeratorCoefficient b i j at h
  have hw : leftScale b*rightScale b= -weight b := by
    simp only [weight,neg_neg]
  rw [hw] at h
  simpa only [neg_mul,neg_inj] using h

theorem divisor_flip (b : Base K) : divisor (flip b)= -divisor b := by
  simp only [divisor,PhysicalSource.flip]
  ring

theorem weight_flip (b : Base K) : weight (flip b)=weight b := by
  have hG : G (flip b)=G b := rfl
  simp only [weight_formula,hG]
  change 4*(-b.r)^2*b.A*b.T*G b*b.w*(b.w+b.z)=
    4*b.r^2*b.A*b.T*G b*b.w*(b.w+b.z)
  ring

/-- The two original parity blocks have the same retained scalar. -/
theorem difference_factor (b : Base K) (i j : Fin 4) :
    weight b*cofactorDifference b i j=
      (divisor b)^4*numeratorDifference b i j := by
  have hd : (divisor (flip b))^4=(divisor b)^4 := by
    rw [divisor_flip]
    ring
  have hf := cofactor_factor (flip b) i j
  rw [weight_flip,hd] at hf
  rw [cofactorDifference,numeratorDifference,mul_sub,cofactor_factor,hf,mul_sub]

end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorFrame
