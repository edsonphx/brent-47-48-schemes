import Brent.Paper2.Nonlinear.SourceTangentAtZero
import Brent.Paper2.Nonlinear.MatrixCubicBezoutian

/-! The highest root-product coefficient of the original physical
tangent.  All matrices are the original physical source matrices;
the fixed receiving reference is the coefficient at infinity of the
same affine pencil used by `SourceTangentAtZero`. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity

open PhysicalSource GraphReflection DonorDivisionBoundary
open ParityBoundaryCoefficients EtaPolynomialFactorization SourceTangentAtZero
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def referenceMiddle (b : Base K) : M4 (K:=K) :=
  SourceTangentAtZero.adj (gram2 b)*row b 1

def polar00With (b : Base K) (J : Base K → M4 (K:=K))
    (C : Base K → Fin 2 → M4 (K:=K)) : K :=
  (receiver b 2 * J (flip b) * C (flip b) 1+
    C b 0 * J (flip b) * receiver (flip b) 3-
    receiver b 3 * J (flip b) * C (flip b) 0-
    C b 1 * J (flip b) * receiver (flip b) 2) 0 0

def referenceBracket (b : Base K) : K :=
  (receiver b 2 * (SourceTangentAtZero.adj (weighted (flip b))*row (flip b) 1) * receiver (flip b) 3-
    receiver b 3 * (SourceTangentAtZero.adj (weighted (flip b))*row (flip b) 1) * receiver (flip b) 2) 0 0

def term01 (b : Base K) : K :=
  polar00With b referenceMiddle (fun q h => adjugate0 q*coefficient1 q h)
def term11 (b : Base K) : K :=
  polar00With b referenceMiddle (fun q h => adjugate1 q*coefficient1 q h)
def term21 (b : Base K) : K :=
  polar00With b referenceMiddle (fun q h => adjugate2 q*coefficient1 q h)
def term31 (b : Base K) : K :=
  polar00With b referenceMiddle (fun q h => adjugate3 q*coefficient1 q h)
def term30 (b : Base K) : K :=
  polar00With b referenceMiddle (fun q h => adjugate3 q*coefficient0 q h)

def donorOffset (b : Base K) : K := term30 b-pf (gram2 b)*referenceBracket b

def tangent2 (b : Base K) : K := term01 b+b.A*donorOffset b
def tangent1 (b : Base K) : K := -term11 b-b.A*term31 b+cg b*donorOffset b
def tangent0 (b : Base K) : K := term21 b-cg b*term31 b-donorOffset b

def complementaryInfinity (b : Base K) : K :=
  SourceTangentAtZero.complementaryDen b+8*b.A*b.T*b.z*(b.z+1)

def secondLeading (b : Base K) : K :=
  b.A*(b.T+1)*b.w*complementaryInfinity b

def secondConstant (b : Base K) : K :=
  (b.A-b.T)*(b.w+b.z)*SourceTangentAtZero.complementaryDen b

def scalarFactor (b : Base K) : K :=
  -(b.T+1)*(b.z+2)*b.w*SourceTangentAtZero.scalarFactor b

def rulingLinearSource (b : Base K) (p : K) (h : Fin 2) : M4 (K:=K) :=
  MatrixCubicBezoutian.rulingLinear
    (adjugate0 b) (adjugate1 b) (adjugate2 b) (adjugate3 b)
    (coefficient0 b h) (coefficient1 b h) p (-cg b-b.A*p)

/-- The source coefficient polynomial is exactly the shared highest
root-product coefficient from the symmetric matrix remainder. -/
theorem top_word (b : Base K) (p : K) :
    polar00With b referenceMiddle (fun q h => rulingLinearSource q p h)+
      (1+p*(-cg b-b.A*p))*pf (gram2 b)*referenceBracket b =
    tangent0 b+p*tangent1 b+p^2*tangent2 b := by
  have hc : cg (flip b)=cg b := rfl
  have ha : (PhysicalSource.flip b).A=b.A := rfl
  simp only [rulingLinearSource, MatrixCubicBezoutian.rulingLinear,
    tangent0, tangent1, tangent2, donorOffset, term01, term11, term21,
    term31, term30, polar00With, hc, ha,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity
