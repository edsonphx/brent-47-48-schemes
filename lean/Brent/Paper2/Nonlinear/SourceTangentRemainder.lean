import Brent.Paper2.Nonlinear.SourceTangentAtInfinity
import Brent.Paper2.Nonlinear.TangentRemainderEvaluation

/-! The six coefficient certificates for the original physical odd
tangent. These definitions retain the original alternating form and
the original physical boundary matrices in both parity blocks. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder

open PhysicalSource GraphReflection SourceTangentAtZero
open SourceTangentAtInfinity (polar00With referenceBracket)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def middleCoefficient (b : Base K) (i : Fin 4) : M4 (K:=K) :=
  ![middle b,
    SourceTangentAtZero.adj (gram0 b)*row b 1+SourceTangentAtZero.adj (gram1 b)*row b 0,
    SourceTangentAtZero.adj (gram1 b)*row b 1+SourceTangentAtZero.adj (gram2 b)*row b 0,
    SourceTangentAtZero.adj (gram2 b)*row b 1] i

def mixed (M N : M4 (K:=K)) : K :=
  M 0 1*N 2 3+N 0 1*M 2 3-M 0 2*N 1 3-N 0 2*M 1 3+
    M 0 3*N 1 2+N 0 3*M 1 2

def pfaffianCoefficient (b : Base K) (i : Fin 5) : K :=
  ![pf (gram0 b),mixed (gram0 b) (gram1 b),
    pf (gram1 b)+mixed (gram0 b) (gram2 b),
    mixed (gram1 b) (gram2 b),pf (gram2 b)] i

def bezoutZero (b : Base K) (p : K) (h : Fin 2) : M4 (K:=K) :=
  MatrixCubicBezoutian.rulingConstant
    (adjugate0 b) (adjugate1 b) (adjugate2 b) (adjugate3 b)
    (coefficient0 b h) (coefficient1 b h) p (-cg b-b.A*p)

def bezoutLinear (b : Base K) (p : K) (h : Fin 2) : M4 (K:=K) :=
  MatrixCubicBezoutian.rulingLinear
    (adjugate0 b) (adjugate1 b) (adjugate2 b) (adjugate3 b)
    (coefficient0 b h) (coefficient1 b h) p (-cg b-b.A*p)

def scalarZero (b : Base K) (p : K) (i : Fin 4) : K :=
  polar00With b (fun q => middleCoefficient q i) (fun q => bezoutZero q p)

def scalarLinear (b : Base K) (p : K) (i : Fin 4) : K :=
  polar00With b (fun q => middleCoefficient q i) (fun q => bezoutLinear q p)

def zeroConstant (b : Base K) (p : K) : K :=
  RulingTangentRemainder.zeroConstant (scalarZero b p) (pfaffianCoefficient b)
    (bracket00 b) p (-cg b-b.A*p)

def zeroLinear (b : Base K) (p : K) : K :=
  RulingTangentRemainder.zeroLinear (scalarZero b p) (scalarLinear b p)
    (pfaffianCoefficient b) (bracket00 b) (referenceBracket b) p (-cg b-b.A*p)

def quadraticStar (b : Base K) (p : K) : K :=
  TangentRemainderEvaluation.quadraticStar (scalarZero b p) (scalarLinear b p)
    (pfaffianCoefficient b) (bracket00 b) (referenceBracket b) p (-cg b-b.A*p)

def oneConstant (b : Base K) (p : K) : K :=
  RulingTangentRemainder.oneConstant (scalarZero b p) (pfaffianCoefficient b)
    (bracket00 b) (referenceBracket b) p (-cg b-b.A*p)

def linearStar (b : Base K) (p : K) : K :=
  TangentRemainderEvaluation.linearStar (scalarZero b p) (scalarLinear b p)
    (pfaffianCoefficient b) (bracket00 b) (referenceBracket b) p (-cg b-b.A*p)

def top (b : Base K) (p : K) : K :=
  RulingTangentRemainder.top (scalarLinear b p) (pfaffianCoefficient b)
    (referenceBracket b) p (-cg b-b.A*p)

/-- The constant-root endpoint is the original source coefficient
polynomial, including its sign and its original Pfaffian factor. -/
theorem zeroConstant_binding (b : Base K) (p : K) :
    zeroConstant b p= -(SourceTangentAtZero.tangent0 b+
      p*SourceTangentAtZero.tangent1 b+p^2*SourceTangentAtZero.tangent2 b) := by
  have hc : cg (flip b)=cg b := rfl
  have ha : (PhysicalSource.flip b).A=b.A := rfl
  simp only [zeroConstant,RulingTangentRemainder.zeroConstant,scalarZero,
    middleCoefficient,pfaffianCoefficient,Matrix.cons_val_zero,Fin.isValue,
    bezoutZero,MatrixCubicBezoutian.rulingConstant,
    SourceTangentAtZero.tangent0,SourceTangentAtZero.tangent1,
    SourceTangentAtZero.tangent2,SourceTangentAtZero.term01,
    SourceTangentAtZero.term00,SourceTangentAtZero.term10,
    SourceTangentAtZero.term20,SourceTangentAtZero.term30,
    polar00With,SourceTangentAtZero.polar00,hc,ha,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- The same highest coefficient supplies both cubic terms in the
root-product remainder; its source endpoint uses no changed reference. -/
theorem top_binding (b : Base K) (p : K) :
    top b p=SourceTangentAtInfinity.tangent0 b+
      p*SourceTangentAtInfinity.tangent1 b+p^2*SourceTangentAtInfinity.tangent2 b := by
  simpa only [top,RulingTangentRemainder.top,scalarLinear,middleCoefficient,
    pfaffianCoefficient,Fin.isValue,Matrix.cons_val_succ,Matrix.cons_val_zero,
    bezoutLinear,SourceTangentAtInfinity.referenceMiddle,
    SourceTangentAtInfinity.rulingLinearSource]
    using SourceTangentAtInfinity.top_word b p

end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
