import Brent.Paper2.Nonlinear.SourceTangentQuadraticData
import Brent.Paper2.Nonlinear.SourceTangentPencilWords

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
open PhysicalSource SourceTangentAtZero
open SourceTangentAtInfinity (polar00With referenceMiddle referenceBracket)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxHeartbeats 0

theorem boundaryQuadraticWord_reduced (b : Base K) (h : Fin 2) :
    boundaryQuadraticWord b h=
      (pf (gram0 b)-b.A^2*pf (gram2 b)) • donorA b h+
      (adjugate0 b*row b 1-b.A • (adjugate3 b*row b 0)+
        (b.A*cg b*pf (gram2 b)) • (1 : M4 (K:=K)))*donorC b h :=
  quadratic_donor_word b h

theorem quadraticStar_coefficients (b : Base K) (p : K) :
    quadraticStar b p=quadraticConstantCoefficient b+
      p*quadraticLinearCoefficient b+p^2*quadraticQuadraticCoefficient b+
      p^3*b.A*SourceTangentAtInfinity.tangent2 b := by
  have hc : cg (flip b)=cg b := rfl
  have ha : (flip b).A=b.A := rfl
  have hm (q : Base K) : middleCoefficient q 3=referenceMiddle q := rfl
  have hk3 : pfaffianCoefficient b 3=mixed (gram1 b) (gram2 b) := rfl
  have hk4 : pfaffianCoefficient b 4=pf (gram2 b) := rfl
  simp only [quadraticStar,TangentRemainderEvaluation.quadraticStar,
    scalarZero,scalarLinear,hm,hk3,hk4,bezoutZero,bezoutLinear,
    MatrixCubicBezoutian.rulingConstant,MatrixCubicBezoutian.rulingLinear,
    quadraticConstantCoefficient,quadraticLinearCoefficient,
    quadraticQuadraticCoefficient,quadraticBracket,
    boundaryQuadraticWord,boundaryZeroConstant,boundaryZeroLinear,
    boundaryLinearConstant,boundaryLinearLinear,
    SourceTangentAtInfinity.tangent2,SourceTangentAtInfinity.term01,
    SourceTangentAtInfinity.donorOffset,SourceTangentAtInfinity.term30,
    polar00With,hc,ha,Matrix.add_mul,Matrix.sub_mul,Matrix.neg_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
