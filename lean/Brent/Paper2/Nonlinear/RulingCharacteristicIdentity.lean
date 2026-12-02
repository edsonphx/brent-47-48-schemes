import Brent.Paper2.Nonlinear.RulingParameters
import Brent.Paper2.Nonlinear.QuarticQuadraticRemainder

/-! The characteristic identity for the original physical ruling.

The two coordinates are exactly `Receiving.quarticRemainder`, and the
linear factors use the original gauge and `Receiving.ruling`. No generic
matrix relation is assumed: Cayley--Hamilton supplies it for the actual
normalized donor block. The only unit in the ruling theorem is the matrix
whose inverse defines that ruling.
-/
namespace Brent.Paper2.Nonlinear.Receiving.RulingCharacteristicIdentity

open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]
noncomputable section

def donorBlock (b : GraphBase K) : M4 (K:=K) := block (X b) 0

def quadratic (b : GraphBase K) : M4 (K:=K) :=
  (donorBlock b)^2-cg b.physical • donorBlock b-b.A • (1 : M4 (K:=K))

def quotient (b : GraphBase K) : M4 (K:=K) :=
  QuarticQuadraticRemainder.matrixQuotient (-donorBlock b) b.A (cg b.physical)

theorem remainder_zero (b : GraphBase K) :
    quarticRemainder b 0 =
      QuarticQuadraticRemainder.remainderZero b.A (cg b.physical)
        (SmallDet.det4 (-donorBlock b)) (SmallDet.c2 (-donorBlock b))
        (SmallDet.c3 (-donorBlock b)) := by
  simp [quarticRemainder, powers, SmallDet.coeff, donorBlock,
    QuarticQuadraticRemainder.remainderZero, Fin.sum_univ_succ]
  ring

theorem remainder_one (b : GraphBase K) :
    quarticRemainder b 1 =
      QuarticQuadraticRemainder.remainderOne b.A (cg b.physical)
        (SmallDet.c1 (-donorBlock b)) (SmallDet.c2 (-donorBlock b))
        (SmallDet.c3 (-donorBlock b)) := by
  simp [quarticRemainder, powers, SmallDet.coeff, donorBlock,
    QuarticQuadraticRemainder.remainderOne, Fin.sum_univ_succ]
  ring

/-- An unconditional identity in the original physical donor block. -/
theorem characteristic_identity (b : GraphBase K) :
    quadratic b*quotient b + quarticRemainder b 0 • (1 : M4 (K:=K)) -
      quarticRemainder b 1 • donorBlock b = 0 := by
  have h := QuarticQuadraticRemainder.matrix_division_zero
    (-donorBlock b) b.A (cg b.physical)
  rw [← remainder_zero b, ← remainder_one b] at h
  simpa [quadratic, quotient, smul_neg, neg_sq, sub_eq_add_neg] using h

def t0 (b : GraphBase K) : K := (gauge b).tg 1 1
def t1 (b : GraphBase K) : K := -(gauge b).tg 1 0

def rulingMatrix (b : GraphBase K) : M2 (K:=K) :=
  !![t0 b,b.A*t1 b;t1 b,t0 b-cg b.physical*t1 b]

def numerator (b : GraphBase K) : M4 (K:=K) :=
  ruling b (gauge b) 0 • (1 : M4 (K:=K))-ruling b (gauge b) 1 • donorBlock b

def linearFactor (b : GraphBase K) : M4 (K:=K) :=
  t0 b • (1 : M4 (K:=K))-t1 b • donorBlock b

def correctedQuotient (b : GraphBase K) : M4 (K:=K) :=
  quotient b-(ruling b (gauge b) 1*t1 b) • (1 : M4 (K:=K))

theorem ruling_coordinates (b : GraphBase K) (hM : (rulingMatrix b).det ≠ 0) :
    t0 b*ruling b (gauge b) 0+b.A*t1 b*ruling b (gauge b) 1 =
        quarticRemainder b 0 ∧
      t1 b*ruling b (gauge b) 0+
        (t0 b-cg b.physical*t1 b)*ruling b (gauge b) 1 =
        quarticRemainder b 1 := by
  have h : (rulingMatrix b).mulVec (ruling b (gauge b))=quarticRemainder b := by
    change (rulingMatrix b).mulVec
      ((inv (rulingMatrix b)).mulVec (quarticRemainder b))=_
    rw [← Matrix.mulVec_mulVec, inv_right _ hM, Matrix.one_mulVec]
  constructor
  · simpa [rulingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · simpa [rulingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

/-- The original ruling numerator times a linear donor factor is a
multiple of the original quadratic. This is an exact matrix identity,
not an implication from a sampled remainder or a commutator hypothesis. -/
theorem ruling_identity (b : GraphBase K) (hM : (rulingMatrix b).det ≠ 0) :
    quadratic b*correctedQuotient b + numerator b*linearFactor b = 0 := by
  obtain ⟨h0,h1⟩ := ruling_coordinates b hM
  have hmul : numerator b*linearFactor b =
      (ruling b (gauge b) 1*t1 b) • quadratic b +
        quarticRemainder b 0 • (1 : M4 (K:=K)) -
        quarticRemainder b 1 • donorBlock b := by
    rw [← h0, ← h1]
    simp only [numerator, linearFactor, quadratic, pow_two,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub]
    module
  rw [correctedQuotient, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, hmul]
  calc
    _ = quadratic b*quotient b + quarticRemainder b 0 • (1 : M4 (K:=K)) -
        quarticRemainder b 1 • donorBlock b := by abel
    _ = 0 := characteristic_identity b

end
end Brent.Paper2.Nonlinear.Receiving.RulingCharacteristicIdentity
