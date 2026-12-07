import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! Low-degree words for an arbitrary insertion between two Pfaffian
adjugates. These identities are polynomial over any commutative ring.
They remove the fixed-reference inverses from the companion-pole word
without introducing a determinant denominator. -/
namespace Brent.Paper2.Nonlinear.PfaffianInsertionWords

open SkewProduct
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 4) (Fin 4) R

def tr4 (A : M) : R := A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Half the trace of the product of the two skew matrices, written
without division so that the polynomial identity works in every ring. -/
def scalarPair (a b : Fin 6 → R) : R :=
  -(a 0 * b 0 + a 1 * b 1 + a 2 * b 2 +
    a 3 * b 3 + a 4 * b 4 + a 5 * b 5)

theorem trace_product (a b : Fin 6 → R) :
    tr4 (skew a * skew b) = 2 * scalarPair a b := by
  simp [tr4, scalarPair, skew, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- The product of the Pfaffian adjugates is an affine word in the
original skew product. No nonsingularity is needed. -/
theorem product (a b : Fin 6 → R) :
    PfaffianAdjugate.adj b * PfaffianAdjugate.adj a =
      scalarPair a b • (1 : M) - skew a * skew b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PfaffianAdjugate.adj, PfaffianAdjugate.star, skew, scalarPair,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
/-- The arbitrary inserted matrix remains linear. The right side has
only ordinary source products and two scalar trace contractions. -/
theorem insertion (a b : Fin 6 → R) (A : M) :
    PfaffianAdjugate.adj b * A * PfaffianAdjugate.adj a =
      (scalarPair a b * tr4 A - tr4 (A.transpose * skew a * skew b)) • (1 : M) -
        scalarPair a b • A.transpose - tr4 A • (skew a * skew b) +
        skew a * skew b * A.transpose + A.transpose * skew a * skew b +
        skew a * A * skew b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PfaffianAdjugate.adj, PfaffianAdjugate.star, skew, scalarPair, tr4,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.vecMul, dotProduct, smul_eq_mul, Fin.sum_univ_succ] <;> ring

theorem tr4_eq_trace (A : M) : tr4 A = Matrix.trace A := by
  simp [tr4, Matrix.trace, Fin.sum_univ_succ]
  ring

theorem scalarPair_eq (a b : Fin 6 → R) : scalarPair a b = SkewProduct.s a b := by
  simp [scalarPair, SkewProduct.s, Fin.sum_univ_succ]
  ring

/-- The same insertion identity directly consumes certified left and
right inverses. The Pfaffian product cancels both reference denominators. -/
theorem weighted_insertion (a b : Fin 6 → R) (A Oi Zi : M)
    (hOi : Oi * skew a = 1) (hZi : skew b * Zi = 1) :
    (pf b * pf a) • (Zi * A * Oi) =
      (scalarPair a b * tr4 A - tr4 (A.transpose * skew a * skew b)) • (1 : M) -
        scalarPair a b • A.transpose - tr4 A • (skew a * skew b) +
        skew a * skew b * A.transpose + A.transpose * skew a * skew b +
        skew a * A * skew b := by
  have ha : PfaffianAdjugate.adj a = pf a • Oi := by
    calc
      _ = (Oi * skew a) * PfaffianAdjugate.adj a := by rw [hOi, one_mul]
      _ = _ := by
        rw [mul_assoc, PfaffianAdjugate.left, Matrix.mul_smul, mul_one]
  have hb : PfaffianAdjugate.adj b = pf b • Zi := by
    calc
      _ = PfaffianAdjugate.adj b * (skew b * Zi) := by rw [hZi, mul_one]
      _ = _ := by
        rw [← mul_assoc, PfaffianAdjugate.right, Matrix.smul_mul, one_mul]
  rw [← insertion, ha, hb]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

end Brent.Paper2.Nonlinear.PfaffianInsertionWords
