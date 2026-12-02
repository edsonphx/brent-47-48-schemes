import Brent.Paper2.Nonlinear.Agent129ExactCross
import Brent.Paper2.Nonlinear.Agent101GraphSymmetryDefect

/-! Exact donor-side cancellations for the C195-G symmetry numerator.
These identities concern the actual physical four-dimensional blocks,
not independent formal variables fitted at modular samples. In
particular the two cleared boundary numerators intertwine the donor
pencils and satisfy both rows of the quadratic division identity.
The remaining receiver/alternating contribution to clearedSymmetry
is not asserted to vanish here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent151SymmetryCertificate
open PhysicalSource CubicBalance ActualDonorCancellation
open Agent35CrossComplement Agent78GraphRemainder Agent129ExactCross
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Physical donor compatibility implies the off-parity intertwiner
for every raw donor mixture, before any graph-root evaluation. -/
theorem rawNormalized_intertwines (b : GraphBase K)
    (u : UnitOpen b.physical) (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (M : M2 (K:=K)) (h g k : Fin 2) (hgk : g ≠ k) :
    block (X b) g * rawNormalized b M h g k =
      rawNormalized b M h g k * block (X b) k := by
  have hd := donorRefUnit b u hdelta
  have he := even_X b hd
  have hh := congrArg (fun N : M8 (K:=K) => blockAt N g k)
    (fullMix_norm_commute b u hdelta M h).eq
  rw [blockAt_left_even _ _ he, blockAt_right_even _ _ he,
    rawNormalized_exact b M hd h g k hgk] at hh
  exact hh

/-- The actual polynomial commutator is zero even when the two donor
blocks have different determinants. Keeping both determinant factors
is essential: the two xNum blocks have different clearings. -/
theorem rawMixNum_intertwines (b : GraphBase K)
    (u : UnitOpen b.physical) (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (M : M2 (K:=K)) (h g k : Fin 2) (hgk : g ≠ k) :
    donorDen b k • (xNum b g * rawMixNum b M h g k) -
      donorDen b g • (rawMixNum b M h g k * xNum b k) = 0 := by
  have hd := donorRefUnit b u hdelta
  have hk : donorDen b k ≠ 0 :=
    ActualMixedCubic.block_det_ne _ (donor_even _ _ (by decide)) hd k
  rw [xNum_exact b hd g, xNum_exact b hd k,
    rawMixNum_exact b M h g k hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [rawNormalized_intertwines b u hdelta M h g k hgk]
  module

/-- First row of exact quadratic division, multiplied by the square
of the physical left donor determinant. This cancels the actual
rawCNum contribution, not just its residue at a graph anchor. -/
theorem cleared_division_A (b : GraphBase K)
    (hd : (D b.physical 1).det ≠ 0) (h g k : Fin 2) :
    donorDen b g ^ 2 • v0Cleared b h g k +
      donorDen b g • (xNum b g * v1Cleared b h g k) -
      (donorDen b g ^ 2 * cg b.physical) • v1Cleared b h g k =
        qNum b g * rawANum b h g k := by
  unfold qNum
  rw [xNum_exact b hd g]
  simp only [v0Cleared, v1Cleared, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_neg, Matrix.neg_mul, smul_add, smul_sub, smul_neg,
    smul_smul, mul_assoc, one_mul, mul_one]
  module

/-- Second row of the same division. The rawANum coefficient cancels
identically. Together the two equations avoid the Q inverse when
reducing the donor terms of the symmetry certificate. -/
theorem cleared_division_C (b : GraphBase K)
    (hd : (D b.physical 1).det ≠ 0) (h g k : Fin 2) :
    donorDen b g • (xNum b g * v0Cleared b h g k) +
      (donorDen b g ^ 2 * b.A) • v1Cleared b h g k =
        -(qNum b g * rawCNum b h g k) := by
  unfold qNum
  rw [xNum_exact b hd g]
  simp only [v0Cleared, v1Cleared, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_neg, Matrix.neg_mul, smul_add, smul_sub, smul_neg,
    smul_smul, mul_assoc, one_mul, mul_one, neg_add_rev, neg_sub]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent151SymmetryCertificate
