import Brent.Paper2.Nonlinear.ActualOddInfinity

namespace Brent.Paper2.Nonlinear.Receiving.OddBoundaryLeadingCross
open PhysicalSource ActualNumerators ActualOddInfinity
open PhysicalReference (refU refR refJ1 refB)
open DonorCompatibility (commute_inverse)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The two normalized reference slopes commute: both are rational
functions of the same actual donor generator. -/
theorem resolvents_commute (b : GraphBase K) (l m : K)
    (hl : (shift (X b) l).det ≠ 0)
    (hm : (shift (X b) m).det ≠ 0) :
    Commute (resolventNorm b m) (resolventNorm b l) :=
  resolventNorm_commutes b l _ hl
    (resolventNorm_commutes b m _ hm (Commute.refl (X b))).symm

/-- The leading cross numerator vanishes on the homogeneous
odd-denominator line, with the actual even reference slope. -/
theorem cross_leading (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical ≠ 0)
    (hS : (S s v).det ≠ 0) (l m c d : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0)
    (hc : cgDen s.base.physical ≠ 0) (hr : s.base.r ≠ 0)
    (hR : (refR s.base l).det ≠ 0)
    (hLl : (ActualAffineInverse.Lfull s.base l).det ≠ 0)
    (hLm : ((refR s.base m).transpose * Om s.base.physical).det ≠ 0)
    (hQ : (Q s.base).det ≠ 0)
    (hl : (shift (X s.base) l).det ≠ 0)
    (hm : (shift (X s.base) m).det ≠ 0)
    (hq : combined s l m c d 0 = 0) :
    refU s.base m * refJ1 s.base l * leading s v l m c d h =
      leading s v l m c d h * refJ1 s.base l * refU s.base m := by
  let A := resolventNorm s.base m
  let B := leadingNorm s v l m c d h
  let E := inv (resolventNorm s.base l)
  let M := D s.base.physical 1
  have hBX : Commute B (X s.base) :=
    (normalized_commutes s v u hδ hS l m c d).2 h
  have hAB : Commute A B :=
    (resolventNorm_commutes s.base m B hm hBX).symm
  have hAE : Commute A E :=
    commute_inverse _ _ (resolventNorm_unit s.base l hQ hl)
      (resolvents_commute s.base l m hl hm)
  have hBE : Commute B E :=
    commute_inverse _ _ (resolventNorm_unit s.base l hQ hl)
      (resolventNorm_commutes s.base l B hl hBX)
  have hu : refU s.base m = A*M :=
    (PhysicalReference.resolvent_binding s.base u hd m hLm hm).symm
  have hb : leading s v l m c d h = B*M :=
    leading_binding s v l m c d h hd hq
  have hj : M*refJ1 s.base l = refB s.base l • E :=
    leading_inverse s.base u l hd hc hr hR hLl hQ hl
  rw [hu,hb]
  calc
    _ = A*(M*refJ1 s.base l)*(B*M) := by noncomm_ring
    _ = refB s.base l • (A*E*B*M) := by
      rw [hj,Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _ = refB s.base l • (B*E*A*M) := by
      rw [CommutatorIdentities.donor_infinity A B E M hAB hAE hBE]
    _ = B*(M*refJ1 s.base l)*(A*M) := by
      rw [hj,Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _ = _ := by noncomm_ring

/-- Both pure cubes are absent from the actual cross coefficient,
since the even and inverse slopes occupy different affine slots. -/
theorem cross_pure (s : Source K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) :
    (crossCoeff s v l m h i j).ccc = 0 ∧
    (crossCoeff s v l m h i j).ddd = 0 := by
  constructor <;>
    simp [crossCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
      evenAffine,inverseAffine]

end Brent.Paper2.Nonlinear.Receiving.OddBoundaryLeadingCross
