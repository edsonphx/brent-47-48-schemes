import Brent.Paper2.Nonlinear.ActualOddInfinity

/-! Finite scalar-denominator boundary of the actual odd pencils.
Unlike the homogeneous infinity equation, the affine receiver
constant must be included before cancellation. -/
namespace Brent.Paper2.Nonlinear.Receiving.FiniteOddBoundary
open PhysicalSource ActualNumerators ActualOddInfinity
open PhysicalReference (refJ0 refJ1)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem affine_donor_split (s : Source K) (v : Input K)
    (l m c d : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0) :
    affine (oddAffine s v l m h) c d =
      (1 + combined s l m c d 0) • R s.base.physical (oddIndex h) +
        leadingNorm s v l m c d h * D s.base.physical 1 := by
  rw [leadingNorm, mul_assoc, donorMix_binding _ _ _ hd]
  fin_cases h <;>
    simp only [affine, oddAffine, oddCoefficient, oddIndex, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      show (1 : Fin 2) ≠ 0 by decide, if_true, if_false, combined,
      add_smul, one_smul, smul_add, smul_sub, smul_smul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul] <;> module

theorem finite_boundary_binding (s : Source K) (v : Input K)
    (l m c d : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0)
    (hq : 1 + combined s l m c d 0 = 0) :
    affine (oddAffine s v l m h) c d =
      leadingNorm s v l m c d h * D s.base.physical 1 := by
  rw [affine_donor_split s v l m c d h hd, hq, zero_smul, zero_add]

/-- The affine denominator zero is the original odd mixing scalar
zero when the two coordinates are evaluated on the actual roots. -/
theorem actual_boundary_scalar (s : Source K) (v : Input K) (l m : K)
    (hne : l ≠ m)
    (hs : l+m = -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m = v.u*(ruling s.base (gauge s.base)) 0-s.base.A) :
    qo s v = 1 + combined s l m (v.a+v.b*l) (v.a+v.b*m) 0 := by
  rw [qo, mixing_root_binding s v l m hne hs hp 0]
  unfold combined
  ring

theorem actual_boundary_binding (s : Source K) (v : Input K) (l m : K)
    (hne : l ≠ m)
    (hs : l+m = -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m = v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hd : (D s.base.physical 1).det ≠ 0) (hq : qo s v = 0)
    (h : Fin 2) :
    affine (oddAffine s v l m h) (v.a+v.b*l) (v.a+v.b*m) =
      leadingNorm s v l m (v.a+v.b*l) (v.a+v.b*m) h *
        D s.base.physical 1 := by
  apply finite_boundary_binding s v l m _ _ h hd
  rw [← actual_boundary_scalar s v l m hne hs hp, hq]

end Brent.Paper2.Nonlinear.Receiving.FiniteOddBoundary
