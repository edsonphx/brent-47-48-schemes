import Brent.Paper2.Nonlinear.RulingGraphNorm
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA
import Mathlib.Tactic.LinearCombination

/-! The original two boundary scalars have a nonzero quadratic norm.
Consequently their linear ruling relation supplies both scalar units
used by the physical cross chart. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open PhysicalSource GraphReflection
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The generic five-scalar identity binds to the original physical
numerators before any division or nonvanishing assumption. -/
theorem cleared_boundary_norm (p : Base K) :
    let N := ellN p
    let D := p.A * xN p * (lvN p + F p * (p.z + 1))
    (BN p 1 1 - BN p 0 0) * N * D - p.A * xN p * N^2 +
      xN p * D^2 = -p.A * xN p * dn p * p.z^2 * (F p)^2 := by
  have hd : dn p = BN p 0 0 * BN p 1 1 - p.A * (xN p)^2 := by
    simp only [dn, det, BN01_relation, xN]
    ring
  simpa only [ellN, alphaN, betaN, aN, bN, lvN, F, hn, tr, hd, pow_two, mul_assoc] using
    (RulingGraphNorm.boundary_ratio_norm p.A (BN p 0 0) (BN p 1 1)
      (xN p) p.z)

private theorem cg_times_xN (p : Base K) (u : UnitOpen p)
    (hm : p.A - p.T ≠ 0) (ht : p.T + 1 ≠ 0) :
    cg p * xN p = BN p 0 0 - BN p 1 1 := by
  simp [cg, xN, BN, PhysicalSource.L]
  field_simp [u.w, u.wz, u.z2, hm, ht] <;> ring

/-- The norm of the original boundary numerators, using only the
already required physical graph exclusions. -/
theorem boundary_numerator_norm (b : GraphBase K) (u : GraphOpen b) :
    let p := b.physical
    let N := ellN p
    let D := p.A * xN p * (lvN p + F p * (p.z + 1))
    cg p * N * D + p.A * N^2 - D^2 =
      p.A * dn p * p.z^2 * (F p)^2 := by
  dsimp only
  have h := cleared_boundary_norm b.physical
  dsimp only at h
  have hc : BN b.physical 1 1 - BN b.physical 0 0 =
      -cg b.physical * xN b.physical := by
    linear_combination (cg_times_xN b.physical u.physical u.minus u.Tp)
  rw [hc] at h
  apply mul_left_cancel₀ (xN_ne b u)
  linear_combination -h

/-- Exact quadratic norm of the two original scalar boundary rows. -/
theorem boundary_scalar_norm (b : GraphBase K) (u : GraphOpen b) :
    b.A * (boundaryRow b (gauge b) 0 0)^2 -
      cg b.physical * boundaryRow b (gauge b) 0 0 *
        boundaryRow b (gauge b) 2 0 -
      (boundaryRow b (gauge b) 2 0)^2 =
      ((xN b.physical * lvN b.physical)⁻¹)^2 *
        (b.A * dn b.physical * b.z^2 * (F b.physical)^2) := by
  let p := b.physical
  let N := ellN p
  let D := p.A * xN p * (lvN p + F p * (p.z + 1))
  let e := xN p * lvN p
  have ha : boundaryRow b (gauge b) 0 0 = N / e := by
    rw [boundary_a b u]
    rfl
  have hc : boundaryRow b (gauge b) 2 0 = -D / e := by
    rw [boundary_b b u]
    change -b.A * (1 + (gauge b).lv) / (gauge b).lv = -D / e
    rw [gauge_lv b u]
    dsimp only [D, e, p]
    simp only [physical_A, physical_z]
    have hz1 : (1 : K) + b.z ≠ 0 := by
      simpa only [physical_z, add_comm] using u.physical.z1
    field_simp [u.refl, u.physical.z1, hz1, u.oddScalar, xN_ne b u]
    linear_combination -b.A * lvN b.physical * (mul_inv_cancel₀ hz1)
  have hn : cg p * N * D + b.A * N^2 - D^2 =
      b.A * dn p * b.z^2 * (F p)^2 := boundary_numerator_norm b u
  rw [ha, hc]
  change b.A * (N / e)^2 - cg p * (N / e) * (-D / e) - (-D / e)^2 =
    (e⁻¹)^2 * (b.A * dn p * b.z^2 * (F p)^2)
  calc
    _ = (e⁻¹)^2 * (cg p * N * D + b.A * N^2 - D^2) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [hn]

/-- Neither the homogeneous norm nor its numerator needs a new
physical hypothesis. -/
theorem boundary_scalar_norm_nonzero (b : GraphBase K) (u : GraphOpen b) :
    b.A * (boundaryRow b (gauge b) 0 0)^2 -
      cg b.physical * boundaryRow b (gauge b) 0 0 *
        boundaryRow b (gauge b) 2 0 -
      (boundaryRow b (gauge b) 2 0)^2 ≠ 0 := by
  rw [boundary_scalar_norm b u]
  exact mul_ne_zero
    (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero (xN_ne b u) u.oddScalar)))
    (mul_ne_zero (mul_ne_zero
      (mul_ne_zero u.physical.A (dn_nonzero b.physical u.physical))
      (pow_ne_zero 2 u.physical.z)) (pow_ne_zero 2 u.refl))

/-- The actual boundary relation forces both the second boundary
scalar and the Mobius discriminant to be nonzero. -/
theorem boundary_scalar_units (b : GraphBase K) (u : GraphOpen b) (p : K)
    (h : boundaryRow b (gauge b) 0 0 +
      p * boundaryRow b (gauge b) 2 0 = 0) :
    boundaryRow b (gauge b) 2 0 ≠ 0 ∧
      p * cg b.physical + b.A * p^2 - 1 ≠ 0 :=
  RulingGraphNorm.units_of_boundary_relation b.A (cg b.physical)
    (boundaryRow b (gauge b) 0 0) (boundaryRow b (gauge b) 2 0) p
    (boundary_scalar_norm_nonzero b u) h

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
