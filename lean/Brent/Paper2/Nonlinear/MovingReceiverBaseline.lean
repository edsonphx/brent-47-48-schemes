import Brent.Paper2.Nonlinear.CrossDerivativeBaseline

/-! The original receiver baseline remains compatible when only
its reference pencil moves. The inverse velocity is retained in
the full dual matrix product, so removing the constant affine term
does not lose a first-order contribution. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingReceiverBaseline
open PhysicalSource FirstJetPath CrossBoundary
open PhysicalReference (refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem inverse_velocity_products (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x : K) (hx : (refR b x).det≠0) (i j : Fin 4) :
    R b.physical i * inv (refR b x) * R b.physical 1 *
        inv (refR b x) * R b.physical j =
      R b.physical j * inv (refR b x) * R b.physical 1 *
        inv (refR b x) * R b.physical i := by
  let I := inv (refR b x)
  let A := R b.physical i
  let B := R b.physical 1
  let C := R b.physical j
  have hAB : A * I * B = B * I * A :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx i 1
  have hAC : A * I * C = C * I * A :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx i j
  have hBC : B * I * C = C * I * B :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx 1 j
  change A * I * B * I * C = C * I * B * I * A
  calc
    _ = (B * I * A) * I * C := by rw [hAB]
    _ = B * I * (A * I * C) := by noncomm_ring
    _ = B * I * (C * I * A) := by rw [hAC]
    _ = (B * I * C) * I * A := by noncomm_ring
    _ = _ := by rw [hBC]

/-- Every original receiver pair commutes through the full moving
inverse of an arbitrary invertible reference-pencil value. -/
theorem moving_odd_products (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x dx : K) (hx : (refR b x).det≠0) (i j : Fin 4) :
    dj (R b.physical i) 0 * movingJ0 b x dx * dj (R b.physical j) 0 =
      dj (R b.physical j) 0 * movingJ0 b x dx * dj (R b.physical i) 0 := by
  let I := inv (refR b x)
  let A := R b.physical i
  let B := R b.physical 1
  let C := R b.physical j
  have hAC : A * I * C = C * I * A :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx i j
  have ht : A * I * B * I * C = C * I * B * I * A :=
    inverse_velocity_products b u hδ hR hO x hx i j
  change dj A 0 * dj I (-(I * (dx • B) * I)) * dj C 0 =
    dj C 0 * dj I (-(I * (dx • B) * I)) * dj A 0
  simp only [dj_mul, mul_zero, zero_mul, zero_add, add_zero]
  rw [hAC]
  congr 1
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← mul_assoc, ht]

theorem moving_odd_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x dx : K) (hx : (refR b x).det≠0) (i j : Fin 4) :
    CommutatorIdentities.odd (dj (R b.physical i) 0)
      (dj (R b.physical j) 0) (movingJ0 b x dx) = 0 := by
  exact sub_eq_zero.mpr (moving_odd_products b u hδ hR hO x dx hx i j)

end
end Brent.Paper2.Nonlinear.Receiving.MovingReceiverBaseline
