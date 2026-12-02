import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-! Change of a common matrix reference over an arbitrary commutative
ring. Explicit inverse identities allow application to dual numbers
without imposing a field structure or dividing by the affine scalar. -/
namespace Brent.Paper2.Nonlinear.RegularReferenceSandwich

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- A common commuting normalization transports to an affine inverse
numerator whenever its reference has an explicit left inverse. -/
theorem sandwich_of_common_reference
    (P U H V J A B : Matrix n n R) (q : R)
    (hUP : U * P = 1) (hVW : V * (H * U) = 1)
    (hHJ : H * J = q • (1 : Matrix n n R))
    (hHA : Commute (H * U) (A * U))
    (hHB : Commute (H * U) (B * U))
    (hAB : Commute (A * U) (B * U)) :
    A * J * B = B * J * A := by
  let W := H * U
  let C := P * J
  let X := A * U
  let Y := B * U
  have hWC : W * C = q • (1 : Matrix n n R) := by
    calc
      _ = H * (U * P) * J := by dsimp [W, C]; noncomm_ring
      _ = _ := by rw [hUP, mul_one, hHJ]
  have hcentral (T : Matrix n n R) (hT : Commute W T) : Commute C T := by
    show C * T = T * C
    calc
      _ = V * (W * (C * T)) := by rw [← mul_assoc V W (C * T), hVW, one_mul]
      _ = V * ((q • (1 : Matrix n n R)) * T) := by rw [← mul_assoc W C T, hWC]
      _ = V * (T * (q • (1 : Matrix n n R))) := by
        simp [Matrix.smul_mul, Matrix.mul_smul]
      _ = V * (W * (T * C)) := by rw [← mul_assoc W T C, hT.eq, mul_assoc, hWC]
      _ = _ := by rw [← mul_assoc V W (T * C), hVW, one_mul]
  have hx : Commute C X := hcentral X hHA
  have hy : Commute C Y := hcentral Y hHB
  have hz : X * C * Y = Y * C * X := by
    calc
      _ = C * (X * Y) := by rw [← hx.eq]; noncomm_ring
      _ = C * (Y * X) := by rw [hAB.eq]
      _ = (C * Y) * X := by noncomm_ring
      _ = _ := by rw [hy.eq]
  have hbind (E F : Matrix n n R) :
      (E * U) * C * (F * U) = (E * J * F) * U := by
    calc
      _ = E * (U * P) * J * F * U := by dsimp [C]; noncomm_ring
      _ = _ := by rw [hUP, mul_one]
  change (A * U) * C * (B * U) = (B * U) * C * (A * U) at hz
  rw [hbind, hbind] at hz
  have hh := congrArg (fun M : Matrix n n R => M * P) hz
  simpa only [mul_assoc, hUP, mul_one] using hh

end Brent.Paper2.Nonlinear.RegularReferenceSandwich
