import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

/-! Exact exchange of two invertible normalization references.
All inverse identities are supplied explicitly. In particular, the
argument also works over rings with zero divisors. -/
namespace Brent.Paper2.Nonlinear.MatrixReferenceExchange
variable {R : Type*} [CommRing R] {n : Nat}
local notation "M" => Matrix (Fin n) (Fin n) R

theorem commute_inverse (A B Bi : M)
    (hBiB : Bi*B=1) (hBBi : B*Bi=1) (hAB : Commute A B) :
    Commute A Bi := by
  show A*Bi=Bi*A
  calc
    _ = (Bi*B)*A*Bi := by rw [hBiB,one_mul]
    _ = Bi*(B*A)*Bi := by noncomm_ring
    _ = Bi*(A*B)*Bi := by rw [hAB.eq]
    _ = Bi*A*(B*Bi) := by noncomm_ring
    _ = _ := by rw [hBBi,mul_one]

/-- The cross in the reference C is exactly sufficient for the
cross with exchanged reference B. No commutation of B and C is
presupposed. -/
theorem exchange (A B C Bi Ci : M)
    (hBiB : Bi*B=1) (hBBi : B*Bi=1)
    (hCiC : Ci*C=1) (hCCi : C*Ci=1)
    (hcross : Commute (B*Ci) (A*Ci)) :
    Commute (A*Bi) (C*Bi) := by
  have hleft : (C*Bi)*(B*Ci)=1 := by
    calc
      _ = C*(Bi*B)*Ci := by noncomm_ring
      _ = 1 := by rw [hBiB,mul_one,hCCi]
  have hright : (B*Ci)*(C*Bi)=1 := by
    calc
      _ = B*(Ci*C)*Bi := by noncomm_ring
      _ = 1 := by rw [hCiC,mul_one,hBBi]
  have hcomm : Commute (A*Ci) (C*Bi) :=
    commute_inverse (A*Ci) (B*Ci) (C*Bi) hleft hright hcross.symm
  have hprod : (A*Ci)*(C*Bi)=A*Bi := by
    calc
      _ = A*(Ci*C)*Bi := by noncomm_ring
      _ = _ := by rw [hCiC,mul_one]
  rw [← hprod]
  exact hcomm.mul_left (Commute.refl (C*Bi))

end Brent.Paper2.Nonlinear.MatrixReferenceExchange
