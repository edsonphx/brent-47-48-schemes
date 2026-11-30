import Brent.Paper2.Spectral.BlockDilation
import Brent.Paper2.Residual.NormalizedTotal

/-! Expand both block-dilation equations in the physical residual.
All coefficients are exact, including the dependence on the
perturbed reference. The scalar h need not be a unit. -/
namespace Brent.Paper2.Residual.CommutatorVariation
open Spectral NormalizedTotal
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def commDelta (a b da db : Mat I R) (h : R) : Mat I R :=
  bracket da (b+h • db)+bracket a db

theorem commutator_perturbation (a b da db : Mat I R) (h : R) :
    bracket (a+h • da) (b+h • db) =
      bracket a b+h • commDelta a b da db h := by
  unfold bracket commDelta
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub]
  abel

def transfer (a b c X Z : Mat I R) : Mat I R :=
  bracket a Z+bracket X c+Z*b*X-X*b*Z

def transferDelta (da db dc X Z : Mat I R) : Mat I R :=
  bracket da Z+bracket X dc+Z*db*X-X*db*Z

theorem transfer_perturbation (a b c da db dc X Z : Mat I R) (h : R) :
    transfer (a+h • da) (b+h • db) (c+h • dc) X Z =
      transfer a b c X Z+h • transferDelta da db dc X Z := by
  unfold transfer transferDelta bracket
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub]
  abel

def firstNumerator (a b c da db dc X Z : Mat I R) (h : R) : Mat I R :=
  -commDelta a c da dc h+X*commDelta b c db dc h-
    Z*commDelta b a db da h

theorem perturbed_equations (a b c da db dc X Z C D : Mat I R) (h : R)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (h1 : bracket (a+h • da) (c+h • dc)+bracket X Z*C-
      X*bracket (b+h • db) (c+h • dc)+Z*bracket (b+h • db) (a+h • da)=0)
    (h2 : transfer (a+h • da) (b+h • db) (c+h • dc) X Z+bracket X Z*D=0) :
    bracket X Z*C=h • firstNumerator a b c da db dc X Z h ∧
      transfer a b c X Z+bracket X Z*D= -(h • transferDelta da db dc X Z) := by
  rw [commutator_perturbation a c da dc h,
    commutator_perturbation b c db dc h,
    commutator_perturbation b a db da h,
    show bracket a c=0 from sub_eq_zero.mpr hac.eq,
    show bracket b c=0 from sub_eq_zero.mpr hbc.eq,
    show bracket b a=0 from sub_eq_zero.mpr hab.eq.symm] at h1
  rw [transfer_perturbation a b c da db dc X Z h] at h2
  constructor
  · apply sub_eq_zero.mp
    unfold firstNumerator
    calc
      _ = 0+h • commDelta a c da dc h+bracket X Z*C-
          X*(0+h • commDelta b c db dc h)+Z*(0+h • commDelta b a db da h) := by
        simp only [zero_add,Matrix.mul_smul,smul_add,smul_sub,smul_neg]
        abel
      _ = 0 := h1
  · apply sub_eq_zero.mp
    calc
      _ = transfer a b c X Z+h • transferDelta da db dc X Z+bracket X Z*D := by abel
      _ = 0 := h2

end Brent.Paper2.Residual.CommutatorVariation
