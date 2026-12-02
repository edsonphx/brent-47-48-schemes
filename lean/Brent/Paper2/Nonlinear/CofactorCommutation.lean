import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NoncommRing

/-! Cofactor commutation over arbitrary commutative coefficient rings.

The reference matrix may be singular. The proof uses the monic
characteristic polynomial, whose multiplication is injective even when
the coefficient ring has zero divisors. Thus no field, characteristic,
or invertibility assumption is required for cofactor commutation.
-/
namespace Brent.Paper2.Nonlinear.CofactorCommutation

open Matrix Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Cancellation by a regular determinant suffices; a unit determinant
and an inverse matrix are unnecessary. -/
theorem commute_adjugate_of_regular_det (A T : Matrix ι ι R)
    (h : Commute A T) (hdet : IsRegular A.det) :
    Commute A T.adjugate := by
  have hadj := congrArg Matrix.adjugate h.eq
  simp only [Matrix.adjugate_mul_distrib] at hadj
  have hclear : A.det • (A * T.adjugate) = A.det • (T.adjugate * A) := by
    calc
      _ = A * T.adjugate * (A.adjugate * A) := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, mul_one]
      _ = A * (T.adjugate * A.adjugate) * A := by simp only [mul_assoc]
      _ = A * (A.adjugate * T.adjugate) * A := by rw [hadj]
      _ = (A * A.adjugate) * T.adjugate * A := by simp only [mul_assoc]
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.smul_mul]
  show A * T.adjugate = T.adjugate * A
  apply Matrix.ext
  intro i j
  apply hdet.left
  exact congrFun (congrFun hclear i) j

/-- A matrix commuting with a reference also commutes with its cofactor.
This includes singular references over rings with zero divisors. -/
theorem commute_adjugate (A T : Matrix ι ι R) (h : Commute A T) :
    Commute A T.adjugate := by
  let S := A.charmatrix
  let U : Matrix ι ι (Polynomial R) := T.map (Polynomial.C : R →+* Polynomial R)
  have hS : S = (Polynomial.X : Polynomial R) • (1 : Matrix ι ι (Polynomial R)) -
      A.map (Polynomial.C : R →+* Polynomial R) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;>
      simp [S, Matrix.charmatrix_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply, hij]
  have hmap : A.map (Polynomial.C : R →+* Polynomial R) * U =
      U * A.map (Polynomial.C : R →+* Polynomial R) := by
    simpa only [U, ← Matrix.map_mul] using
      congrArg (fun M : Matrix ι ι R => M.map (Polynomial.C : R →+* Polynomial R)) h.eq
  have hSU : Commute S U := by
    show S * U = U * S
    rw [hS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, hmap]
  have hregular : IsRegular S.det := A.charpoly_monic.isRegular
  have hcancel := (commute_adjugate_of_regular_det S U hSU hregular).eq
  rw [hS] at hcancel
  have hC : A.map (Polynomial.C : R →+* Polynomial R) * U.adjugate =
      U.adjugate * A.map (Polynomial.C : R →+* Polynomial R) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one] at hcancel
    exact sub_right_injective hcancel
  have hu : U.adjugate = T.adjugate.map (Polynomial.C : R →+* Polynomial R) :=
    ((Polynomial.C : R →+* Polynomial R).map_adjugate T).symm
  rw [hu, ← Matrix.map_mul, ← Matrix.map_mul] at hC
  show A * T.adjugate = T.adjugate * A
  exact Matrix.map_injective Polynomial.C_injective hC

/-- Two commuting matrices give a symmetric triple product through the
cofactor of a third matrix in their common centralizer. -/
theorem triple_symmetry (A B C : Matrix ι ι R)
    (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C) :
    A * B.adjugate * C = C * B.adjugate * A := by
  have hA := commute_adjugate A B hAB
  have hC := commute_adjugate C B hBC.symm
  calc
    _ = B.adjugate * (A * C) := by rw [hA.eq]; noncomm_ring
    _ = B.adjugate * (C * A) := by rw [hAC.eq]
    _ = _ := by rw [← mul_assoc, ← hC.eq]

/-- Cofactor symmetry survives a common right reference. Only that
common reference is assumed invertible; the middle member may be
singular. All three matrices and their common reference are preserved. -/
theorem rebase_triple (A B C D Di : Matrix ι ι R)
    (hD : Di * D = 1)
    (hAB : Commute (A * Di) (B * Di))
    (hAC : Commute (A * Di) (C * Di))
    (hBC : Commute (B * Di) (C * Di)) :
    A * B.adjugate * C = C * B.adjugate * A := by
  have hrecover (M : Matrix ι ι R) : (M * Di) * D = M := by
    rw [mul_assoc, hD, mul_one]
  have hprod (M N : Matrix ι ι R) :
      M * B.adjugate * N =
        D.det • ((M * Di) * (B * Di).adjugate * (N * Di) * D) := by
    calc
      _ = ((M * Di) * D) * ((B * Di) * D).adjugate * ((N * Di) * D) := by
        rw [hrecover, hrecover, hrecover]
      _ = (M * Di) * (D * D.adjugate) * (B * Di).adjugate * (N * Di) * D := by
        rw [Matrix.adjugate_mul_distrib]
        noncomm_ring
      _ = _ := by
        rw [Matrix.mul_adjugate]
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]
  rw [hprod A C, hprod C A, triple_symmetry _ _ _ hAB hAC hBC]

/-- Every cofactor commutator of a normalized commuting family is zero,
including at singular members of the family. -/
theorem family_cofactor_zero {κ : Type*} (A : κ → Matrix ι ι R)
    (D Di : Matrix ι ι R) (hD : Di * D = 1)
    (hc : ∀ i j, Commute (A i * Di) (A j * Di)) (i r j : κ) :
    A i * (A r).adjugate * A j - A j * (A r).adjugate * A i = 0 := by
  rw [rebase_triple _ _ _ D Di hD (hc i r) (hc i j) (hc r j), sub_self]

end Brent.Paper2.Nonlinear.CofactorCommutation
