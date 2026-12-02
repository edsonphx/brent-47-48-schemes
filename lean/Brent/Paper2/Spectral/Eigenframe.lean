import Brent.Paper2.Spectral.Projectors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Choose columns of an ordered eigenframe by applying the lifted
projectors to the old marked columns. The reduction is exactly the
marked frame, not an unspecified permutation or scaling. The
existence of the lifted roots is kept separate from this construction. -/
namespace Brent.Paper2.Spectral.Eigenframe
open scoped BigOperators

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def basis (P : I → Matrix I I R) (B : Matrix I I R) : Matrix I I R :=
  fun a i => (P i * B) a i

theorem basis_eigen (G B : Matrix I I R) (eigenvalue : I → R)
    (P : I → Matrix I I R)
    (h : ∀ i, G*P i = eigenvalue i • P i) :
    G*basis P B = basis P B*Matrix.diagonal eigenvalue := by
  ext a i
  calc
    (G*basis P B) a i = (G*(P i*B)) a i := by
      simp [basis,Matrix.mul_apply]
    _ = ((G*P i)*B) a i := by rw [mul_assoc]
    _ = ((eigenvalue i • P i)*B) a i := by rw [h]
    _ = (basis P B*Matrix.diagonal eigenvalue) a i := by
      rw [Matrix.mul_diagonal]
      simp only [basis,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem marked_projector_column (B : (Matrix I I R)ˣ) (i : I) :
    Projectors.projector B i*(B : Matrix I I R) =
      (B : Matrix I I R)*Projectors.coordinate i := by
  simp [Projectors.projector,mul_assoc]

theorem basis_at_mark (B : (Matrix I I R)ˣ) :
    basis (Projectors.projector B) (B : Matrix I I R) = (B : Matrix I I R) := by
  ext a i
  change (Projectors.projector B i*(B : Matrix I I R)) a i = _
  rw [marked_projector_column B i]
  simp [Projectors.coordinate,Matrix.mul_diagonal]

theorem map_basis {S : Type*} [CommRing S] (f : R →+* S)
    (P : I → Matrix I I R) (B : Matrix I I R) :
    (basis P B).map f = basis (fun i => (P i).map f) (B.map f) := by
  ext a i
  simp [basis,Matrix.mul_apply,map_sum,map_mul]

/-- Reduction of the lifted basis is the prescribed invertible frame.
This is the exact input needed for the local-ring determinant-unit
argument; it does not require the base ring to be reduced. -/
theorem basis_reduction {S : Type*} [CommRing S] (f : R →+* S)
    (P : I → Matrix I I R) (B : Matrix I I R)
    (B₀ : (Matrix I I S)ˣ)
    (hP : ∀ i, (P i).map f = Projectors.projector B₀ i)
    (hB : B.map f = (B₀ : Matrix I I S)) :
    (basis P B).map f = (B₀ : Matrix I I S) := by
  rw [map_basis,hB]
  have hh : (fun i => (P i).map f) = Projectors.projector B₀ := funext hP
  rw [hh,basis_at_mark]

/-- Any map reflecting scalar units (e.g. a local-ring residue map)
makes the lifted eigenframe invertible once its marked reduction is
the prescribed unit matrix. The reflection hypothesis is explicit. -/
theorem basis_isUnit_of_reduction {S : Type*} [CommRing S]
    (f : R →+* S) (reflect : ∀ x : R, IsUnit (f x) → IsUnit x)
    (P : I → Matrix I I R) (B : Matrix I I R)
    (B₀ : (Matrix I I S)ˣ)
    (hP : ∀ i, (P i).map f = Projectors.projector B₀ i)
    (hB : B.map f = (B₀ : Matrix I I S)) :
    IsUnit (basis P B) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply reflect
  rw [RingHom.map_det,RingHom.mapMatrix_apply,basis_reduction f P B B₀ hP hB]
  exact (Matrix.isUnit_iff_isUnit_det _).mp B₀.isUnit

theorem diagonalize_basis (G : Matrix I I R) (U : (Matrix I I R)ˣ)
    (eigenvalue : I → R) (h : G*(U : Matrix I I R) = (U : Matrix I I R)*Matrix.diagonal eigenvalue) :
    (↑U⁻¹ : Matrix I I R)*G*(U : Matrix I I R) = Matrix.diagonal eigenvalue := by
  rw [mul_assoc,h,← mul_assoc]
  simp

end Brent.Paper2.Spectral.Eigenframe
