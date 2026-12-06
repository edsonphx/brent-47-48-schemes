import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Nonlinear.RegularAt

/-! Exact regular lifts of powers, cyclic rows and parity row bases.
The determinant-unit criterion uses the original regular context and its
residue. These existing generic proofs require no relative rank chart. -/
namespace Brent.Paper2.Residual.RelativeSpectralCoordinates
open scoped BigOperators
open Nonlinear RegularAt
open RationalAnchor (I)

section Regular
variable {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
variable (C : Context R K)

theorem matrix_pow_regular {A : M K} {A₀ : M Rat}
    (h : MatAt C A A₀) (n : Nat) : MatAt C (A^n) (A₀^n) := by
  induction n with
  | zero => simpa using matrix_one C (I:=I)
  | succ n ih =>
    simpa only [pow_succ] using matrix_mul C ih h

theorem krylov_regular {G : M K} {G₀ : M Rat} (h : MatAt C G G₀) :
    MatAt C (krylov G) (krylov G₀) :=
  fun i j => matrix_pow_regular C h i.val 0 j

theorem rowBasis_regular {G A : M K} {G₀ A₀ : M Rat}
    (hg : MatAt C G G₀) (ha : MatAt C A A₀) (e : Fin 2) :
    MatAt C (rowBasis G A e) (rowBasis G₀ A₀ e) :=
  fun i j => matrix_mul C (matrix_pow_regular C hg (2*j.val+e.val)) ha
    0 (Fin.ofNat 8 (i.val+4*e.val))

theorem det_unit_of_regular {n : Nat} {A : Matrix (Fin n) (Fin n) K}
    {A₀ : Matrix (Fin n) (Fin n) Rat} (h : MatAt C A A₀)
    (hd : A₀.det≠0) : IsUnit A := by
  obtain ⟨L,he,hm⟩ := matrix_lift C h
  have hu : IsUnit L.det := C.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]
    exact hd)
  have hL := (Matrix.isUnit_iff_isUnit_det L).mpr hu
  simpa only [RingHom.mapMatrix_apply,he] using hL.map (RingHom.mapMatrix C.emb)

end Regular
end Brent.Paper2.Residual.RelativeSpectralCoordinates
