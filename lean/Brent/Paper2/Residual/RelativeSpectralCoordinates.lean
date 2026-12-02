import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Residual.RelativeTransport
import Brent.Paper2.Residual.RelativeTarget

/-!
Recover the graded polynomial coordinates of a regular commuting
pair. The selected row of the reference-weighted powers is used
for the four coefficients in each parity. A cyclic-row argument
then proves the entire matrix identity: matching four entries is
not itself asserted to imply equality of compatible tensors.

This file is independent of the proof of the nonlinear commutators.
-/
namespace Brent.Paper2.Residual.RelativeSpectralCoordinates
open scoped BigOperators
open Nonlinear
open RegularAt
open Spectral.TransferJacobian (row col elementary)
open RationalAnchor (I parity retained)


section Field
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def recovered (G R A : M K) (e : Fin 2) : Fin 4 → K :=
  (Receiving.inv (rowBasis G R e)).mulVec (rowData A e)

theorem recovered_row (G R A : M K) (e : Fin 2)
    (hu : (rowBasis G R e).det≠0) :
    (rowBasis G R e).mulVec (recovered G R A e)=rowData A e := by
  unfold recovered
  rw [Matrix.mulVec_mulVec,Receiving.inv_right _ hu,Matrix.one_mulVec]

/-- Exact spectral recovery of each original slice from its four
selected coefficients, with no externally supplied expansion. -/
theorem recovered_slice (G R A : M K) (e : Fin 2)
    (hG : Graded 1 G) (hR : Graded 0 R) (hA : Graded e.val A)
    (hu : R.det≠0) (hcyc : IsUnit (krylov G))
    (hc : Commute G (A*Receiving.inv R)) (hp : (rowBasis G R e).det≠0) :
    A=∑ l : Fin 4,recovered G R A e l • (G^(2*l.val+e.val)*R) :=
  recover G R (Receiving.inv R) A e hG hR hA
    (Receiving.inv_right R hu) (Receiving.inv_left R hu) hcyc hc _
    (recovered_row G R A e hp)

end Field

section Anchor
/-- The selected row basis is precisely the one used by the rational
anchor certificate, including the order of the four columns. -/
theorem rowBasis_anchor (g e : Fin 2) :
    rowBasis (RationalAnchor.gen g) (RationalAnchor.ref g) e=
      RationalAnchor.basisPivot g e.val := by
  ext i j
  simp only [rowBasis,RationalAnchor.basisPivot,Matrix.submatrix_apply,
    RationalAnchor.basisPacked,RationalAnchor.packed,RationalAnchor.basis,
    Receiving.cache_eq,RationalAnchor.firstRows,id_eq]
  have he : 2*j.val+e.val<8 := by omega
  have hf : (Fin.ofNat 8 (2*j.val+e.val)).val=2*j.val+e.val := by
    simp [Fin.ofNat,Nat.mod_eq_of_lt he]
  rw [hf]
  have hrow : row (RationalAnchor.firstRows i)=0 := by
    apply Fin.ext
    simp [row,RationalAnchor.firstRows,Fin.ofNat]
    omega
  have hcol : col e.val (RationalAnchor.firstRows i)=
      Fin.ofNat 8 (i.val+4*e.val) := by
    fin_cases e <;> fin_cases i <;> rfl
  rw [hrow,hcol]

theorem rowBasis_anchor_nonzero (g e : Fin 2) :
    (rowBasis (RationalAnchor.gen g) (RationalAnchor.ref g) e).det≠0 := by
  rw [rowBasis_anchor]
  exact InverseReplay.det_nonzero _ (Matrix.ext (RationalAnchor.basis_units g e))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem krylov_anchor_nonzero (g : Fin 2) :
    (krylov (RationalAnchor.gen g)).det≠0 := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fixed_weights_four : ∀ g : Fin 2,∀ l : Fin 4,
    RationalAnchor.coefficients g 4 l=if l=0 then 1 else 0 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fixed_weights_six : ∀ g : Fin 2,∀ l : Fin 4,
    RationalAnchor.coefficients g 6 l=if l=0 then 1 else 0 := by decide +kernel

end Anchor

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

theorem recovered_regular {G A T : M K} {G₀ A₀ T₀ : M Rat}
    (hg : MatAt C G G₀) (ha : MatAt C A A₀) (ht : MatAt C T T₀)
    (e : Fin 2) (hu : (rowBasis G₀ A₀ e).det≠0) (i : Fin 4) :
    At C (recovered G A T e i) (recovered G₀ A₀ T₀ e i) := by
  have hi := matrix_inv C (rowBasis_regular C hg ha e) hu
  unfold recovered Matrix.mulVec dotProduct
  apply RegularAt.sum
  intro j _
  exact RegularAt.mul C (hi i j) (ht 0 (Fin.ofNat 8 (j.val+4*e.val)))

end Regular
end Brent.Paper2.Residual.RelativeSpectralCoordinates
