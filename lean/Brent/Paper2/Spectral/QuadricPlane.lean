import Brent.Paper2.Residual.RationalGraphAnchor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual target-only common-quadric coefficients form an
affine plane. The two parameters are xi and zeta; the other three
are solved by the target three-row minor. No choice of a transfer
matrix is used in this construction. -/
namespace Brent.Paper2.Spectral.QuadricPlane
open scoped BigOperators
variable {R ι : Type*} [CommRing R]

def affine (d : Fin 3 → R) (C : Matrix (Fin 3) (Fin 2) R)
    (v : Fin 2 → R) : Fin 3 → R := d-C.mulVec v

theorem affine_solves (B : Matrix ι (Fin 3) R)
    (E : Matrix ι (Fin 2) R) (rhs : ι → R)
    (d : Fin 3 → R) (C : Matrix (Fin 3) (Fin 2) R)
    (hd : B.mulVec d=rhs) (hC : B*C=E) (v : Fin 2 → R) :
    B.mulVec (affine d C v)+E.mulVec v=rhs := by
  rw [affine,Matrix.mulVec_sub,← Matrix.mulVec_mulVec,hC,hd]
  abel

theorem affine_unique (B : Matrix ι (Fin 3) R)
    (E : Matrix ι (Fin 2) R) (rhs : ι → R)
    (d : Fin 3 → R) (C : Matrix (Fin 3) (Fin 2) R)
    (hd : B.mulVec d=rhs) (hC : B*C=E)
    (sel : Fin 3 → ι) (hu : IsUnit (B.submatrix sel id).det)
    (v : Fin 2 → R) (w : Fin 3 → R)
    (hw : B.mulVec w+E.mulVec v=rhs) : w=affine d C v := by
  have h : B.mulVec w=B.mulVec (affine d C v) := by
    apply add_right_cancel (b:=E.mulVec v)
    rw [hw,affine_solves B E rhs d C hd hC v]
  have hs : (B.submatrix sel id).mulVec (w-affine d C v)=0 := by
    funext i
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr (congrFun h (sel i))
  exact sub_eq_zero.mp (Closure.mulVec_zero_of_unit_det _ hu _ hs)

namespace Anchor
open Residual.RationalAnchor
abbrev Rows := Fin 64

def base (g : Fin 9) : Matrix Rows (Fin 3) Rat :=
  fun i j => quadMatrix g (Fin.ofNat 128 i.val) (Fin.ofNat 5 j.val)
def extra (g : Fin 9) : Matrix Rows (Fin 2) Rat :=
  fun i j => quadMatrix g (Fin.ofNat 128 i.val) (Fin.ofNat 5 (3+j.val))
def rhs (g : Fin 9) : Rows → Rat :=
  fun i => quadRhs g (Fin.ofNat 128 i.val)
def sel (g : Fin 9) (i : Fin 3) : Rows :=
  Fin.ofNat 64 (quadRows g (Fin.ofNat 5 i.val)).val

def d (g : Fin 9) : Fin 3 → Rat :=
  (inverse (targetMinor g)).mulVec (fun i => rhs g (sel g i))
def C (g : Fin 9) : Matrix (Fin 3) (Fin 2) Rat :=
  fun i j => targetCoefficient g j i

theorem pivot_binding (g : Fin 9) :
    (base g).submatrix (sel g) id=targetMinor g := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem extra_binding (g : Fin 9) : base g*C g=extra g := by
  ext i j
  simpa [base,C,extra,Matrix.mul_apply,mul_comm] using (target_word_checks g j i).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem rhs_binding : ∀ g : Fin 9, ∀ i : Rows,
    (base g).mulVec (d g) i=rhs g i := by decide +kernel

theorem plane (g : Fin 9) (v : Fin 2 → Rat) :
    (base g).mulVec (affine (d g) (C g) v)+(extra g).mulVec v=rhs g :=
  affine_solves _ _ _ _ _ (funext (rhs_binding g)) (extra_binding g) v

def free (g : Fin 9) : Fin 2 → Rat := fun j => quadCoeff g (Fin.ofNat 5 (3+j.val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem marked_plane : ∀ g : Fin 9, ∀ i : Fin 3,
    affine (d g) (C g) (free g) i=quadCoeff g (Fin.ofNat 5 i.val) := by decide +kernel

end Anchor
end Brent.Paper2.Spectral.QuadricPlane
