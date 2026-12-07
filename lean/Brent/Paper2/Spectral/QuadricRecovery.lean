import Brent.Paper2.Spectral.QuadricPlane
import Brent.Paper2.Closure

/-! Recover the two free common-quadric coefficients from the
physical transfer matrices. The five selected rows of the combined
target/transfer equations give an actual regular inverse on the
unit-minor open, not an inverse inferred from a dimension count. -/
namespace Brent.Paper2.Spectral.QuadricRecovery
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev I := Fin 8
abbrev M (R : Type*) := Matrix I I R

def index (i : Fin 128) : I × I :=
  (Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)

def words (a b c Z : M R) (i : Fin 128) (j : Fin 5) : R :=
  let (r,s) := index i
  (if i.val<64 then
    (![a,1,c*c,b*c,b*b] : Fin 5 → M R) j
   else (![0,0,Z*Z,Z,1] : Fin 5 → M R) j) r s

def rhs (a X : M R) (i : Fin 128) : R :=
  let (r,s) := index i;
  -(if i.val<64 then a*a else X*X) r s

def pivot (a b c Z : M R) (sel : Fin 5 → Fin 128) :
    Matrix (Fin 5) (Fin 5) R := (Matrix.of (words a b c Z)).submatrix sel id

noncomputable def recover (a b c X Z : M R) (sel : Fin 5 → Fin 128) :
    Fin 5 → R := (pivot a b c Z sel)⁻¹ |>.mulVec (rhs a X ∘ sel)

def free (q : Fin 5 → R) : Fin 2 → R :=
  fun j => q (Fin.ofNat 5 (3+j.val))

theorem selected_equations (a b c X Z : M R)
    (q : Fin 5 → R) (sel : Fin 5 → Fin 128)
    (h : (Matrix.of (words a b c Z)).mulVec q=rhs a X) :
    (pivot a b c Z sel).mulVec q=rhs a X ∘ sel := by
  funext i
  exact congrFun h (sel i)

theorem recover_eq (a b c X Z : M R)
    (q : Fin 5 → R) (sel : Fin 5 → Fin 128)
    (hu : IsUnit (pivot a b c Z sel).det)
    (h : (Matrix.of (words a b c Z)).mulVec q=rhs a X) :
    recover a b c X Z sel=q := by
  unfold recover
  rw [← selected_equations a b c X Z q sel h,
    ← Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]

theorem free_recovered (a b c X Z : M R)
    (q : Fin 5 → R) (sel : Fin 5 → Fin 128)
    (hu : IsUnit (pivot a b c Z sel).det)
    (h : (Matrix.of (words a b c Z)).mulVec q=rhs a X) :
    free (recover a b c X Z sel)=free q := by rw [recover_eq _ _ _ _ _ q sel hu h]

/-- A coefficient vector is recovered from the actual five-row
system when the two matrix quadrics hold. -/
theorem equations_of_quadrics (a b c X Z : M R) (q : Fin 5 → R)
    (ht : a*a+q 0 • a+q 1 • (1 : M R)+q 2 • (c*c)+
      q 3 • (b*c)+q 4 • (b*b)=0)
    (hx : X*X+q 2 • (Z*Z)+q 3 • Z+q 4 • (1 : M R)=0) :
    (Matrix.of (words a b c Z)).mulVec q=rhs a X := by
  funext i
  by_cases h : i.val<64
  · have hh := congrArg (fun m : M R => m (index i).1 (index i).2) ht
    simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh
    simp [Matrix.mulVec,dotProduct,words,rhs,h,Fin.sum_univ_succ]
    linear_combination hh
  · have hh := congrArg (fun m : M R => m (index i).1 (index i).2) hx
    simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hh
    simp [Matrix.mulVec,dotProduct,words,rhs,h,Fin.sum_univ_succ]
    linear_combination hh

namespace Anchor
open Residual.RationalAnchor

def matrix (g : Fin 9) : Matrix (Fin 128) (Fin 5) Rat :=
  let G := group g
  Matrix.of (words G.a G.b G.c G.Z)

theorem matrix_binding (g : Fin 9) : matrix g=quadMatrix g := by
  ext i j
  fin_cases j <;> rfl

theorem rhs_binding (g : Fin 9) :
    rhs (group g).a (group g).X=quadRhs g := rfl

theorem pivot_binding (g : Fin 9) :
    pivot (group g).a (group g).b (group g).c (group g).Z (quadRows g)=quadMinor g := by
  change (matrix g).submatrix (quadRows g) id=quadMinor g
  rw [matrix_binding,quadMinor]

theorem actual_recover (g : Fin 9) :
    recover (group g).a (group g).b (group g).c (group g).X (group g).Z
      (quadRows g)=quadCoeff g := by
  apply recover_eq
  · rw [pivot_binding]
    exact (quad_minor_ne_zero g).isUnit
  · change (matrix g).mulVec (quadCoeff g)=rhs (group g).a (group g).X
    rw [matrix_binding,rhs_binding]
    exact funext (quad_checks g)

end Anchor
end Brent.Paper2.Spectral.QuadricRecovery
