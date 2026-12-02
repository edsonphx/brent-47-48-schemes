import Brent.Paper2.Residual.LinearOperators

/-! Extract the matrix of an exact linear coefficient operator by its
values on the standard basis. The equality H e = operator(e) is a
linear algebra theorem, not a rank receipt or an empirical test. -/
namespace Brent.Paper2.Residual.CoefficientMatrix
open LinearOperators NormalizedTotal

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  {r m : Nat}

abbrev ResidualMap (R : Type*) [CommRing R] (r : Nat) (I : Type*) :=
  (Fin r → R) →ₗ[R] Mat I R

def ordinaryFirst (N : ResidualMap R r I) (C : (Mat I R)ˣ) :
    ResidualMap R r I := right N (↑C⁻¹ : Mat I R)

def ordinarySecond (N E : ResidualMap R r I)
    (C : (Mat I R)ˣ) (D : Mat I R) : ResidualMap R r I :=
  -E-right (ordinaryFirst N C) D

def movingSecond (h : R) (N E : ResidualMap R r I)
    (Cbar : (Mat I R)ˣ) (D : Mat I R) : ResidualMap R r I :=
  -right (ordinaryFirst N Cbar) D-h • E

/-- Select the parity-compatible scalar entries of the two equations.
Selection is supplied explicitly for each group. -/
def selected (F G : ResidualMap R r I)
    (entry : Fin m → Fin 2 × I × I) :
    (Fin r → R) →ₗ[R] Fin m → R where
  toFun e i := if (entry i).1=0 then F e (entry i).2.1 (entry i).2.2
    else G e (entry i).2.1 (entry i).2.2
  map_add' x y := by
    funext i
    by_cases h : (entry i).1=0 <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : (entry i).1=0 <;> simp [h]

noncomputable def matrix (F G : ResidualMap R r I)
    (entry : Fin m → Fin 2 × I × I) : Matrix (Fin m) (Fin r) R :=
  LinearMap.toMatrix' (selected F G entry)

theorem matrix_entry (F G : ResidualMap R r I)
    (entry : Fin m → Fin 2 × I × I) (i : Fin m) (j : Fin r) :
    matrix F G entry i j=selected F G entry (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

theorem matrix_apply (F G : ResidualMap R r I)
    (entry : Fin m → Fin 2 × I × I) (e : Fin r → R) :
    (matrix F G entry).mulVec e=selected F G entry e :=
  LinearMap.toMatrix'_mulVec _ _

end Brent.Paper2.Residual.CoefficientMatrix
