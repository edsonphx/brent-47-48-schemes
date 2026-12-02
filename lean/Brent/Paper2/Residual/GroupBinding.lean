import Brent.Paper2.Residual.CoefficientMatrix

/-! Connect the actual pair of spectral equations to its derived
coefficient matrix. Each group uses the same residual vector e, but
its own parity entries and reference-dependent linear operators. -/
namespace Brent.Paper2.Residual.GroupBinding
open Spectral NormalizedTotal CoefficientMatrix
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  {r m : Nat}

def entries (F G : Mat I R) (sel : Fin m → Fin 2 × I × I) : Fin m → R :=
  fun i => if (sel i).1=0 then F (sel i).2.1 (sel i).2.2
    else G (sel i).2.1 (sel i).2.2

theorem ordinary (h : R) (X Z f₂ D : Mat I R)
    (N E : ResidualMap R r I) (C : (Mat I R)ˣ)
    (e : Fin r → R) (sel : Fin m → Fin 2 × I × I)
    (h1 : bracket X Z*(C : Mat I R)=h • N e)
    (h2 : f₂+bracket X Z*D= -(h • E e)) :
    ∀ i, entries (bracket X Z) f₂ sel i =
      h*(matrix (ordinaryFirst N C) (ordinarySecond N E C D) sel).mulVec e i := by
  obtain ⟨hf,hg⟩ := Pullback.ordinary h X Z (N e) (E e) f₂ D C h1 h2
  intro i
  rw [matrix_apply,hf,hg]
  by_cases hi : (sel i).1=0 <;>
    simp [entries,selected,hi,ordinaryFirst,ordinarySecond,
      LinearOperators.right,Matrix.smul_apply,smul_eq_mul]

theorem moving [IsDomain R] (h : R) (hh : h≠0) (X Z f₂ D : Mat I R)
    (N E : ResidualMap R r I) (Cbar : (Mat I R)ˣ)
    (e : Fin r → R) (sel : Fin m → Fin 2 × I × I)
    (h1 : bracket X Z*(h • (Cbar : Mat I R))=h • N e)
    (h2 : f₂+bracket X Z*D= -(h • E e)) :
    ∀ i, entries (bracket X Z) f₂ sel i =
      (matrix (ordinaryFirst N Cbar) (movingSecond h N E Cbar D) sel).mulVec e i := by
  obtain ⟨hf,hg⟩ := Pullback.moving h hh X Z (N e) (E e) f₂ D Cbar h1 h2
  intro i
  rw [matrix_apply,hf,hg]
  by_cases hi : (sel i).1=0 <;>
    simp [entries,selected,hi,ordinaryFirst,movingSecond,LinearOperators.right]

end Brent.Paper2.Residual.GroupBinding
