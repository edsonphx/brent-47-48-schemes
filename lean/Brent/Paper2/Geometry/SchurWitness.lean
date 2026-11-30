import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The separating 5-minor of a receiver with a fixed invertible
4-pivot is a unit multiple of its scalar Schur coordinate. This
identity remains valid in the local ring, including before passing
to the fraction field. -/
namespace Brent.Paper2.Geometry.SchurWitness

variable {R : Type*} [CommRing R]

def bordered (A : Matrix (Fin 4) (Fin 4) R)
    (b : Matrix (Fin 4) (Fin 1) R) (c : Matrix (Fin 1) (Fin 4) R)
    (d : R) : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) R :=
  Matrix.fromBlocks A b c (fun _ _ => d)

def schur (A : Matrix (Fin 4) (Fin 4) R) [Invertible A]
    (b : Matrix (Fin 4) (Fin 1) R) (c : Matrix (Fin 1) (Fin 4) R)
    (d : R) : R := d-(c*⅟A*b) 0 0

theorem determinant (A : Matrix (Fin 4) (Fin 4) R) [Invertible A]
    (b : Matrix (Fin 4) (Fin 1) R) (c : Matrix (Fin 1) (Fin 4) R) (d : R) :
    (bordered A b c d).det=A.det*schur A b c d := by
  unfold bordered schur
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_fin_one]
  rfl

theorem separates [IsDomain R] (A : Matrix (Fin 4) (Fin 4) R) [Invertible A]
    (b : Matrix (Fin 4) (Fin 1) R) (c : Matrix (Fin 1) (Fin 4) R)
    (d : R) (hdet : IsUnit A.det) (hh : schur A b c d≠0) :
    (bordered A b c d).det≠0 := by
  rw [determinant]
  exact mul_ne_zero hdet.ne_zero hh

theorem vanishes (A : Matrix (Fin 4) (Fin 4) R) [Invertible A]
    (b : Matrix (Fin 4) (Fin 1) R) (c : Matrix (Fin 1) (Fin 4) R)
    (d : R) (hh : schur A b c d=0) :
    (bordered A b c d).det=0 := by
  rw [determinant,hh,mul_zero]

end Brent.Paper2.Geometry.SchurWitness
