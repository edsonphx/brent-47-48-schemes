import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact assembly of the two four-dimensional parity blocks over a
commutative ring, including the square-zero coefficient ring. -/
namespace Brent.Paper2.Nonlinear.ParityBlockAssembly
open scoped BigOperators
variable {R : Type*} [CommRing R]

def assemble (B : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 8) (Fin 8) R :=
  fun i j => B (Fin.ofNat 2 (i.val/4)) (Fin.ofNat 2 (j.val/4))
    (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def extract (A : Matrix (Fin 8) (Fin 8) R) (g k : Fin 2) :
    Matrix (Fin 4) (Fin 4) R :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*k.val+j.val))

@[simp] theorem extract_assemble
    (B : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) R) (g k : Fin 2) :
    extract (assemble B) g k=B g k := by
  ext i j
  fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem assemble_extract (A : Matrix (Fin 8) (Fin 8) R) :
    assemble (extract A)=A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem ext_blocks {A B : Matrix (Fin 8) (Fin 8) R}
    (h : ∀ g k, extract A g k=extract B g k) : A=B := by
  rw [← assemble_extract A,← assemble_extract B]
  exact congrArg assemble (funext fun g => funext fun k => h g k)

theorem assemble_mul
    (A B : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    assemble A*assemble B=
      assemble (fun g k => ∑ h : Fin 2,A g h*B h k) := by
  ext i j
  simp [assemble,Matrix.mul_apply,Matrix.sum_apply,Matrix.add_apply,
    Fin.sum_univ_succ,Fin.ofNat] <;> ring

theorem assemble_one :
    assemble (fun g k : Fin 2 => if g=k then (1 : Matrix (Fin 4) (Fin 4) R) else 0)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def diagonal (A : Fin 2 → Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 8) (Fin 8) R :=
  assemble (fun g k => if g=k then A g else 0)

def offDiagonal (A : Fin 2 → Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 8) (Fin 8) R :=
  assemble (fun g k => if g=k then 0 else A g)

@[simp] theorem diagonal_mul (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    diagonal A*diagonal B=diagonal (fun g => A g*B g) := by
  rw [diagonal,diagonal,assemble_mul]
  congr 1
  funext g k
  fin_cases g <;> fin_cases k <;> simp [Fin.sum_univ_two]

@[simp] theorem diagonal_offDiagonal (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    diagonal A*offDiagonal B=offDiagonal (fun g => A g*B g) := by
  rw [diagonal,offDiagonal,assemble_mul]
  congr 1
  funext g k
  fin_cases g <;> fin_cases k <;> simp [Fin.sum_univ_two]

@[simp] theorem offDiagonal_diagonal (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    offDiagonal A*diagonal B=offDiagonal (fun g => A g*B (1-g)) := by
  rw [offDiagonal,diagonal,assemble_mul]
  congr 1
  funext g k
  fin_cases g <;> fin_cases k <;> simp [Fin.sum_univ_two]

@[simp] theorem offDiagonal_mul (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R) :
    offDiagonal A*offDiagonal B=diagonal (fun g => A g*B (1-g)) := by
  rw [offDiagonal,offDiagonal,assemble_mul]
  congr 1
  funext g k
  fin_cases g <;> fin_cases k <;> simp [Fin.sum_univ_two]

theorem diagonal_one : diagonal (fun _ : Fin 2 => (1 : Matrix (Fin 4) (Fin 4) R))=1 :=
  assemble_one

/-- Intertwining of both parity blocks is precisely a full even--odd
commutation equation over the coefficient ring itself. -/
theorem commute_of_intertwining (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R)
    (h : ∀ g, A g*B g=B g*A (1-g)) : Commute (diagonal A) (offDiagonal B) := by
  show diagonal A*offDiagonal B=offDiagonal B*diagonal A
  rw [diagonal_offDiagonal,offDiagonal_diagonal]
  exact congrArg offDiagonal (funext h)

/-- The two diagonal products determine commutation of full odd
operators, including both parity blocks over a square-zero ring. -/
theorem commute_odd_of_products (A B : Fin 2 → Matrix (Fin 4) (Fin 4) R)
    (h : ∀ g, A g*B (1-g)=B g*A (1-g)) :
    Commute (offDiagonal A) (offDiagonal B) := by
  show offDiagonal A*offDiagonal B=offDiagonal B*offDiagonal A
  rw [offDiagonal_mul,offDiagonal_mul]
  exact congrArg diagonal (funext h)

end Brent.Paper2.Nonlinear.ParityBlockAssembly
