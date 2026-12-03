import Brent.Paper2.Nonlinear.QuinticCoefficientSampling
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A triple product through a four-by-four adjugate has degree at most
five when its three factors are affine pencils. The coefficient vector
is obtained from the polynomial itself, so no determinant expansion or
sample of another variable is used in the degree argument. -/
namespace Brent.Paper2.Nonlinear.QuinticCofactorPencil
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R]
abbrev M (R : Type*) := Matrix (Fin 4) (Fin 4) R

def pencil (A B : M R) : M (Polynomial R) :=
  (Polynomial.X : Polynomial R) • B.map Polynomial.C+A.map Polynomial.C

def word (A B C D E F : M R) : M (Polynomial R) :=
  pencil A B*(pencil C D).adjugate*pencil E F

def difference (A B : Fin 6 → M R) : M (Polynomial R) :=
  word (A 0) (B 0) (A 1) (B 1) (A 2) (B 2)-
    word (A 3) (B 3) (A 4) (B 4) (A 5) (B 5)

def value (A B : Fin 6 → M R) (x : R) : M R :=
  (A 0+x • B 0)*(A 1+x • B 1).adjugate*(A 2+x • B 2)-
    (A 3+x • B 3)*(A 4+x • B 4).adjugate*(A 5+x • B 5)

theorem pencil_evaluation (A B : M R) (x : R) :
    (pencil A B).map (Polynomial.evalRingHom x)=A+x • B := by
  ext i j
  simp [pencil,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pencil_degree (A B : M R) (i j : Fin 4) :
    ((pencil A B) i j).natDegree≤1 := by
  dsimp only [pencil,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
  compute_degree

theorem adjugate_degree (A B : M R) (i j : Fin 4) :
    ((pencil A B).adjugate i j).natDegree≤3 := by
  have hs : (pencil A B).submatrix j.succAbove i.succAbove=
      (Polynomial.X : Polynomial R) • (B.submatrix j.succAbove i.succAbove).map Polynomial.C+
        (A.submatrix j.succAbove i.succAbove).map Polynomial.C := by
    ext a b
    rfl
  have hd : ((pencil A B).submatrix j.succAbove i.succAbove).det.natDegree≤3 := by
    rw [hs]
    simpa only [Fintype.card_fin] using
      (Polynomial.natDegree_det_X_add_C_le
        (B.submatrix j.succAbove i.succAbove)
        (A.submatrix j.succAbove i.succAbove))
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_pow_le_of_le (j.val+i.val)
      (show (-1 : Polynomial R).natDegree≤0 by simp)) hd

theorem multiplication_degree (A B : M (Polynomial R)) (a b : ℕ)
    (ha : ∀ i j,(A i j).natDegree≤a)
    (hb : ∀ i j,(B i j).natDegree≤b) (i j : Fin 4) :
    ((A*B) i j).natDegree≤a+b := by
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_mul_le_of_le (ha i k) (hb k j)

theorem word_degree (A B C D E F : M R) (i j : Fin 4) :
    (word A B C D E F i j).natDegree≤5 := by
  exact multiplication_degree
    (pencil A B*(pencil C D).adjugate) (pencil E F) 4 1
    (multiplication_degree (pencil A B) (pencil C D).adjugate 1 3
      (pencil_degree A B) (adjugate_degree C D))
    (pencil_degree E F) i j

theorem difference_degree (A B : Fin 6 → M R) (i j : Fin 4) :
    (difference A B i j).natDegree≤5 := by
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (word_degree _ _ _ _ _ _ i j) (word_degree _ _ _ _ _ _ i j))

theorem word_evaluation (A B C D E F : M R) (x : R) (i j : Fin 4) :
    Polynomial.eval x (word A B C D E F i j)=
      ((A+x • B)*(C+x • D).adjugate*(E+x • F)) i j := by
  have hc : (pencil C D).adjugate.map (Polynomial.evalRingHom x)=
      ((pencil C D).map (Polynomial.evalRingHom x)).adjugate :=
    (Polynomial.evalRingHom x).map_adjugate _
  have hm : (word A B C D E F).map (Polynomial.evalRingHom x)=
      (A+x • B)*(C+x • D).adjugate*(E+x • F) := by
    rw [word,Matrix.map_mul,Matrix.map_mul,hc,
      pencil_evaluation,pencil_evaluation,pencil_evaluation]
  exact congrArg (fun N : M R => N i j) hm

theorem difference_evaluation (A B : Fin 6 → M R) (x : R) (i j : Fin 4) :
    Polynomial.eval x (difference A B i j)=value A B x i j := by
  change Polynomial.eval x
    (word (A 0) (B 0) (A 1) (B 1) (A 2) (B 2) i j-
      word (A 3) (B 3) (A 4) (B 4) (A 5) (B 5) i j)=_
  rw [Polynomial.eval_sub,word_evaluation,word_evaluation]
  rfl

theorem evaluation_as_coefficients (p : Polynomial R) (hp : p.natDegree≤5) (x : R) :
    p.eval x=QuinticCoefficientSampling.evaluate
      (fun i : Fin 6 => p.coeff i.val) x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [QuinticCoefficientSampling.evaluate,Finset.sum_range_succ]

variable [IsDomain R] [CharZero R]

/-- Six scalar samples determine this matrix identity over an arbitrary
characteristic-zero domain. The affine coefficients remain unrestricted. -/
theorem zero_of_samples (A B : Fin 6 → M R)
    (h : ∀ q : Fin 6,value A B (QuinticCoefficientSampling.nodes q)=0) (x : R) :
    value A B x=0 := by
  ext i j
  change value A B x i j=0
  rw [← difference_evaluation,evaluation_as_coefficients _ (difference_degree A B i j)]
  apply QuinticCoefficientSampling.zero_of_samples
  intro q
  rw [← evaluation_as_coefficients _ (difference_degree A B i j),
    difference_evaluation,h q]
  rfl

end
end Brent.Paper2.Nonlinear.QuinticCofactorPencil
