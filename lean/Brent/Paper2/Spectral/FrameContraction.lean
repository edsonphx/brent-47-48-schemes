import Mathlib.Data.Matrix.Mul

/-! Contracting a sum of decomposable tensors commutes with a change
of frame in each of its three factors. Inverse frames therefore
recover the original ordered factor sum without evaluating its
individual entries. -/
namespace Brent.Paper2.Spectral.FrameContraction
open scoped BigOperators

variable {R S I : Type*} [CommSemiring R] [Fintype S] [Fintype I]

private theorem sum_entry {T : Type*} (s : Finset T) (F : T → Matrix I I R)
    (i j : I) : (∑ t ∈ s, F t) i j = ∑ t ∈ s, F t i j :=
  (congrFun (s.sum_apply i F) j).trans (s.sum_apply j _)

/-- The three matrix actions may be taken term by term in a finite
sum of decomposable tensors. -/
theorem contraction (U V W : Matrix I I R) (a b c : S → I → R)
    (k i j : I) :
    (V * (∑ l : I, U k l •
        Matrix.of (fun x y => ∑ s : S, a s l * b s x * c s y)) *
        W.transpose) i j =
      ∑ s : S, U.mulVec (a s) k * V.mulVec (b s) i * W.mulVec (c s) j := by
  have h : (∑ l : I, U k l •
      Matrix.of (fun x y => ∑ s : S, a s l * b s x * c s y)) =
      ∑ s : S, U.mulVec (a s) k • Matrix.vecMulVec (b s) (c s) := by
    ext x y
    simp only [sum_entry,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (l : I) (s : S) => U k l * (a s l * (b s x * c s y)))
  rw [h]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
    sum_entry,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,mul_assoc]

/-- Applying the three inverse frames to the transformed tensor
recovers its original ordered decomposition. -/
theorem inverse_contraction [DecidableEq I]
    (U V W : (Matrix I I R)ˣ) (a b c : S → I → R) (k i j : I) :
    ((↑V⁻¹ : Matrix I I R) *
      (∑ l : I, (↑U⁻¹ : Matrix I I R) k l •
        Matrix.of (fun x y => ∑ s : S,
          (U : Matrix I I R).mulVec (a s) l *
          (V : Matrix I I R).mulVec (b s) x *
          (W : Matrix I I R).mulVec (c s) y)) *
      (↑W⁻¹ : Matrix I I R).transpose) i j =
        ∑ s : S, a s k * b s i * c s j := by
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec] using
    contraction (↑U⁻¹ : Matrix I I R) (↑V⁻¹ : Matrix I I R)
      (↑W⁻¹ : Matrix I I R)
      (fun s => (U : Matrix I I R).mulVec (a s))
      (fun s => (V : Matrix I I R).mulVec (b s))
      (fun s => (W : Matrix I I R).mulVec (c s)) k i j

end Brent.Paper2.Spectral.FrameContraction
