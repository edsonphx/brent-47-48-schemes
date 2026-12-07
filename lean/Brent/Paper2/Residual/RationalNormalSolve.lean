import Brent.Paper2.Residual.RationalNormalJacobian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact certificate interface for the unchanged rational normal solve.
The original sixty selected coordinates and four free coordinates are
retained. A candidate is identified with the original inverse-based vector
by its selected residuals and free values; its remaining exact identities
then transfer without evaluating the rational inverse again. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Nonlinear.Receiving

theorem normalVector_normalCols (j : Fin 60) :
    normalVector (normalCols j)=(inv normalPivot).mulVec rhs j := by
  simp [normalVector,normalCols,Array.getD,Fin.isLt]

theorem normalVector_freeCols (j : Fin 4) :
    normalVector (freeCols j)=freeValues j := by
  fin_cases j <;> rfl

theorem normal_coordinates_ext {v w : Fin 64 → Rat}
    (hp : ∀ j : Fin 60, v (normalCols j)=w (normalCols j))
    (hf : ∀ j : Fin 4, v (freeCols j)=w (freeCols j)) : v=w := by
  funext i
  by_cases hi : i.val<60
  · exact hp ⟨i.val,hi⟩
  · have hj : i.val-60<4 := by have := i.isLt; omega
    have he : freeCols ⟨i.val-60,hj⟩=i := by
      apply Fin.ext
      dsimp only [freeCols]
      omega
    simpa only [he] using hf ⟨i.val-60,hj⟩

theorem selected_residual_split (v : Fin 64 → Rat) (i : Fin 60) :
    jacobian.mulVec v (normalRows i)=
      normalPivot.mulVec (fun j => v (normalCols j)) i+
        (jacobian.submatrix normalRows freeCols).mulVec
          (fun j => v (freeCols j)) i := by
  simp only [normalPivot,cache_eq,Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
  exact Fin.sum_univ_add (a:=60) (b:=4)
    (fun j => jacobian (normalRows i) j*v j)

theorem normalPivot_mulVec_of_selected_residuals (v : Fin 64 → Rat)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 60, jacobian.mulVec v (normalRows i)=0) :
    normalPivot.mulVec (fun j => v (normalCols j))=rhs := by
  have hfree : (fun j => v (freeCols j))=freeValues := funext hf
  funext i
  have h := selected_residual_split v i
  rw [hr i,hfree] at h
  change _ = -((jacobian.submatrix normalRows freeCols).mulVec freeValues i)
  linear_combination -h

/-- The same original normal vector is recovered from any exact
candidate with the prescribed four free coordinates. -/
theorem normalVector_eq_of_selected_residuals (v : Fin 64 → Rat)
    (hp : inv normalPivot*normalPivot=1)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 60, jacobian.mulVec v (normalRows i)=0) :
    normalVector=v := by
  have hs := normalPivot_mulVec_of_selected_residuals v hf hr
  have hv : (inv normalPivot).mulVec rhs=(fun j => v (normalCols j)) := by
    rw [← hs,Matrix.mulVec_mulVec,hp,Matrix.one_mulVec]
  apply normal_coordinates_ext
  · intro j
    rw [normalVector_normalCols,hv]
  · intro j
    rw [normalVector_freeCols,hf]

theorem normalVector_eq_of_residuals (v : Fin 64 → Rat)
    (hp : inv normalPivot*normalPivot=1)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 144, residualOf v i=0) :
    normalVector=v := by
  apply normalVector_eq_of_selected_residuals v hp hf
  intro i
  rw [← residualOf_eq_jacobian]
  exact hr (normalRows i)

theorem normal_jacobian_zero_of_certificate (v : Fin 64 → Rat)
    (hp : inv normalPivot*normalPivot=1)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 144, residualOf v i=0) :
    ∀ i : Fin 144, jacobian.mulVec normalVector i=0 := by
  rw [normalVector_eq_of_residuals v hp hf hr]
  intro i
  rw [← residualOf_eq_jacobian]
  exact hr i

theorem normal_residuals_zero_of_certificate (v : Fin 64 → Rat)
    (hp : inv normalPivot*normalPivot=1)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 144, residualOf v i=0) :
    ∀ i : Fin 144, residualOf normalVector i=0 := by
  rw [normalVector_eq_of_residuals v hp hf hr]
  exact hr

theorem normal_total_zero_of_certificate (v : Fin 64 → Rat)
    (hp : inv normalPivot*normalPivot=1)
    (hf : ∀ j : Fin 4, v (freeCols j)=freeValues j)
    (hr : ∀ i : Fin 144, residualOf v i=0)
    (ht : ∀ k i j : I, (velocityOf v 0 k+velocityOf v 1 k) i j=0) :
    ∀ k i j : I, (normal 0 k+normal 1 k) i j=0 := by
  have hv := normalVector_eq_of_residuals v hp hf hr
  simpa only [normal,hv,cache_eq] using ht

end Brent.Paper2.Residual.RationalAnchor
