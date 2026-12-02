import Brent.Paper2.Residual.MixedStack
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! Replace the 576×84 projected coefficient matrix by an augmented
matrix with 414 spectral directions and 84 residual columns.

At the anchor, if J_I=L P with P the invertible 46×46 spectral
pivot, the left block is exactly diag(J_I). Full column rank of
[diag(J_I) | H] is sufficient for exact residual closure, without
explicitly constructing H-L H_selected or using historical row
choices. This does not assert full rank of the actual anchor matrix. -/
namespace Brent.Paper2.Residual.AugmentedRank
open scoped BigOperators
open RelativeClosure MixedStack

variable {R : Type*} [CommRing R]
  {n m r s : Nat}

abbrev Cols (n s r : Nat) := (Fin n × Fin s) ⊕ Fin r

def augmented (B : Fin n → Matrix (Fin m) (Fin s) R)
    (H : Fin n → Matrix (Fin m) (Fin r) R) :
    Matrix (Fin n × Fin m) (Cols n s r) R :=
  fun a c => match c with
    | .inl b => if a.1=b.1 then B a.1 a.2 b.2 else 0
    | .inr j => H a.1 a.2 j

theorem augmented_apply
    (B : Fin n → Matrix (Fin m) (Fin s) R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (u : Fin n × Fin s → R) (e : Fin r → R) (a : Fin n) (i : Fin m) :
    (augmented B H).mulVec (Sum.elim u e) (a,i)=
      (B a).mulVec (fun j => u (a,j)) i+(H a).mulVec e i := by
  classical
  simp [augmented,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem e_zero_of_augmented_unit
    (B : Fin n → Matrix (Fin m) (Fin s) R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (u : Fin n × Fin s → R) (e : Fin r → R)
    (rows : Cols n s r → Fin n × Fin m)
    (h : (augmented B H).mulVec (Sum.elim u e)=0)
    (hu : IsUnit ((augmented B H).submatrix rows id).det) :
    e=0 := by
  have hs : ((augmented B H).submatrix rows id).mulVec (Sum.elim u e)=0 := by
    funext i
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun h (rows i)
  have hv := Closure.mulVec_zero_of_unit_det _ hu _ hs
  funext j
  exact congrFun hv (Sum.inr j)

/-- The pivot basis may be changed independently in each spectral group.
In the application the basis-change matrices are the spectral pivot
Jacobians, so the augmented matrix is assembled from derivatives and H
directly. -/
theorem augmented_zero_of_stack
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m)
    (P : Fin n → (Matrix (Fin s) (Fin s) R)ˣ)
    (e : Fin r → R)
    (hz : (stack H L sel).mulVec e=0) :
    ∃ u : Fin n × Fin s → R,
      (augmented (fun a => L a*(P a : Matrix (Fin s) (Fin s) R)) H).mulVec
        (Sum.elim u e)=0 := by
  let v (a : Fin n) (j : Fin s) := (H a).mulVec e (sel a j)
  let u (a : Fin n × Fin s) :=
    -((↑(P a.1)⁻¹ : Matrix (Fin s) (Fin s) R).mulVec (v a.1)) a.2
  refine ⟨u,?_⟩
  funext ai
  rcases ai with ⟨a,i⟩
  rw [augmented_apply]
  have hv : ((H a).submatrix (sel a) id).mulVec e=v a := rfl
  have hs : (H a).mulVec e i=(L a).mulVec (v a) i := by
    have h := congrFun hz (a,i)
    change (H a-L a*(H a).submatrix (sel a) id).mulVec e i=0 at h
    rw [Matrix.sub_mulVec,Pi.sub_apply,← Matrix.mulVec_mulVec,hv,sub_eq_zero] at h
    exact h
  have hP : (P a : Matrix (Fin s) (Fin s) R) *
      (↑(P a)⁻¹ : Matrix (Fin s) (Fin s) R)=1 := by simp
  have hpu : (P a : Matrix (Fin s) (Fin s) R).mulVec (fun j => u (a,j))= -v a := by
    change (P a : Matrix (Fin s) (Fin s) R).mulVec
      (-((↑(P a)⁻¹ : Matrix (Fin s) (Fin s) R).mulVec (v a)))=_
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,hP,Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec,hpu,Matrix.mulVec_neg,Pi.neg_apply,← hs,neg_add_cancel] <;> rfl

theorem close_augmented [IsDomain R]
    (h : R) (hh : h≠0) (moving : Fin n → Bool)
    (g e : Fin r → R) (f : Fin n → Fin m → R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m)
    (P : Fin n → (Matrix (Fin s) (Fin s) R)ˣ)
    (rows : Cols n s r → Fin n × Fin m)
    (hg : ∀ i, g i=h*e i)
    (hform : ∀ a i, f a i=scaleFor h moving a*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i)
    (hu : IsUnit ((augmented (fun a => L a*(P a : Matrix (Fin s) (Fin s) R)) H).submatrix rows id).det) :
    e=0 ∧ g=0 := by
  have hz := stack_zero h hh moving e f H L sel hform hmem
  obtain ⟨u,hu0⟩ := augmented_zero_of_stack H L sel P e hz
  have he := e_zero_of_augmented_unit _ H u e rows hu0 hu
  refine ⟨he,?_⟩
  funext j
  simp [hg,he]

theorem application_columns : Fintype.card (Cols 9 46 84)=498 := by
  norm_num [Cols,Fintype.card_sum,Fintype.card_prod]
theorem application_rows : Fintype.card (Fin 9 × Fin 64)=576 := by
  norm_num [Fintype.card_prod]

end Brent.Paper2.Residual.AugmentedRank
