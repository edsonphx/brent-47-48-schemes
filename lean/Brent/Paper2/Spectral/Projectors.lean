import Brent.Paper2.Spectral.Recovery
import Mathlib.Tactic.Ext
import Mathlib.Tactic.NoncommRing

/-! Ordered Lagrange projectors and uniqueness of anchored rank-one
terms. The diagonalizing frame is explicit input. Existence of the
finite etale cover and its marked frame remains a separate obligation. -/
namespace Brent.Paper2.Spectral.Projectors

open scoped BigOperators

section Field
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def weight (eigenvalue : ι → K) (i k : ι) : K :=
  ∏ j ∈ Finset.univ.erase i, (eigenvalue k-eigenvalue j)/(eigenvalue i-eigenvalue j)

theorem weight_self (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue) (i : ι) :
    weight eigenvalue i i = 1 := by
  unfold weight
  apply Finset.prod_eq_one
  intro j hj
  apply div_self
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (heigenvalue he).symm)

theorem weight_other (eigenvalue : ι → K) (i k : ι) (h : k ≠ i) :
    weight eigenvalue i k = 0 := by
  classical
  unfold weight
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩)
  simp

theorem weight_eq (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue) (i k : ι) :
    weight eigenvalue i k = if k=i then 1 else 0 := by
  by_cases h : k=i
  · subst k
    simp [weight_self eigenvalue heigenvalue]
  · simp [h,weight_other eigenvalue i k h]

/-- Polynomial evaluation in the ordered diagonal frame gives the
coordinate projector, not an arbitrary eigenvector scaling. -/
theorem diagonal_weight (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue) (i : ι) :
    Matrix.diagonal (weight eigenvalue i) =
      Matrix.diagonal (fun k => if k=i then 1 else 0) := by
  congr 1
  funext k
  exact weight_eq eigenvalue heigenvalue i k

end Field

section Ring
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def coordinate (i : ι) : Matrix ι ι R :=
  Matrix.diagonal (fun k => if k=i then 1 else 0)

def projector (P : (Matrix ι ι R)ˣ) (i : ι) : Matrix ι ι R :=
  (P : Matrix ι ι R)*coordinate i*(↑P⁻¹ : Matrix ι ι R)

theorem coordinate_mul (i j : ι) :
    (coordinate i : Matrix ι ι R)*coordinate j =
      if i=j then coordinate i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = i <;> simp [coordinate, Matrix.diagonal_mul, ha]
    · simp [coordinate, Matrix.diagonal_mul, Matrix.diagonal_apply, hab]
  · rw [if_neg h]
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = i
      · subst a
        simp [coordinate, Matrix.diagonal_mul, h]
      · simp [coordinate, Matrix.diagonal_mul, ha]
    · simp [coordinate, Matrix.diagonal_mul, Matrix.diagonal_apply, hab]

theorem projector_mul (P : (Matrix ι ι R)ˣ) (i j : ι) :
    projector P i*projector P j = if i=j then projector P i else 0 := by
  have hh : projector P i*projector P j =
      (P : Matrix ι ι R)*(coordinate i*coordinate j)*(↑P⁻¹ : Matrix ι ι R) := by
    unfold projector
    calc
      _ = (P : Matrix ι ι R)*coordinate i*
          ((↑P⁻¹ : Matrix ι ι R)*(P : Matrix ι ι R))*
          coordinate j*(↑P⁻¹ : Matrix ι ι R) := by noncomm_ring
      _ = _ := by simp [mul_assoc]
  rw [hh,coordinate_mul]
  by_cases h : i=j <;> simp [h,projector]

theorem projector_idempotent (P : (Matrix ι ι R)ˣ) (i : ι) :
    projector P i*projector P i=projector P i := by
  simp [projector_mul]

theorem projector_orthogonal (P : (Matrix ι ι R)ˣ) (i j : ι) (h : i≠j) :
    projector P i*projector P j=0 := by simp [projector_mul,h]

/-- A projector multiplied by a common reference has an explicit
outer-product factorization. -/
theorem projector_reference_entry (P Ref : (Matrix ι ι R)ˣ)
    (i a b : ι) :
    (projector P i*(Ref : Matrix ι ι R)) a b =
      (P : Matrix ι ι R) a i *
      ((↑P⁻¹ : Matrix ι ι R)*(Ref : Matrix ι ι R)) i b := by
  unfold projector
  rw [mul_assoc ((P : Matrix ι ι R)*coordinate i)]
  unfold coordinate
  rw [diagonal_factor_expansion]
  classical
  simp [mul_ite, ite_mul]

end Ring

section Anchors
variable {K : Type*} [Field K]
variable {A B C : Type*}

/-- A three-factor rank-one tensor with two unit-normalized anchors
determines all three ordered factors. The third factor must be nonzero
at a specified coordinate. -/
theorem anchored_unique (a a' : A → K) (b b' : B → K) (c c' : C → K)
    (i₀ : A) (j₀ : B) (k₀ : C)
    (ha : a i₀=1) (ha' : a' i₀=1)
    (hb : b j₀=1) (hb' : b' j₀=1)
    (hc : c k₀≠0)
    (h : ∀ i j k, a i*b j*c k=a' i*b' j*c' k) :
    a=a' ∧ b=b' ∧ c=c' := by
  have hcc : c=c' := by
    funext k
    simpa [ha,ha',hb,hb'] using h i₀ j₀ k
  subst c'
  refine ⟨?_,?_,rfl⟩
  · funext i
    apply mul_right_cancel₀ hc
    simpa [hb,hb'] using h i j₀ k₀
  · funext j
    apply mul_right_cancel₀ hc
    simpa [ha,ha'] using h i₀ j k₀

end Anchors

end Brent.Paper2.Spectral.Projectors
