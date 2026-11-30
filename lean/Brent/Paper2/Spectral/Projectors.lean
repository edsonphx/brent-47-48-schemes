import Brent.Paper2.Spectral.Recovery
import Mathlib.Tactic

/-! Ordered Lagrange projectors and uniqueness of anchored rank-one
terms. The diagonalizing frame is explicit input. Existence of the
finite etale cover and its marked frame remains a separate obligation. -/
namespace Brent.Paper2.Spectral.Projectors

open scoped BigOperators

section Field
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def weight (λ : ι → K) (i k : ι) : K :=
  ∏ j ∈ Finset.univ.erase i, (λ k-λ j)/(λ i-λ j)

theorem weight_self (λ : ι → K) (hλ : Function.Injective λ) (i : ι) :
    weight λ i i = 1 := by
  unfold weight
  apply Finset.prod_eq_one
  intro j hj
  apply div_self
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hλ he).symm)

theorem weight_other (λ : ι → K) (i k : ι) (h : k ≠ i) :
    weight λ i k = 0 := by
  classical
  unfold weight
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩)
  simp

theorem weight_eq (λ : ι → K) (hλ : Function.Injective λ) (i k : ι) :
    weight λ i k = if k=i then 1 else 0 := by
  by_cases h : k=i
  · subst k
    simp [weight_self λ hλ]
  · simp [h,weight_other λ i k h]

/-- Polynomial evaluation in the ordered diagonal frame gives the
coordinate projector, not an arbitrary eigenvector scaling. -/
theorem diagonal_weight (λ : ι → K) (hλ : Function.Injective λ) (i : ι) :
    Matrix.diagonal (weight λ i) =
      Matrix.diagonal (fun k => if k=i then 1 else 0) := by
  congr 1
  funext k
  exact weight_eq λ hλ i k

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
  ext a b
  simp only [coordinate,Matrix.diagonal_mul]
  by_cases h : i=j
  · subst j
    by_cases ha : a=i <;> by_cases hb : a=b <;>
      simp [Matrix.diagonal_apply,ha,hb]
  · by_cases ha : a=i
    · subst a
      simp [Matrix.diagonal_apply,h]
    · simp [ha]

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
  rw [diagonal_factor_expansion]
  classical
  simp [coordinate, mul_ite]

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
