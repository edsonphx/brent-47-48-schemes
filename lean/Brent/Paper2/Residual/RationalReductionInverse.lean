import Brent.Paper2.Residual.RationalReductionArithmetic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Inverse transport for the original denominator-safe rational reduction.
The admissible subring transports determinants and adjugates. A nonzero
reduced determinant then supplies every denominator needed for the original
rational matrix inverse. No map from all rational numbers to a finite field
is assumed, and the original matrix inverse is retained. -/
namespace Brent.Paper2.Residual.RationalReduction

variable {p : Nat} [Fact (Nat.Prime p)]

private theorem num_cast_ne_zero {q : Rat} (hq : red (p := p) q≠0) :
    (q.num : ZMod p)≠0 := by
  intro hn
  apply hq
  simp [red,hn]

theorem good_inv {q : Rat} (hq : red (p := p) q≠0) :
    good (p := p) q⁻¹ := by
  have hq0 : q≠0 := by
    intro h
    apply hq
    rw [h,red_zero]
  change ((q⁻¹).den : ZMod p)≠0
  rw [Rat.den_inv_of_ne_zero hq0]
  intro hn
  apply num_cast_ne_zero hq
  have h := congrArg (fun z : Int => (z : ZMod p)) (Int.sign_mul_natAbs q.num)
  simp only [Int.cast_mul,Int.cast_natCast] at h
  rw [hn,mul_zero] at h
  exact h.symm

theorem red_inv {q : Rat} (hq : red (p := p) q≠0) :
    red (p := p) q⁻¹=(red (p := p) q)⁻¹ := by
  simp only [red_eq_ratCast]
  exact Rat.cast_inv_of_ne_zero (num_cast_ne_zero hq)

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def liftMatrix (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) : Matrix ι ι (goodSubring p) :=
  fun i j => ⟨A i j,hA i j⟩

private theorem liftMatrix_det (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) :
    ((liftMatrix A hA).det : Rat)=A.det :=
  (goodSubring p).subtype.map_det (liftMatrix A hA)

theorem good_det (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) : good (p := p) A.det := by
  rw [← liftMatrix_det A hA]
  exact ((liftMatrix A hA).det).property

theorem red_det (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) :
    red (p := p) A.det=(A.map (red (p := p))).det := by
  rw [← liftMatrix_det A hA]
  exact (reductionHom p).map_det (liftMatrix A hA)

private theorem liftMatrix_adjugate (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) :
    ((liftMatrix A hA).adjugate).map (goodSubring p).subtype=A.adjugate :=
  (goodSubring p).subtype.map_adjugate (liftMatrix A hA)

theorem good_adjugate (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) :
    ∀ i j, good (p := p) (A.adjugate i j) := by
  intro i j
  have h := congrFun (congrFun (liftMatrix_adjugate A hA) i) j
  change (((liftMatrix A hA).adjugate i j : goodSubring p) : Rat)=A.adjugate i j at h
  rw [← h]
  exact ((liftMatrix A hA).adjugate i j).property

theorem red_adjugate (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j)) :
    A.adjugate.map (red (p := p))=(A.map (red (p := p))).adjugate := by
  rw [← liftMatrix_adjugate A hA]
  exact (reductionHom p).map_adjugate (liftMatrix A hA)

/-- The original inverse has admissible denominators whenever the reduced
matrix is nonsingular. No entrywise inverse-denominator premise is needed. -/
theorem good_matrix_inv (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j))
    (hd : (A.map (red (p := p))).det≠0) :
    ∀ i j, good (p := p) ((A⁻¹) i j) := by
  have hd' : red (p := p) A.det≠0 := by
    rw [red_det A hA]
    exact hd
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  change good (p := p) (A.det⁻¹*A.adjugate i j)
  exact good_mul (good_inv hd') (good_adjugate A hA i j)

theorem red_matrix_inv (A : Matrix ι ι Rat)
    (hA : ∀ i j, good (p := p) (A i j))
    (hd : (A.map (red (p := p))).det≠0) :
    (A⁻¹).map (red (p := p))=(A.map (red (p := p)))⁻¹ := by
  have hd' : red (p := p) A.det≠0 := by
    rw [red_det A hA]
    exact hd
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  apply Matrix.ext
  intro i j
  change red (p := p) (A.det⁻¹*A.adjugate i j)=
    (A.map (red (p := p))).det⁻¹*(A.map (red (p := p))).adjugate i j
  rw [red_mul (good_inv hd') (good_adjugate A hA i j),red_inv hd',red_det A hA]
  exact congrArg (fun x => (A.map (red (p := p))).det⁻¹*x)
    (congrFun (congrFun (red_adjugate A hA) i) j)

/-- Transport an exact input binding to the original rational inverse and
the inverse of its prescribed finite-field matrix. -/
theorem matrix_inv_binding (A : Matrix ι ι Rat) (B : Matrix ι ι (ZMod p))
    (h : ∀ i j, good (p := p) (A i j) ∧ red (p := p) (A i j)=B i j)
    (hd : B.det≠0) :
    ∀ i j, good (p := p) ((A⁻¹) i j) ∧
      red (p := p) ((A⁻¹) i j)=(B⁻¹) i j := by
  have hA : ∀ i j, good (p := p) (A i j) := fun i j => (h i j).1
  have he : A.map (red (p := p))=B := Matrix.ext (fun i j => (h i j).2)
  have hd' : (A.map (red (p := p))).det≠0 := by
    rw [he]
    exact hd
  have hi := good_matrix_inv A hA hd'
  have hr := red_matrix_inv A hA hd'
  rw [he] at hr
  intro i j
  exact ⟨hi i j,congrFun (congrFun hr i) j⟩

end Matrix
end Brent.Paper2.Residual.RationalReduction
