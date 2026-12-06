import Brent.Paper2.Nonlinear.OddQuadraticFieldDescent
import Brent.Paper2.Nonlinear.QuarticFactorDescent

/-! Recover the factor of the original odd numerator from its fourth
finite difference. The construction uses the unchanged physical K2
numerator and removes the source-coordinate unit from field descent.
-/
namespace Brent.Paper2.Nonlinear.Receiving.OddQuadraticFieldDescent
open PhysicalSource ActualOddRulingDegree ActualAffineInverse ActualDonorCancellation
open SourceAffineBinding MarkedDescentNaturality
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]

def coefficientFactor (b : GraphBase F) (p : F) : M8 (K:=F) :=
  fun i j => QuarticFactorDescent.factor (fun x => K2 b p x i j)

/-- The coefficient construction recovers the same original factor,
entry by entry, without a choice of evaluation point. -/
theorem coefficientFactor_eq (b : GraphBase F) (p : F) (C : M8 (K:=F))
    (h : ∀ x, K2 b p x=qscalar b x^2 • C) :
    coefficientFactor b p=C := by
  ext i j
  apply QuarticFactorDescent.factor_eq (fun x => K2 b p x i j)
    b.A (cg b.physical) (C i j)
  intro x
  simpa only [qscalar,Matrix.smul_apply,smul_eq_mul]
    using congrArg (fun M : M8 (K:=F) => M i j) (h x)

/-- On the physical open chart the new coefficient certificate agrees
with the existing factor normalized by evaluation at zero. -/
theorem coefficientFactor_eq_normalizedFactor (b : GraphBase F) (p : F)
    (hA : b.A≠0)
    (h : ∃ C : M8 (K:=F), ∀ x, K2 b p x=qscalar b x^2 • C) :
    coefficientFactor b p=normalizedFactor b p := by
  obtain ⟨C,hC⟩ := h
  exact (coefficientFactor_eq b p C hC).trans
    (factor_is_normalized b p hA C hC)

/-- The complete original Q-squared factor descends without dividing
by A, including sources at which the quadratic vanishes at zero. -/
theorem factor_descend_by_coefficients (f : F →+* G) (b : GraphBase F) (p : F)
    (h : ∃ C : M8 (K:=G), ∀ x,
      K2 (mapGraph f b) (f p) x=qscalar (mapGraph f b) x^2 • C) :
    ∃ C : M8 (K:=F), ∀ x, K2 b p x=qscalar b x^2 • C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨coefficientFactor b p,?_⟩
  intro x
  ext i j
  apply QuarticFactorDescent.factor_descend f
    (fun y => K2 b p y i j)
    (fun y => K2 (mapGraph f b) (f p) y i j) b.A (cg b.physical)
  · intro y
    exact congrArg (fun M : M8 (K:=G) => M i j) (K2_map f b p y)
  · refine ⟨C i j,?_⟩
    intro y
    have hy := congrArg (fun M : M8 (K:=G) => M i j) (hC y)
    simpa only [qscalar,Matrix.smul_apply,smul_eq_mul,cg_map,physical_map]
      using hy

end
end Brent.Paper2.Nonlinear.Receiving.OddQuadraticFieldDescent
