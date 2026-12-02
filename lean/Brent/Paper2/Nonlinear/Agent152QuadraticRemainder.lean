import Brent.Paper2.Nonlinear.Agent138MarkedDivisibility

/-! Agent 116. Exact support of the individual quadratic coefficients,
before evaluation at the selected root. This is stronger than the
known grade of the evaluated defect: no cancellation between different
powers of the marked root is needed for these 32 entries.
-/
namespace Brent.Paper2.Nonlinear.Agent152QuadraticRemainder
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)
open RelativeSpectralCoordinates (Graded graded_mul graded_sub graded_smul)
open RelativeActualPair (grade_add donor_grade receiver_grade graded_inv_even)
open ActualReceiverRemainder (M left left_nonzero iRef iRef_nonzero)
open Agent138MarkedDivisibility.Quadratic
noncomputable section

local notation "g" => movingBase
local notation "u" => actualInput.u
local notation "a" => actualInput.a

theorem left_grade : Graded 0 left := RelativeActualPair.S_grade

theorem inverse_left_grade : Graded 0 (inv left) :=
  graded_inv_even left left_grade left_nonzero

theorem inverse_reference_grade : Graded 0 (inv iRef) :=
  graded_inv_even iRef ActualReceiverCyclic.ref_grade iRef_nonzero

theorem evenS_grade : Graded 0 (ReceiverAffine.evenS g u a) :=
  left_grade

theorem X_grade : Graded 0 (Receiving.X g) :=
  RelativeActualPair.X_grade

theorem odd_R_grade (h : Fin 2) :
    Graded 1 (PhysicalSource.R g.physical (ActualNumerators.oddIndex h)) := by
  have hg := receiver_grade g.physical (ActualNumerators.oddIndex h)
  have he : (ActualNumerators.oddIndex h).val / 2 = 1 := by
    fin_cases h <;> decide
  rwa [he] at hg

theorem mix_grade (i : Fin 3) (h : Fin 2) :
    Graded 1 (Receiving.ActualOddElimination.B g i h) := by
  unfold Receiving.ActualOddElimination.B Receiving.ActualDonorDivision.fullMix
  exact grade_add (graded_smul (donor_grade g.physical 2) _)
    (graded_smul (donor_grade g.physical 3) _)

theorem combination_grade (h : Fin 2) :
    Graded 1 (ReceiverAffine.combination g h) := by
  unfold ReceiverAffine.combination
  exact grade_add (graded_smul (mix_grade 0 h) _)
    (graded_smul (mix_grade 2 h) _)

theorem odd0_grade (h : Fin 2) :
    Graded 1 (ReceiverAffine.odd0 g u a h) := by
  unfold ReceiverAffine.odd0
  exact graded_sub
    (grade_add
      (graded_smul (graded_mul evenS_grade (odd_R_grade h)) _)
      (graded_mul evenS_grade (graded_smul (mix_grade 0 h) _)))
    (graded_smul (combination_grade h) _)

theorem odd1_grade (h : Fin 2) :
    Graded 1 (ReceiverAffine.odd1 g u a h) := by
  unfold ReceiverAffine.odd1
  exact grade_add
    (grade_add
      (graded_smul (graded_mul evenS_grade (odd_R_grade h)) _)
      (graded_mul evenS_grade (mix_grade 2 h)))
    (graded_smul (graded_mul X_grade (combination_grade h)) _)

/-- The fixed-gauge normalization does not introduce any even entries. -/
theorem A2_grade : Graded 1 (A 2) := by
  change Graded 1 (inv left * ReceiverAffine.odd0 g u a 0 * inv iRef)
  exact graded_mul (graded_mul inverse_left_grade (odd0_grade 0))
    inverse_reference_grade

theorem A3_grade : Graded 1 (A 3) := by
  change Graded 1 (inv left * ReceiverAffine.odd0 g u a 1 * inv iRef)
  exact graded_mul (graded_mul inverse_left_grade (odd0_grade 1))
    inverse_reference_grade

theorem B2_grade : Graded 1 (B 2) := by
  change Graded 1 (inv left * ReceiverAffine.odd1 g u a 0 * inv iRef)
  exact graded_mul (graded_mul inverse_left_grade (odd1_grade 0))
    inverse_reference_grade

theorem B3_grade : Graded 1 (B 3) := by
  change Graded 1 (inv left * ReceiverAffine.odd1 g u a 1 * inv iRef)
  exact graded_mul (graded_mul inverse_left_grade (odd1_grade 1))
    inverse_reference_grade

theorem c0_grade : Graded 0 c0 := by
  unfold c0
  exact graded_sub (graded_mul A2_grade A3_grade)
    (graded_mul A3_grade A2_grade)

theorem c1_grade : Graded 0 c1 := by
  unfold c1
  exact graded_sub
    (grade_add (graded_mul A2_grade B3_grade) (graded_mul B2_grade A3_grade))
    (grade_add (graded_mul A3_grade B2_grade) (graded_mul B3_grade A2_grade))

theorem c2_grade : Graded 0 c2 := by
  unfold c2
  exact graded_sub (graded_mul B2_grade B3_grade)
    (graded_mul B3_grade B2_grade)

/-- Ninety-six actual coefficients vanish identically, without using
the marked cubic, a specialization, or the first commutator. -/
theorem offblock_coefficients (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 ≠ 0) :
    c0 i j = 0 ∧ c1 i j = 0 ∧ c2 i j = 0 :=
  ⟨c0_grade i j h, c1_grade i j h, c2_grade i j h⟩

theorem offblock_polynomial (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 ≠ 0) :
    polynomial i j = 0 := by
  obtain ⟨h0,h1,h2⟩ := offblock_coefficients i j h
  simp [polynomial,h0,h1,h2]

theorem offblock_remainder (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 ≠ 0) :
    c0 i j + actualInput.b * c1 i j + actualInput.b^2 * c2 i j = 0 := by
  obtain ⟨h0,h1,h2⟩ := offblock_coefficients i j h
  simp [h0,h1,h2]

/-- Three further exact scalar dependencies, one for each coefficient.
The full trace vanishes coefficientwise, not merely at the marked root. -/
theorem c0_trace : Matrix.trace c0 = 0 := by
  rw [c0, Matrix.trace_sub, Matrix.trace_mul_comm (A 2) (A 3), sub_self]

theorem c1_trace : Matrix.trace c1 = 0 := by
  simp only [c1, Matrix.trace_sub, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (A 2) (B 3),
      Matrix.trace_mul_comm (B 2) (A 3)]
  ring

theorem c2_trace : Matrix.trace c2 = 0 := by
  rw [c2, Matrix.trace_sub, Matrix.trace_mul_comm (B 2) (B 3), sub_self]

end
end Brent.Paper2.Nonlinear.Agent152QuadraticRemainder
