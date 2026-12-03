import Brent.Paper2.Residual.ReceivingCyclicCertificate
import Brent.Paper2.Residual.RationalReductionInverse
import Brent.Paper2.Residual.RationalReductionMatrixBinding
import Brent.Paper2.Nonlinear.ReceivingAnchor

/-! Admissible reduction of the original receiving generator used in
marked cyclicity. The original u=1 input, receiving formulas and certified
inverse remain unchanged. Reduction is used only for nonvanishing. -/
namespace Brent.Paper2.Residual.ReceivingCyclicReduction
open Nonlinear Receiving
open RelativeSpectralCoordinates (krylov)
open RationalReduction
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

private theorem aggregate_binding (k : Fin 8) (i j : Fin 8) :
    good (p:=3943) (anchorAggregate 0 k i j) ∧
      RationalReduction.red (p:=3943) (anchorAggregate 0 k i j)=
        ActualAnchor.T 0 k i j := by
  simpa only [good,RationalReduction.red,Receiving.red] using
    rational_anchor_binding 0 k i j

theorem reference_binding (i j : Fin 8) :
    good (p:=3943) (receiving anchorSource anchorInput 1 i j) ∧
      RationalReduction.red (p:=3943) (receiving anchorSource anchorInput 1 i j)=
        ReceivingCyclicCertificate.reference i j := by
  simpa [ReceivingCyclicCertificate.reference,anchorAggregate,sliceChange,
    aggregate,cache_eq] using aggregate_binding 5 i j

/-- Undo the unchanged h=6 slice change before forming the generator. -/
theorem odd_binding (i j : Fin 8) :
    good (p:=3943) (receiving anchorSource anchorInput 2 i j) ∧
      RationalReduction.red (p:=3943) (receiving anchorSource anchorInput 2 i j)=
        (ActualAnchor.T 0 6-(3 : ActualAnchor.F) • ActualAnchor.T 0 7) i j := by
  have h6 := aggregate_binding 6 i j
  have h7 := aggregate_binding 7 i j
  have hc : good (p:=3943) (-3 : Rat) ∧
      RationalReduction.red (p:=3943) (-3 : Rat)=(-3 : ActualAnchor.F) := by
    unfold good
    decide
  have hs : receiving anchorSource anchorInput 2 i j=
      anchorAggregate 0 6 i j+(-3 : Rat)*anchorAggregate 0 7 i j := by
    simp [anchorAggregate,sliceChange,aggregate,cache_eq,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul] <;> ring
  have h : good (p:=3943)
        (anchorAggregate 0 6 i j+(-3 : Rat)*anchorAggregate 0 7 i j) ∧
      RationalReduction.red (p:=3943)
        (anchorAggregate 0 6 i j+(-3 : Rat)*anchorAggregate 0 7 i j)=
        ActualAnchor.T 0 6 i j+(-3 : ActualAnchor.F)*ActualAnchor.T 0 7 i j := by
    refine ⟨good_add h6.1 (good_mul hc.1 h7.1),?_⟩
    rw [red_add h6.1 (good_mul hc.1 h7.1),red_mul hc.1 h7.1,h6.2,h7.2,hc.2]
  simpa only [← hs,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sub_eq_add_neg,neg_mul] using h

theorem reference_nonzero : (receiving anchorSource anchorInput 1).det≠0 :=
  det_nonzero_of_binding _ _ reference_binding
    ReceivingCyclicCertificate.reference_det_ne_zero

theorem reference_inverse_binding (i j : Fin 8) :
    good (p:=3943) (inv (receiving anchorSource anchorInput 1) i j) ∧
      RationalReduction.red (p:=3943) (inv (receiving anchorSource anchorInput 1) i j)=
        ReceivingCyclicCertificate.referenceInverse i j := by
  have hq : inv (receiving anchorSource anchorInput 1)=
      (receiving anchorSource anchorInput 1)⁻¹ := by
    rw [inv,cache_eq]
    exact InverseReplay.certified_eq_nonsing _ reference_nonzero
  simpa only [hq,ReceivingCyclicCertificate.reference_inverse_eq] using
    matrix_inv_binding _ _ reference_binding
      ReceivingCyclicCertificate.reference_det_ne_zero i j

theorem generator_binding (i j : Fin 8) :
    good (p:=3943)
        ((receiving anchorSource anchorInput 2*inv
          (receiving anchorSource anchorInput 1)) i j) ∧
      RationalReduction.red (p:=3943)
        ((receiving anchorSource anchorInput 2*inv
          (receiving anchorSource anchorInput 1)) i j)=
        ReceivingCyclicCertificate.generator i j := by
  exact matrix_mul_binding _ _ _ _ odd_binding reference_inverse_binding i j

theorem krylov_binding (i j : Fin 8) :
    good (p:=3943)
        (krylov (receiving anchorSource anchorInput 2*inv
          (receiving anchorSource anchorInput 1)) i j) ∧
      RationalReduction.red (p:=3943)
        (krylov (receiving anchorSource anchorInput 2*inv
          (receiving anchorSource anchorInput 1)) i j)=
        krylov ReceivingCyclicCertificate.generator i j := by
  exact matrix_pow_binding _ _ generator_binding i.val 0 j

/-- Nonvanishing for exactly the original rational generator and cyclic
row. The finite certificate supplies no characteristic-zero equality. -/
theorem anchor_cyclic :
    (krylov (receiving anchorSource anchorInput 2*inv
      (receiving anchorSource anchorInput 1))).det≠0 :=
  det_nonzero_of_binding _ _ krylov_binding
    ReceivingCyclicCertificate.krylov_det_ne_zero

end Brent.Paper2.Residual.ReceivingCyclicReduction
