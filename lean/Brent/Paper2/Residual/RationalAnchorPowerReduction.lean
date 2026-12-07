import Brent.Paper2.Residual.RationalAnchorCyclicData
import Brent.Paper2.Residual.ActualCyclicReference
import Brent.Paper2.Residual.RationalReductionMatrixBinding
import Brent.Paper2.Residual.RationalReductionInverse
import Brent.Paper2.Residual.GaussianInverseCorrectness
import Brent.Paper2.Nonlinear.ReceivingAnchor

/-! Denominator-safe reduction of the original rational cyclic basis.
The existing receiving-anchor binding supplies the original slices.
The original certified rational inverse and original modular Gaussian
getter are identified by their established inverse specifications. -/
namespace Brent.Paper2.Residual.RationalAnchorReduction
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem slice_binding (g : Fin 2) (k : Fin 8) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.T g k i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.T g k i j)=ActualAnchor.T g k i j := by
  intro i j
  simpa only [RationalAnchor.T,Nonlinear.Receiving.cache_eq,RationalReduction.good,
    RationalReduction.red,Nonlinear.Receiving.red] using
    Nonlinear.Receiving.rational_anchor_binding g k i j

theorem reference_binding (g : Fin 2) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.ref g i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.ref g i j)=ActualAnchor.ref g i j := by
  simpa only [RationalAnchor.ref,ActualAnchor.ref] using slice_binding g 4

theorem reference_det_ne_zero (g : Fin 2) : (RationalAnchor.ref g).det≠0 :=
  RationalReduction.det_nonzero_of_binding _ _ (reference_binding g)
    (ActualCyclicReference.det_ne_zero g)

theorem reference_inverse_binding (g : Fin 2) :
    ∀ i j,
      RationalReduction.good (p:=3943) (Nonlinear.Receiving.inv (RationalAnchor.ref g) i j) ∧
      RationalReduction.red (p:=3943) (Nonlinear.Receiving.inv (RationalAnchor.ref g) i j)=
        ActualAnchor.inverse (ActualAnchor.ref g) i j := by
  have hq : Nonlinear.Receiving.inv (RationalAnchor.ref g)=(RationalAnchor.ref g)⁻¹ := by
    rw [Nonlinear.Receiving.inv,Nonlinear.Receiving.cache_eq]
    exact InverseReplay.certified_eq_nonsing _ (reference_det_ne_zero g)
  have hf : ActualAnchor.inverse (ActualAnchor.ref g)=(ActualAnchor.ref g)⁻¹ := by
    rw [ActualAnchor.inverse_eq]
    exact (Matrix.inv_eq_left_inv
      (GaussianEliminationStages.inverse_mul_of_det_ne_zero _
        (ActualCyclicReference.det_ne_zero g))).symm
  intro i j
  simp only [hq,hf]
  exact RationalReduction.matrix_inv_binding _ _ (reference_binding g)
    (ActualCyclicReference.det_ne_zero g) i j

theorem generator_binding (g : Fin 2) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.gen g i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.gen g i j)=ActualAnchor.gen g i j := by
  simpa only [RationalAnchor.gen,ActualAnchor.gen,Nonlinear.Receiving.cache_eq,
    ActualAnchor.cache_eq] using
    RationalReduction.matrix_mul_binding _ _ _ _ (slice_binding g 6)
      (reference_inverse_binding g)

theorem power_basis_binding (g : Fin 2) (k : Fin 8) :
    ∀ i j, RationalReduction.good (p:=3943) (RationalAnchor.basis g k i j) ∧
      RationalReduction.red (p:=3943) (RationalAnchor.basis g k i j)=
        ActualAnchor.powerBasis g k i j := by
  simpa only [RationalAnchor.basis,ActualAnchor.powerBasis,Nonlinear.Receiving.cache_eq,
    ActualAnchor.cache_eq] using
    RationalReduction.matrix_mul_binding _ _ _ _
      (RationalReduction.matrix_pow_binding _ _ (generator_binding g) k.val)
      (reference_binding g)

end Brent.Paper2.Residual.RationalAnchorReduction
