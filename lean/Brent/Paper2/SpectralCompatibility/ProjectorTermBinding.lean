import Brent.Paper2.SpectralCompatibility.OrderedRecovery

/-! Bind each individual polynomial projector to its recovered original
ordered raw tensor term, before summing the two groups. The two
anchor scalings and the rational reference weights cancel termwise. -/
namespace Brent.Paper2.SpectralCompatibility.ProjectorTermBinding

open Core
open Geometry.AbsoluteMarkedSpectra Geometry.AbsoluteJointCover
open Geometry.AbsoluteAggregates Geometry.AbsoluteOrderedRecovery
open Geometry.AbsoluteAnchoredFactors
open Spectral
open OrderedRecovery (lagrange lagrange_eq)
open scoped BigOperators

noncomputable section

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

/-- Transport the actual polynomial projector times its reference
through both original raw mode frames. -/
def rawPair (g : Fin 2) (s : Fin 8) : M c.R :=
  F1 c * (lagrange c g s * (V c g : M c.R)) * (F2 c).transpose

theorem rawPair_entry (g : Fin 2) (s j k : Fin 8) :
    rawPair c g s j k = rawSecond c g j s * rawThird c g s k := by
  have h : rawPair c g s =
      rawSecond c g * Projectors.coordinate s * rawThird c g := by
    unfold rawPair
    rw [lagrange_eq]
    unfold OrderedRecovery.projector Projectors.projector rawSecond rawThird rightBasis
    simp only [mul_assoc]
  rw [h]
  unfold Projectors.coordinate
  rw [Spectral.diagonal_factor_expansion]
  classical
  simp [mul_ite, ite_mul]

/-- No freedom to reassign a projector to a different summand:
its termwise contribution is the product in the exact original
ordered slots, including the first-mode coefficient. -/
theorem original_term (g : Fin 2) (s i j k : Fin 8) :
    rawFirst c g i s * rawPair c g s j k =
      factors c (slot g s .u i) * factors c (slot g s .v j) *
        factors c (slot g s .w k) := by
  rw [rawPair_entry, factors_term]
  exact (mul_assoc _ _ _).symm

theorem original_term_mark (g : Fin 2) (s i j k : Fin 8) :
    c.residue (rawFirst c g i s * rawPair c g s j k) =
      ActualCore.markFactor (slot g s .u i) *
        ActualCore.markFactor (slot g s .v j) *
        ActualCore.markFactor (slot g s .w k) := by
  rw [original_term]
  simp only [map_mul, factors_mark]

/-- Full reconstruction by the literal polynomial projectors, not
just by an independently supplied diagonal frame. -/
theorem rawSlice_projectors (g : Fin 2) (i j k : Fin 8) :
    c.f (entry g i j k) =
      ∑ s : Fin 8, rawFirst c g i s * rawPair c g s j k := by
  rw [← aggregate_recovered c g (i,j,k)]
  unfold aggregate
  apply Finset.sum_congr rfl
  intro s _
  exact (original_term c g s i j k).symm

/-- Same actual common cover, all sixteen termwise projector bindings
and all thirty-two literal scalar anchor units simultaneously. -/
theorem publication_projector_terms :
    ∃ C : Cover dps48_receiving_compatible,
      (∀ g s i j k,
        rawFirst C g i s * rawPair C g s j k =
          factors C (slot g s .u i) * factors C (slot g s .v j) *
            factors C (slot g s .w k)) ∧
      (∀ g s i j k,
        C.residue (rawFirst C g i s * rawPair C g s j k) =
          ActualCore.markFactor (slot g s .u i) *
            ActualCore.markFactor (slot g s .v j) *
            ActualCore.markFactor (slot g s .w k)) ∧
      (∀ a : AnchorSlot,
        factors C (ActualCore.anchor a) =
          scalar C (ActualCore.markFactor (ActualCore.anchor a)) ∧
        IsUnit (factors C (ActualCore.anchor a))) ∧
      (∀ g i j k, C.f (entry g i j k) =
        ∑ s : Fin 8, rawFirst C g i s * rawPair C g s j k) := by
  obtain ⟨C⟩ := Geometry.AbsoluteJointCover.exists_cover dps48_receiving_compatible
  exact ⟨C, original_term C, original_term_mark C, OrderedRecovery.literal_anchor C,
    rawSlice_projectors C⟩

end
end Brent.Paper2.SpectralCompatibility.ProjectorTermBinding
