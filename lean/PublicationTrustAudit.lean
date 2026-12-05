import Brent.Paper2.DPS48Closure
import Brent.Paper2.IntegralLocalCompletion
import Brent.Paper2.IntegralPrimeModels
import Brent.Paper2.Archive.Ambient.SourceRank
import Brent.Paper2.Archive.Ambient.ProjectedRank
import Brent.Paper2.Geometry.AbsoluteImageDimension
import Brent.Paper2.Geometry.ActualCoreDimension
import Brent.Paper2.Geometry.LocalSpectralRecovery
import Brent.Paper2.Nonlinear.MarkedDescentFinal
import Brent.Paper2.Nonlinear.ActualGraphCrossClosure
import Brent.Paper2.Nonlinear.ActualMarkedOddClosure
import Brent.Paper2.Residual.ActualAnchorPhysical
import Brent.Paper2.Residual.ActualAnchorRank84
import Brent.Paper2.Residual.ActualAnchorResidualDeterminant
import Brent.Paper2.Residual.ActualAnchorVertical
import Brent.Paper2.Residual.ActualAnchorSchurComplement
import Brent.Paper2.Residual.ActualAnchorSpectralCertificates
import Brent.Paper2.Residual.ActualAnchorCoefficient
import Brent.Paper2.Residual.ActualAnchorSliceBinding
import Brent.Paper2.Residual.ActualAnchorPhysicalEntryBinding
import Brent.Paper2.Residual.ActualAnchorResidualReferences
import Brent.Paper2.Residual.ActualAnchorResidualError
import Brent.Paper2.Residual.ActualAnchorResidualColumnModel
import Brent.Paper2.TensorSlices.DPS48Tensor
import Brent.Paper2.Spectral.Marked.Bindings
import Brent.Paper2.Spectral.Marked.Recover0
import Brent.Paper2.Spectral.Marked.Recover1
import Brent.Paper2.Spectral.Marked.FrameLift0
import Brent.Paper2.Spectral.Marked.FrameLift1

/-!
# VERIDON — publication trust closure entrypoint

This module binds the literal marked spectral projectors and their two
rank-one anchor vectors to the original ordered factors. It also exposes
the source-rank, projected-normal-rank, receiving, completion, and exact
modular-minor certificates in one importable audit target.

The two anchor vectors attached to each of the 16 projectors are the
literal left/right factors b_g(i,·) and c_g(i,·). The generic provenance
of the corrected moving section remains a separate obligation; nothing
here promotes a marked-point identity to a generic-source theorem.
-/

namespace Brent.Paper2.VeridonPublicationAudit

open Brent.Paper2.MarkedSpectral
open MvPowerSeries

/-- The two marked groups together carry sixteen ordered projectors. -/
theorem marked_projector_count :
    Fintype.card (Fin 2 × Fin 8) = 16 := by decide

/-- Each ordered projector has two literal rank-one anchor vectors. -/
theorem marked_anchor_vector_count :
    Fintype.card (Fin 2 × Fin 8 × Bool) = 32 := by decide

def markedProjector (g : Fin 2) (i : Fin 8) :
    Matrix (Fin 8) (Fin 8) Rat :=
  if g = 0 then Brent.Paper2.Spectral.Projectors.projector eigenUnit0 i
  else Brent.Paper2.Spectral.Projectors.projector eigenUnit1 i

def anchorReference (g : Fin 2) : Matrix (Fin 8) (Fin 8) Rat :=
  if g = 0 then ref0 else ref1

def anchorLeft (g : Fin 2) (i a : Fin 8) : Rat :=
  if g = 0 then b0 i a else b1 i a

def anchorRight (g : Fin 2) (i a : Fin 8) : Rat :=
  if g = 0 then c0 i a else c1 i a

def anchorWeight (g : Fin 2) (i : Fin 8) : Rat :=
  if g = 0 then weight0 i else weight1 i

theorem anchorLeft_is_original_v_factor (g : Fin 2) (i a : Fin 8) :
    anchorLeft g i a = factor g .v i a := by
  fin_cases g <;> rfl

theorem anchorRight_is_original_w_factor (g : Fin 2) (i a : Fin 8) :
    anchorRight g i a = factor g .w i a := by
  fin_cases g <;> rfl

theorem marked_projector_idempotent (g : Fin 2) (i : Fin 8) :
    markedProjector g i * markedProjector g i = markedProjector g i := by
  fin_cases g <;>
    simp [markedProjector, Brent.Paper2.Spectral.Projectors.projector_idempotent]

theorem marked_projectors_orthogonal (g : Fin 2) (i j : Fin 8) (h : i ≠ j) :
    markedProjector g i * markedProjector g j = 0 := by
  fin_cases g <;>
    simp [markedProjector, Brent.Paper2.Spectral.Projectors.projector_orthogonal, h]

/-- Literal factorization of every one of the 16 marked projectors against
its reference: the two anchor vectors and their nonzero scalar weight are
the original canonical b and c factors. -/
theorem literal_anchor_factorization (g : Fin 2) (i a b : Fin 8) :
    (markedProjector g i * anchorReference g) a b =
      anchorLeft g i a * anchorWeight g i * anchorRight g i b := by
  fin_cases g
  · simpa [markedProjector, anchorReference, anchorLeft, anchorWeight, anchorRight]
      using recovered_reference0 i a b
  · simpa [markedProjector, anchorReference, anchorLeft, anchorWeight, anchorRight]
      using recovered_reference1 i a b

theorem literal_anchor_weight_nonzero (g : Fin 2) (i : Fin 8) :
    anchorWeight g i ≠ 0 := by
  fin_cases g
  · exact weight0_nonzero i
  · exact weight1_nonzero i

/-- Both marked 8-by-8 generators admit all-orders ordered spectral lifts
with the explicit canonical frames as their reductions. -/
theorem marked_spectral_lifts {σ : Type} [Fintype σ]
    (G0 G1 : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))
    (h0 : G0.map constantCoeff = generator0)
    (h1 : G1.map constantCoeff = generator1) :
    ∃ liftedRoots0 liftedRoots1
      (B0' : (Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))ˣ)
      (B1' : (Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))ˣ),
      (∀ i, constantCoeff (liftedRoots0 i) = roots0 i) ∧
      (∀ i, constantCoeff (liftedRoots1 i) = roots1 i) ∧
      (∀ i j, i ≠ j → IsUnit (liftedRoots0 i - liftedRoots0 j)) ∧
      (∀ i j, i ≠ j → IsUnit (liftedRoots1 i - liftedRoots1 j)) ∧
      (B0' : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)).map constantCoeff = B0 ∧
      (B1' : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)).map constantCoeff = B1 ∧
      (↑B0'⁻¹ : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)) * G0 *
        (B0' : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)) =
          Matrix.diagonal liftedRoots0 ∧
      (↑B1'⁻¹ : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)) * G1 *
        (B1' : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)) =
          Matrix.diagonal liftedRoots1 := by
  obtain ⟨roots0, B0', h0r, h0d, h0b, h0diag⟩ := marked_frame0_lift G0 h0
  obtain ⟨roots1, B1', h1r, h1d, h1b, h1diag⟩ := marked_frame1_lift G1 h1
  exact ⟨roots0, roots1, B0', B1', h0r, h1r, h0d, h1d, h0b, h1b, h0diag, h1diag⟩

/-- The public receiving identity is unconditional at the original
ordered rational DPS48 point. -/
theorem receiving_compatible_unconditional :
    Brent.Paper2.Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Brent.Paper2.dps48_receiving_compatible

/-- Exact modular determinant of the three vertical derivative rows. -/
theorem vertical_minor_2206 :
    Brent.Paper2.Residual.ActualAnchor.verticalMinorF.det = 2206 :=
  Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod

/-- Exact modular determinant of the selected four-by-four Schur pivot. -/
theorem schur_minor_1629 :
    Brent.Paper2.Residual.ActualAnchor.schurPivot.det = 1629 :=
  Brent.Paper2.Residual.ActualAnchor.schur_minor

/-- Exact modular normal derivative coefficient used by the Schur test. -/
theorem normal_derivative_2831 :
    Brent.Paper2.Residual.ActualAnchor.schurDerivative
      Brent.Paper2.Residual.ActualAnchor.normalReceiver 0 2 = 2831 :=
  Brent.Paper2.Residual.ActualAnchor.normal_derivative

theorem original_physical_minor_nonzero :
    Brent.Paper2.Residual.ActualAnchor.physicalMinor.det ≠ 0 :=
  Brent.Paper2.Residual.ActualAnchor.physical_minor_ne_zero

theorem original_augmented_minor_nonzero :
    Brent.Paper2.Residual.ActualAnchor.augmentedMinor.det ≠ 0 :=
  Brent.Paper2.Residual.ActualAnchor.augmented_minor_ne_zero

theorem original_rank84 :
    Brent.Paper2.Residual.ActualAnchor.Q.rank = 84 :=
  Brent.Paper2.Residual.ActualAnchor.rank84

/-- Exact determinant of the original 84-square residual minor modulo 3943. -/
theorem original_residual_minor_determinant :
    Brent.Paper2.Residual.ActualAnchor.residualMinor.det = 1785 :=
  Brent.Paper2.Residual.ActualAnchor.residual_minor_det_1785

end Brent.Paper2.VeridonPublicationAudit

/-! Explicit transitive trust-audit entrypoints. These are source declarations,
not kernel receipts until this focused module is compiled. -/
#print axioms Brent.Paper2.VeridonPublicationAudit.literal_anchor_factorization
#print axioms Brent.Paper2.VeridonPublicationAudit.marked_spectral_lifts
#print axioms Brent.Paper2.VeridonPublicationAudit.receiving_compatible_unconditional
#print axioms Brent.Paper2.Archive.AmbientChart.Differential.source_mod3
#print axioms Brent.Paper2.Archive.AmbientChart.Differential.normal_mod3
#print axioms Brent.Paper2.Residual.ActualAnchor.rank84
#print axioms Brent.Paper2.dps48Int_scaled_solves
#print axioms Brent.Paper2.Residual.ActualAnchor.slice_binding
#print axioms Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTransport.physical_entry_eq_literal
#print axioms Brent.Paper2.Residual.ActualAnchorResidualData.C_binding
#print axioms Brent.Paper2.Residual.ActualAnchorResidualData.D_binding
#print axioms Brent.Paper2.Residual.ActualAnchorResidualData.Cinv_binding
#print axioms Brent.Paper2.Residual.ActualAnchorResidualData.combine_error
#print axioms Brent.Paper2.Residual.ActualAnchorResidualData.Hcol_eq_model
#print axioms Brent.Paper2.Residual.ActualAnchor.Q
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_eq_table
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero
#print axioms Brent.Paper2.VeridonPublicationAudit.original_residual_minor_determinant
#print axioms Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.schur_minor
#print axioms Brent.Paper2.Residual.ActualAnchor.normal_derivative
#print axioms Brent.Paper2.Residual.ActualAnchor.physical_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.augmented_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchorSpectralData.original_pivot_nonzero
#print axioms Brent.Paper2.MarkedSpectral.ordered_mark_recovered
#print axioms Brent.Paper2.MarkedSpectral.recovered_reference0
#print axioms Brent.Paper2.MarkedSpectral.recovered_reference1
#print axioms Brent.Paper2.MarkedSpectral.marked_frame0_lift
#print axioms Brent.Paper2.MarkedSpectral.marked_frame1_lift
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.exists_matrix_cover
#print axioms Brent.Paper2.Nonlinear.Receiving.ActualGraphCrossClosure.actual_cross_zeros
#print axioms Brent.Paper2.Nonlinear.Receiving.ActualMarkedOddClosure.actual_odd_zeros
#print axioms Brent.Paper2.Nonlinear.MarkedDescentFinal.marked_receiving
#print axioms Brent.Paper2.dps48_receiving_compatible
#print axioms Brent.Paper2.IntegralPrimeModels.actual_rational_model
#print axioms Brent.Paper2.IntegralLocalCompletion.actualMarkedLocalCompletion
#print axioms Brent.Paper2.Geometry.AbsoluteImageDimension.transverse_dimension
#print axioms Brent.Paper2.Geometry.ActualCoreDimension.completed_dimension
