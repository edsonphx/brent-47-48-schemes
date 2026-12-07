import Brent.Paper2.Geometry.AbsoluteAnchoredFactors
import Brent.Paper2.DPS48Closure

/-! Publication item 40: the Lagrange projectors and the *scalar*
anchors of the original ordered core on the same actual local cover.
The two factor vectors of a paired matrix are not the two manuscript
anchors: those are the first two prescribed scalar coordinates. -/
namespace Brent.Paper2.SpectralCompatibility.OrderedRecovery

open Core Geometry
open Geometry.AbsoluteMarkedSpectra Geometry.AbsoluteJointCover
open Geometry.AbsoluteAggregates Geometry.AbsoluteOrderedRecovery
open Geometry.AbsoluteAnchoredFactors
open Spectral

noncomputable section

theorem projector_inventory : Fintype.card (Fin 2 × Fin 8) = 16 := by
  decide

theorem anchor_inventory :
    Fintype.card AnchorSlot = 32 ∧ Function.Injective ActualCore.anchor :=
  ⟨by decide, ActualCore.anchor_injective⟩

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

def denominator (g : Fin 2) (i : Fin 8) : c.Rˣ :=
  (RootPolynomial.omitted_eval_isUnit (c.roots g) (c.separated g) i).unit

def lagrange (g : Fin 2) (i : Fin 8) : M c.R :=
  RootPolynomial.operatorProjector (G c g) (c.roots g) i (denominator c g i)

def projector (g : Fin 2) (i : Fin 8) : M c.R :=
  Projectors.projector (c.frame g) i

/-- The actual polynomial in the original aggregate generator,
with exactly the unit product of the seven root differences. -/
theorem denominator_exact (g : Fin 2) (i : Fin 8) :
    (denominator c g i : c.R) =
      (RootPolynomial.omitted (c.roots g) i).eval (c.roots g i) :=
  IsUnit.unit_spec _

theorem lagrange_eq (g : Fin 2) (i : Fin 8) :
    lagrange c g i = projector c g i := by
  have h : (fun j => (RootPolynomial.normalized (c.roots g) i
        (denominator c g i)).eval (c.roots g j)) =
      (fun j => if j = i then (1 : c.R) else 0) := by
    funext j
    exact RootPolynomial.normalized_eval (c.roots g) i j
      (denominator c g i) (denominator_exact c g i)
  unfold lagrange RootPolynomial.operatorProjector projector
  rw [MatrixPolynomial.aeval_of_diagonalization (G c g) (c.frame g)
    (c.roots g) (c.diagonalize g), h] <;> rfl

theorem projector_mark (g : Fin 2) (i : Fin 8) :
    (projector c g i).map c.residue = Projectors.projector (eigenUnit g) i := by
  have h : (Projectors.coordinate i : M c.R).map c.residue =
      (Projectors.coordinate i : M Rat) := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases hai : a = i <;> simp [Projectors.coordinate, Matrix.diagonal_apply, hai]
    · simp [Projectors.coordinate, Matrix.diagonal_apply, hab]
  simp only [projector, Projectors.projector, Matrix.map_mul,
    c.frame_mark, frameInv_mark, h]

theorem lagrange_mark (g : Fin 2) (i : Fin 8) :
    (lagrange c g i).map c.residue = Projectors.projector (eigenUnit g) i := by
  rw [lagrange_eq, projector_mark]

/-- Each original polynomial projector times the actual reference
recovers the paired rank-one matrix on the cover, not just at its mark. -/
theorem paired_reference (g : Fin 2) (s a b : Fin 8) :
    (lagrange c g s * (V c g : M c.R)) a b =
      (c.frame g : M c.R) a s * rightBasis c g s b := by
  rw [lagrange_eq]
  exact Projectors.projector_reference_entry (c.frame g) (V c g) s a b

/-- Entrywise marked comparison with the exact ordered canonical factors.
The raw mode changes and anchor normalizations are certified separately
by factors_mark and literal_anchor below. -/
theorem paired_mark (g : Fin 2) (s a b : Fin 8) :
    ((lagrange c g s * (V c g : M c.R)).map c.residue) a b =
      MarkedSpectral.factor g .v s a *
        Geometry.AbsoluteAnchoredFactors.weight g s *
        MarkedSpectral.factor g .w s b := by
  rw [Matrix.map_mul, lagrange_mark, V_mark]
  fin_cases g
  · exact MarkedSpectral.recovered_reference0 s a b
  · exact MarkedSpectral.recovered_reference1 s a b

/-- Precisely the 32 original scalar anchors, in their original slots.
Their values are fixed on the cover and each is a unit. -/
theorem literal_anchor (a : AnchorSlot) :
    factors c (ActualCore.anchor a) =
      scalar c (ActualCore.markFactor (ActualCore.anchor a)) ∧
    IsUnit (factors c (ActualCore.anchor a)) := by
  refine ⟨factors_anchor c a, ?_⟩
  apply c.reflect
  rw [factors_mark]
  exact isUnit_iff_ne_zero.mpr
    (Geometry.AnchoredRecovery.actual_anchor_nonzero a.1 a.2)

/-- Actual ordered recovery at the original core. The cover is not
assumed: receiving compatibility and the common-root-cover construction
supply it. All factors, references, projectors and anchors belong to
the SAME cover. Strict prime contraction and its dimension bound are
retained. -/
theorem publication_ordered_recovery :
    ∃ C : Cover dps48_receiving_compatible,
      (∀ g i, lagrange C g i = projector C g i) ∧
      (∀ g i, (lagrange C g i).map C.residue =
        Projectors.projector (eigenUnit g) i) ∧
      (∀ g s a b, (lagrange C g s * (V C g : M C.R)) a b =
        (C.frame g : M C.R) a s * rightBasis C g s b) ∧
      (∀ g s a b, ((lagrange C g s * (V C g : M C.R)).map C.residue) a b =
        MarkedSpectral.factor g .v s a *
          Geometry.AbsoluteAnchoredFactors.weight g s *
          MarkedSpectral.factor g .w s b) ∧
      (∀ a : AnchorSlot, factors C (ActualCore.anchor a) =
        scalar C (ActualCore.markFactor (ActualCore.anchor a)) ∧
        IsUnit (factors C (ActualCore.anchor a))) ∧
      (∀ x : FactorSlot, C.residue (factors C x) = ActualCore.markFactor x) ∧
      (∀ g e, aggregate (factors C) g e = C.f (entry g e.1 e.2.1 e.2.2)) ∧
      StrictMono (PrimeSpectrum.comap C.f) ∧
      (9 : WithBot ℕ∞) ≤ ringKrullDim C.R := by
  obtain ⟨C⟩ := Geometry.AbsoluteJointCover.exists_cover dps48_receiving_compatible
  exact ⟨C, lagrange_eq C, lagrange_mark C, paired_reference C,
    paired_mark C, literal_anchor C, factors_mark C,
    aggregate_recovered C, C.strict, C.dimension⟩

end
end Brent.Paper2.SpectralCompatibility.OrderedRecovery
