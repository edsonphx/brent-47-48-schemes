import Brent.Paper2.Geometry.AbsoluteAggregateCoordinates
import Brent.Paper2.Spectral.FrameContraction

/-! Exact canonical slices of the original ordered marked catalogue,
with its prescribed rational reference, eigenbasis and root ordering.
The finite identities do not require an absolute image or a local cover. -/
namespace Brent.Paper2.Geometry.AbsoluteMarkedSpectra
open AbsoluteAggregates MarkedSpectral
open scoped BigOperators
noncomputable section

abbrev M (R : Type*) := Matrix (Fin 8) (Fin 8) R
def markSlice (g : Fin 2) (k : Fin 8) : M Rat :=
  if g=0 then slice0 k else slice1 k

def refMark (g : Fin 2) : M Rat := if g=0 then ref0 else ref1
def genMark (g : Fin 2) : M Rat := if g=0 then generator0 else generator1
def eigenUnit (g : Fin 2) : (M Rat)ˣ := if g=0 then eigenUnit0 else eigenUnit1
def mu (g : Fin 2) : Fin 8 → Rat := if g=0 then roots0 else roots1

/-- The exact raw factor bindings and the three verified inverse
frames recover the actual ordered canonical aggregate. -/
theorem canonical_mark_entries : ∀ (g : Fin 2) (k i j : Fin 8),
    (frameInv1 *
      (∑ l : Fin 8, frameInv0 k l •
        Matrix.of (fun a b => aggregate ActualCore.markFactor g (l,a,b))) *
        frameInv2.transpose) i j = markSlice g k i j := by
  intro g k i j
  have h := Spectral.FrameContraction.inverse_contraction
    frameUnit0 frameUnit1 frameUnit2
    (factor g .u) (factor g .v) (factor g .w) k i j
  change (frameInv1 *
    (∑ l : Fin 8, frameInv0 k l •
      Matrix.of (fun a b => ∑ s : Fin 8,
        frame0.mulVec (factor g .u s) l *
        frame1.mulVec (factor g .v s) a *
        frame2.mulVec (factor g .w s) b)) *
      frameInv2.transpose) i j =
        ∑ s : Fin 8, factor g .u s k * factor g .v s i * factor g .w s j at h
  have hs : (∑ s : Fin 8,
      factor g .u s k * factor g .v s i * factor g .w s j) = markSlice g k i j := by
    fin_cases g <;> rfl
  rw [← hs]
  simpa only [aggregate,slot,← raw_factor_binding,frame] using h

theorem refMark_det (g : Fin 2) : (refMark g).det≠0 := by
  fin_cases g
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp refUnit0.isUnit).ne_zero
  · exact ((Matrix.isUnit_iff_isUnit_det _).mp refUnit1.isUnit).ne_zero

theorem roots_distinct (g : Fin 2) : Function.Injective (mu g) := by
  fin_cases g
  · intro i j h
    by_contra hn
    exact roots0_distinct i j hn h
  · intro i j h
    by_contra hn
    exact roots1_distinct i j hn h

end
end Brent.Paper2.Geometry.AbsoluteMarkedSpectra
