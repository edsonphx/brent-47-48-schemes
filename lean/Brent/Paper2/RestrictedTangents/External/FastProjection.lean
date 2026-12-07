import Brent.Paper2.RestrictedTangents.External.BasisBinding

/-! Reuse the checked transpose of the gauge basis in every quartet
rank certificate. Only the source row representation changes: the
original rank checker still proves every elimination, pivot and
coverage condition. No additional trusted computation is introduced. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent.PackedRank

def ProjectionWitness.checkStepFast (w : ProjectionWitness) (C : CoordinateRows)
    (i : Fin 51) : Bool :=
  (decide (w.trace.reduced i).Valid &&
    (w.trace.operations i).all (fun a => decide (a.1 < i))) &&
    decide (replay 3 w.trace.reduced (C (w.coord i)) (w.trace.operations i) =
      w.trace.reduced i)

theorem ProjectionWitness.checkStepFast_eq (w : ProjectionWitness)
    (B : Basis55) (C : CoordinateRows)
    (hC : ∀ x, transposeRow B x = C x) (i : Fin 51) :
    w.checkStepFast C i = checkStep 3 (w.original B) w.trace i := by
  have he : pack 3 (w.original B i) = C (w.coord i) := hC (w.coord i)
  simp only [ProjectionWitness.checkStepFast,checkStep,he]

theorem ProjectionWitness.rank_ge_fast (w : ProjectionWitness)
    (B : Basis55) (F : Finset (Fin 48)) (C : CoordinateRows)
    (hC : ∀ x, transposeRow B x = C x)
    (hF : ∀ i, coordinateTerm (w.coord i) ∈ F)
    (hs : ∀ i, w.checkStepFast C i = true)
    (hp : ∀ i, checkPivot 3 w.trace i = true)
    (hc : ∀ i, checkCover w.trace i = true)
    (ho : ∀ i, checkOrder w.trace i = true) :
    51 ≤ (projection B F).rank :=
  w.rank_ge B F hF (fun i => (w.checkStepFast_eq B C hC i) ▸ hs i) hp hc ho

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.ProjectionWitness.rank_ge_fast
