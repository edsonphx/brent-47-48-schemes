import Brent.Paper2.Geometry.DPS48FinalComposition
import Brent.Paper2.Geometry.MarkedRingPullback
import Brent.Paper2.Ambient.FixedCoreEquations

namespace Brent.Paper2.Geometry.MarkedLocalPullback

variable {R : Type} [CommRing R]

/-- The fixed-base exact core identity gives a marked local map
whenever an actual compatible ordered tuple is supplied. This does
not assert the moving five-base or six-base transfer. -/
theorem fixed_core_family_solves (f : Rat →+* R)
    (x : Ambient.MarkedEmbedding.Tuple R)
    (h : Ambient.MarkedEmbedding.coreTensor x =
      Ambient.MarkedEmbedding.coreTensor (Ambient.MarkedEmbedding.markedTuple f)) :
    (Ambient.MarkedEmbedding.liftTuple f x).Solves :=
  (Ambient.MarkedEmbedding.lift_solves_iff f x).mpr h

end Brent.Paper2.Geometry.MarkedLocalPullback
