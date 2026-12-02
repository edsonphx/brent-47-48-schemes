import Brent.Paper2.Nonlinear.DonorCyclicBasis
import Brent.Paper2.Nonlinear.MarkedDescentNaturality

namespace Brent.Paper2.Nonlinear.DonorCyclicBasis

open PhysicalSource Receiving MarkedDescentNaturality
variable {F G : Type*} [Field F] [CharZero F] [DecidableEq F]
  [Field G] [CharZero G] [DecidableEq G]

theorem referenceSeed_map (f : F →+* G) (b : Base F) :
    (fun i => f (referenceSeed b i))=referenceSeed (mapPhysical f b) := by
  funext i
  exact congrArg (fun M : M8 (K:=G) =>
    M (Fin.castLE (by decide : 4≤8) i) 2) (D_map f b 1)

theorem referenceCyclic_map (f : F →+* G) (b : GraphBase F) :
    (referenceCyclic b).map f=referenceCyclic (mapGraph f b) := by
  simp only [referenceCyclic,CyclicAlternatingForms.cyclic_map,
    block_map,X_map,referenceSeed_map,physical_map]

end Brent.Paper2.Nonlinear.DonorCyclicBasis
