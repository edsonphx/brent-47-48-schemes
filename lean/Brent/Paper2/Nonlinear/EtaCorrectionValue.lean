import Brent.Paper2.Nonlinear.EtaCorrectionData
import Brent.Paper2.Nonlinear.GraphBaseCoordinates

/-! Original archived correction in the physical graph coordinates.
The exact definition is separated from its rational anchor checks. -/
namespace Brent.Paper2.Nonlinear.Receiving.EtaArchive
open scoped BigOperators
variable {K : Type*} [Field K]

def correction (b : GraphBase K) : Fin 3 → K :=
  let w := b.physical.w
  fun j => (∑ i : Fin 4, (![b.r,b.s,b.s*b.r^2,b.s^2*b.r] : Fin 4 → K) i *
    slot b.A b.T b.z w i (Fin.ofNat 4 j.val)) /
    denominator b.A b.T b.s b.r b.z w


end Brent.Paper2.Nonlinear.Receiving.EtaArchive
