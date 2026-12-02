import Brent.Paper2.Nonlinear.Pairing
import Brent.Paper2.Nonlinear.MatrixPairing

/-! Bind the generic matrix pairing identity to the original full-field
physical source, including both odd slices. -/
namespace Brent.Paper2.Nonlinear.NormalizedPairing

theorem all_normalized {K : Type*} [Field K] [CharZero K]
    (b : PhysicalSource.Base K) (u : PhysicalSource.UnitOpen b)
    (Di Ri Oi : Matrix (Fin 8) (Fin 8) K)
    (hD : PhysicalSource.D b 1*Di=1)
    (hR : PhysicalSource.R b 1*Ri=1)
    (hO : Oi*PhysicalSource.Om b=1)
    (h : Fin 4) :
    PhysicalSource.R b h*Ri=
      Oi*(PhysicalSource.D b h*Di).transpose*PhysicalSource.Om b :=
  normalized _ _ _ _ _ _ _ _ hD hR hO (PhysicalSource.full_pairing b u h)

end Brent.Paper2.Nonlinear.NormalizedPairing
