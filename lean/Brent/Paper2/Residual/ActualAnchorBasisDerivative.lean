import Brent.Paper2.Residual.ActualAnchorCyclicData

/-! The original cached recurrence for a physical basis derivative.
The recurrence and wrapped power-basis indices retain their exact definitions. -/
namespace Brent.Paper2.Residual.ActualAnchor

def basisDerivative (g : Fin 2) (dR dG : M) : Nat → M
  | 0 => dR
  | n+1 => cache (dG*powerBasis g (Fin.ofNat 8 n)+gen g*basisDerivative g dR dG n)

end Brent.Paper2.Residual.ActualAnchor
