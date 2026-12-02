import Brent.Paper2.Nonlinear.SpectralCofactorForms
import Brent.Paper2.Nonlinear.AlternatingPencilForms

/-! The exact original reduced cofactor coefficients, shared without
importing the later physical gauge and spectral-trace proofs. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralGauge
open PhysicalSource SourceAlternating SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rawAdj (p : Base K) (i : Fin 4) : M4 (K:=K) :=
  adjCoeff (p0 p) (p1 p) i

def rawForm (p : Base K) (i j : Fin 4) : K :=
  cofactorForm (rr p) (tiny p) (rawAdj p i) (rawAdj p j)

def rawCoeff (p : Base K) (i j : Fin 4) : K :=
  rawForm p i j-rawForm (flip p) i j

end Brent.Paper2.Nonlinear.Receiving.SpectralGauge
