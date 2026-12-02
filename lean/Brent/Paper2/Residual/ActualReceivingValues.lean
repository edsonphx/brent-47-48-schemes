import Brent.Paper2.Residual.RelativeReceivingRoot

/-! The original marked receiving values over the unchanged formal source
and selected simple root. This leaf contains only the existing definitions;
geometric closure and polynomial commutator criteria remain in their facades. -/
namespace Brent.Paper2.Residual.ActualReceiverRemainder
open Nonlinear Receiving
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput)
noncomputable section

abbrev M := Matrix (Fin 8) (Fin 8) K

def iRef : M := receiving actualSource actualInput 1
def value (i : Fin 4) : M := receiving actualSource actualInput i

end
end Brent.Paper2.Residual.ActualReceiverRemainder
