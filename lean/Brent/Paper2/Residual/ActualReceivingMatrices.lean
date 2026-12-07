import Brent.Paper2.Residual.RelativeReceivingRoot

/-! The original receiving slices and their original reference over the
selected formal source. No affine numerator or commutator is required
to define these matrices. -/
namespace Brent.Paper2.Residual.ActualReceiverRemainder
open Nonlinear Receiving
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

abbrev M := Matrix (Fin 8) (Fin 8) K
def iRef : M := receiving actualSource actualInput 1
def value (i : Fin 4) : M := receiving actualSource actualInput i

end
end Brent.Paper2.Residual.ActualReceiverRemainder
