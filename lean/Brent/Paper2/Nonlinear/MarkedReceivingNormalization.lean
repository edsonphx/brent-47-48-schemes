import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates

/-! The original rational objects used in marked receiving normalization.
These definitions are shared with the formal descent without changing
the original receiving source, selected anchor input, or matrix order. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentFinal
open Receiving
noncomputable section

abbrev RM := Matrix (Fin 8) (Fin 8) Rat
def Z0 : RM := receiving anchorSource anchorInput 0*inv (receiving anchorSource anchorInput 1)
def sum0 : Rat := -PhysicalSource.cg anchorBase.physical-anchorInput.u*ruling anchorBase (gauge anchorBase) 1
def prod0 : Rat := anchorInput.u*ruling anchorBase (gauge anchorBase) 0-anchorBase.A
def normMatrix0 : RM := Z0*Z0+sum0 • Z0+prod0 • (1 : RM)

end
end Brent.Paper2.Nonlinear.MarkedDescentFinal
