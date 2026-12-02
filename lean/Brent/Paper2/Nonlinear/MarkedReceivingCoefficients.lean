import Brent.Paper2.Residual.RelativeReceivingRoot

/-! The original formal coefficients of the marked receiving quadratic.
These expressions depend only on the physical source and the selected
receiving input; choosing its two auxiliary roots is a later step. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentRoots
open Residual
open RelativeSourceSubstitution (K Source)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)
open Receiving
noncomputable section
local instance : DecidableEq K := Classical.decEq K

abbrev FormalSource := RelativeSourceSubstitution.Source
abbrev FormalField := K
def p0 : FormalField := ruling movingBase (gauge movingBase) 0
def p1 : FormalField := ruling movingBase (gauge movingBase) 1
def cg : FormalField := PhysicalSource.cg movingBase.physical
def rootSum : FormalField := -cg-actualInput.u*p1
def rootProduct : FormalField := actualInput.u*p0-movingBase.A

end
end Brent.Paper2.Nonlinear.MarkedDescentRoots
