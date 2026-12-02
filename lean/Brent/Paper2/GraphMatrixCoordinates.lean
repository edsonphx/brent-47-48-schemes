import Brent.Paper2.Nonlinear.MatrixTwoByTwo
import Brent.Paper2.GraphScalarCoordinates
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Original two-dimensional graph matrices and parity multipliers. -/
namespace Brent.Paper2.MarkedGraph
open ActualGraph
variable {F : Type*} [Field F]

def rawP (A T c : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A-T)*(c-1)/(2*T),(A+T^2)*(T+1)/(2*T*(A+1));
     c*(T+1)/(2*T),0]

def rawQ (A T : F) : Matrix (Fin 2) (Fin 2) F :=
  !![2*A*(A-T)/q A T,-2*A*(A+T^2)*(T+1)/((A+1)*q A T);
     2*A*(T+1)/q A T,2*(A-T)*(A+T^2)/((A+1)*q A T)]

def had (A T : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A+T)/(A-T),-(T-1)/(T+1);
     -(T-1)/(T+1),(A+T)/(A-T)]

end Brent.Paper2.MarkedGraph

namespace Brent.Paper2.Nonlinear.Receiving
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
def graphY (A T z y c : K) : M2 (K := K) :=
  z • MarkedGraph.rawP A T c+y • MarkedGraph.rawQ A T
end Brent.Paper2.Nonlinear.Receiving
