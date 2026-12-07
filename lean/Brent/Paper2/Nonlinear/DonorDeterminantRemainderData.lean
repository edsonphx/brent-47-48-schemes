import Brent.Paper2.Nonlinear.DonorDeterminantSourceBridge
import Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
import Brent.Paper2.Nonlinear.RulingGraphDirection
import Brent.Paper2.Nonlinear.RulingSourceSquareData

namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open PhysicalSource SourceAlternating
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def remainder0 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 0+p.A*(cgDen p)^3*coeffP p 2-
    p.A*cgNum p*(cgDen p)^2*coeffP p 3+
    p.A*((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 4

def remainder1 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 1-cgNum p*(cgDen p)^2*coeffP p 2+
    ((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 3-
    ((cgNum p)^3+2*p.A*cgNum p*(cgDen p)^2)*coeffP p 4

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant

/-! Separate source coordinates of the original donor remainder.
The graph scalars and source-square words are the original definitions. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantRemainderData
open PhysicalSource SourceAlternating
open Receiving.RulingDeterminant DonorDeterminantSourceBridge
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def constantRow (p : Base K) (j : Fin 13) : K :=
  QuarticQuadraticRemainder.constantCoordinate p.A (cgNum p) (cgDen p)
    (fun i => clearedGraphCoefficients p i j)

def linearRow (p : Base K) (j : Fin 13) : K :=
  QuarticQuadraticRemainder.linearCoordinate p.A (cgNum p) (cgDen p)
    (fun i => clearedGraphCoefficients p i j)

def squareCoefficients (p : Base K) : Fin 13 → K :=
  let a := (p.T+1)*j6 p*pp p
  let b := (p.A-p.T)*j13 p*pqPlus p
  let c := (p.A-p.T)*j12 p*pqMinus p
  let d := (p.T+1)*j5 p*qq p
  ![c^2,2*c*d,d^2,0,0,2*a*c,2*a*d+2*b*c,2*b*d,0,0,a^2,2*a*b,b^2]

theorem source_square_expansion (p : Base K) :
    DonorDeterminantSourceData.evaluation (squareCoefficients p) p.s p.r =
      (sourceSquareRoot p)^2 := by
  simp [squareCoefficients,DonorDeterminantSourceData.evaluation,sourceSquareRoot]
  ring

end Brent.Paper2.Nonlinear.DonorDeterminantRemainderData
