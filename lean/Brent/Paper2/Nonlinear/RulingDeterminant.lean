import Brent.Paper2.Nonlinear.DonorDeterminantPolynomial
import Brent.Paper2.Nonlinear.RulingGraphDirection
import Brent.Paper2.Nonlinear.RulingSourceSquareData
import Brent.Paper2.Nonlinear.RulingGraphNumerator
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA
import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! The determinant remainder of the actual reduced donor pencil is
a graph-only two-vector times a common square in the source variables.

The nine nonzero (s,r) coefficient rows in the original boundary-f189
certificate form this square exactly. The definitions below use the
actual polynomial matrices DonorPolynomial.P, rather than the archived
determinant coefficients as independent inputs. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open scoped BigOperators
open PhysicalSource SourceAlternating
open GraphReflection DonorDivisionBoundary
open RulingGraphNumerator
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def remainder0 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 0+p.A*(cgDen p)^3*coeffP p 2-
    p.A*cgNum p*(cgDen p)^2*coeffP p 3+
    p.A*((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 4

def remainder1 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 1-cgNum p*(cgDen p)^2*coeffP p 2+
    ((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 3-
    ((cgNum p)^3+2*p.A*cgNum p*(cgDen p)^2)*coeffP p 4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Denominator-cleared remainder, constant coordinate.
The square factorization is the compact form of the original
nine source-coefficient identities. -/
theorem remainder0_factor (p : Base K) :
    remainder0 p=common p*prototype0 p := by
  simp [remainder0,common,prototype0,graphSquare,sourceSquareRoot,pp,qq,pqPlus,pqMinus,
    j5,j6,j12,j13,wSquare,cgNum,cgDen,coeffP,coefficient,rowChoose,
    DonorPolynomial.P,DonorPolynomial.smallH,DonorPolynomial.smallH0,
    DonorPolynomial.smallH1,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
    G,G0,k,f,W,PhysicalSource.L,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Denominator-cleared remainder, linear coordinate. -/
theorem remainder1_factor (p : Base K) :
    remainder1 p=common p*prototype1 p := by
  simp [remainder1,common,prototype1,graphSquare,sourceSquareRoot,pp,qq,pqPlus,pqMinus,
    j5,j6,j12,j13,wSquare,cgNum,cgDen,coeffP,coefficient,rowChoose,
    DonorPolynomial.P,DonorPolynomial.smallH,DonorPolynomial.smallH0,
    DonorPolynomial.smallH1,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
    G,G0,k,f,W,PhysicalSource.L,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem actual_pencil_remainder (p : Base K) :
    remainder0 p*v1 p=remainder1 p*v0 p := by
  rw [remainder0_factor,remainder1_factor,mul_assoc,mul_assoc,graph_proportionality]

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
