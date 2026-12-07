import Brent.Paper2.Nonlinear.ParityBoundaryCoefficients
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization
import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! The constant-root coefficient of the original physical tangent.

Every matrix in this file is defined from the original physical donor,
receiver and alternating form.  The two scalar factors below keep the
original boundary ruling direction visible. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
open ParityBoundaryCoefficients EtaPolynomialFactorization
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def adj (M : M4 (K := K)) : M4 (K := K) :=
  PfaffianAdjugate.adj ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

def pf (M : M4 (K := K)) : K :=
  SkewProduct.pf ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

def row (b : Base K) (h : Fin 4) : M4 (K := K) :=
  (receiver b h).transpose * omega b

def gram0 (b : Base K) : M4 (K := K) := row b 0 * receiver b 0
def gram1 (b : Base K) : M4 (K := K) :=
  row b 0 * receiver b 1 + row b 1 * receiver b 0
def gram2 (b : Base K) : M4 (K := K) := row b 1 * receiver b 1

def middle (b : Base K) : M4 (K := K) := adj (gram0 b) * row b 0

def weighted (b : Base K) : M4 (K := K) :=
  row b 0 * donor b 0 - cg b • (row b 1 * donor b 0) -
    b.A • (row b 1 * donor b 1)

def boundaryC (b : Base K) : M2 (K := K) :=
  !![0, b.A*F b*(b.z+1)/lvN b; -F b*(b.z+1)/lvN b, 0]

def donorA (b : Base K) (h : Fin 2) : M4 (K := K) :=
  boundaryAValue b h 0 • donor b 2 + boundaryAValue b h 1 • donor b 3
def donorC (b : Base K) (h : Fin 2) : M4 (K := K) :=
  boundaryC b h 0 • donor b 2 + boundaryC b h 1 • donor b 3

def coefficient0 (b : Base K) (h : Fin 2) : M4 (K := K) :=
  -(row b 0 * donorC b h) +
    row b 1 * (cg b • donorC b h - b.A • donorA b h)
def coefficient1 (b : Base K) (h : Fin 2) : M4 (K := K) :=
  row b 0 * donorA b h + row b 1 * donorC b h

def adjugate0 (b : Base K) : M4 (K := K) := receiver b 0 * adj (gram0 b)
def adjugate1 (b : Base K) : M4 (K := K) :=
  receiver b 1 * adj (gram0 b) + receiver b 0 * adj (gram1 b)
def adjugate2 (b : Base K) : M4 (K := K) :=
  receiver b 1 * adj (gram1 b) + receiver b 0 * adj (gram2 b)
def adjugate3 (b : Base K) : M4 (K := K) := receiver b 1 * adj (gram2 b)

/-- The upper-left entry of the original graded polar word. -/
def polar00 (b : Base K) (C : Base K → Fin 2 → M4 (K := K)) : K :=
  (receiver b 2 * middle (flip b) * C (flip b) 1 +
    C b 0 * middle (flip b) * receiver (flip b) 3 -
    receiver b 3 * middle (flip b) * C (flip b) 0 -
    C b 1 * middle (flip b) * receiver (flip b) 2) 0 0

def bracket00 (b : Base K) : K :=
  (receiver b 2 * (adj (weighted (flip b)) * row (flip b) 0) * receiver (flip b) 3 -
    receiver b 3 * (adj (weighted (flip b)) * row (flip b) 0) * receiver (flip b) 2) 0 0

def term01 (b : Base K) : K :=
  polar00 b (fun p h => adjugate0 p * coefficient1 p h)
def term00 (b : Base K) : K :=
  polar00 b (fun p h => adjugate0 p * coefficient0 p h)
def term10 (b : Base K) : K :=
  polar00 b (fun p h => adjugate1 p * coefficient0 p h)
def term20 (b : Base K) : K :=
  polar00 b (fun p h => adjugate2 p * coefficient0 p h)
def term30 (b : Base K) : K :=
  polar00 b (fun p h => adjugate3 p * coefficient0 p h)

def tangent2 (b : Base K) : K :=
  -b.A*(pf (gram0 b)*bracket00 b + term01 b + b.A*term30 b)
def tangent1 (b : Base K) : K :=
  term00 b - cg b*(pf (gram0 b)*bracket00 b + term01 b) +
    b.A*term20 b - 2*cg b*b.A*term30 b
def tangent0 (b : Base K) : K :=
  pf (gram0 b)*bracket00 b + term01 b - term10 b +
    cg b*term20 b - (cg b)^2*term30 b

def rulingDen (b : Base K) : K := b.A*xN b*(F b*(b.z+1)+lvN b)
def complementaryDen (b : Base K) : K := -b.z*hn b + 8*b.A*b.T*b.w*(b.z+1)
def complementaryNum (b : Base K) : K :=
  BN b 0 0*complementaryDen b + dn b*b.z -
    4*b.A^2*b.T*b.w^2*(b.z+2)*j12 b*j13 b

def scalarFactor (b : Base K) : K :=
  b.s*b.r^2*(b.T-1)*(b.A+b.T)*EtaDivisionData.etaDen b /
    (8192*b.A^4*b.T^3*(b.A+1)*(b.s+b.r)*(b.s*b.r+1)*
      b.z^2*(b.z+1)*b.w^2*(b.w+b.z)*(b.T+1)*lvN b*(xN b)^2)

/-- The original scalar boundary row supplies the first linear factor. -/
theorem ruling_factor (b : Base K) (ha : b.A ≠ 0) (hx : xN b ≠ 0)
    (hl : lvN b ≠ 0) (hU : F b*(b.z+1)+lvN b ≠ 0) :
    rulingDen b*(-scalarA b/scalarC b)-ellN b = 0 := by
  unfold rulingDen scalarA scalarC
  field_simp [ha, hx, hl, hU]
  ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
